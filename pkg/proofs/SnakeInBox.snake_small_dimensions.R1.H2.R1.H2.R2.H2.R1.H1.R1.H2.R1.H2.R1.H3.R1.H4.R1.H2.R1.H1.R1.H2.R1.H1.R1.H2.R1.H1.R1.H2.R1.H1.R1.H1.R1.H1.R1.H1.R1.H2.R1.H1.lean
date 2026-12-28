import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(12,true,false),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(53,true,true),(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(53,true,false),(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 2) (leaf 4292891)) (.fork (leaf 4301323) (.fork (leaf 4276483) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 11274772520)) (.fork (leaf 15771992108) (.fork (leaf 129363770408741611182047396) (leaf 138004481728683)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 250) (leaf 226))) (.fork (leaf 1925211) (.fork (leaf 1925187) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4497955)) (.fork (leaf 4473219) (.fork (leaf 1015176725534081272640691126410) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 56630687899719) (leaf 1193447346517305449837751713954))) (.fork (leaf 136904835899561) (.fork (leaf 128154696997159993552961672) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4563499)) (.fork (leaf 4432411) (.fork (leaf 4538755) (leaf 4407683)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4530727) (leaf 4522393))) (.fork (leaf 91819355463811) (.fork (leaf 136904835915945) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 4424089)) (.fork (leaf 130) (.fork (leaf 99135754491495030974873608) (leaf 62129453998121)))) (.fork (.fork (leaf 62128917192777) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 4227401) (leaf 4235779))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13422518344)) (.fork (leaf 8255332411) (.fork (leaf 8255332443) (leaf 122)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 35737953542185) (leaf 89464347826477860678582280))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 61029808365607) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 99135754527527676485861384)) (.fork (leaf 53332287348809) (.fork (leaf 59930162520133) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 61029808365639) (leaf 117108525703317))) (.fork (leaf 118208171548823) (.fork (leaf 123318403422882320981590152) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 96218610196615)) (.fork (leaf 62129722662989) (.fork (leaf 62129856897103) (leaf 4227441)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4366867) (leaf 4342019))) (.fork (leaf 55530236715013) (.fork (leaf 110016824868412175078228012) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 42336097181701)) (.fork (leaf 37935634227203) (.fork (leaf 4227437) (leaf 4227373)))) (.fork (.fork (leaf 4211043) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 127004935774343) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4210991)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 62129856897071) (leaf 4407779)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 106115691307167) (leaf 4407727))) (.fork (leaf 192) (.fork (leaf 154) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 117877573070759544562450567)) (.fork (leaf 125905692598437) (.fork (leaf 95119098552453) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 4473315) (leaf 125906229469349))) (.fork (leaf 99517145063557) (.fork (leaf 1252872095844639916863203786938) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4325697)) (.fork (leaf 4334095) (.fork (leaf 792320313167227029817276104736) (leaf 4309361)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 40133852209157) (leaf 40133852209159))) (.fork (leaf 57731273482279) (.fork (leaf 61029942616163) (leaf 152334099125939478508273848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 4489723)) (.fork (leaf 4424185) (.fork (leaf 4227425) (leaf 4489645)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666164743) (leaf 100949364644900102929432590))) (.fork (leaf 53332690001999) (.fork (leaf 86321931657349) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 139104933028069)) (.fork (leaf 140204444672183) (.fork (leaf 99516071190661) (leaf 99516339658901)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4538777))) (.fork (leaf 1957999) (.fork (leaf 131781917195880447467733140) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 4440501)) (.fork (leaf 4465183) (.fork (leaf 4456857) (leaf 16308944950)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 138005018599603) (leaf 138005287166179))) (.fork (leaf 138005152948451) (.fork (leaf 4424137) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 4325729)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 106115557073053) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 89464347826477860678582308) (leaf 4292961))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 122609573945543) (leaf 114912858267791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 136905775308983)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 106115691372703) (leaf 121510330736797)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 106115557138589)) (.fork (leaf 17043571204103) (.fork (leaf 127550160291368085226799238) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 43431850270727)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 4227345) (leaf 62129454243881)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4243757) (leaf 4227393))) (.fork (leaf 39035280089091) (.fork (leaf 935920755438411884356153589818) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722662957)) (.fork (leaf 4358523) (.fork (leaf 4276579) (leaf 4342043)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293663) (leaf 4292987))) (.fork (leaf 69826572574767) (.fork (leaf 82209907429036952849072136) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4276521)) (.fork (leaf 4227369) (.fork (leaf 82209907429036952849055752) (leaf 47833655336967)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 129363770354696766184784012) (leaf 12953559217))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 17248559281) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 53332287348761)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 117111747322053) (leaf 119311307448473)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 139639713752531290929283214) (leaf 113812943986823))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 4211067) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 24741763391493)) (.fork (leaf 4292977) (.fork (leaf 24740957921293) (leaf 24740152582149)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 4342033) (leaf 4358513))) (.fork (leaf 1155085) (.fork (leaf 69825498701855) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 119690002524450360552145028)) (.fork (leaf 4424141) (.fork (leaf 4424077) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 15771959336) (leaf 1417261))) (.fork (leaf 1810525) (.fork (leaf 59930162520101) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 15772008494)) (.fork (leaf 25840603766799) (.fork (leaf 1302559) (leaf 51129237069837)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4538829) (leaf 35737953443865))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 117110136316053) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 15772057652)) (.fork (leaf 35737953558569) (.fork (leaf 1515577) (leaf 106113677910169)))) (.fork (.fork (leaf 112711552966797) (leaf 110511187370119)) (.fork (leaf 110511187370117) (.fork (leaf 15771828248) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 106115557138605)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 109410601984131) (leaf 90718904295555)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407759) (leaf 4489677))) (.fork (leaf 1171471) (.fork (leaf 53330676293649) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 21441483431939)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 92487031319406406267060242) (leaf 34638307680279)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 93089501971846011145191444) (leaf 4276505))) (.fork (leaf 4243765) (.fork (leaf 4309265) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 4210995) (leaf 129968307114532419996565646)) (.fork (leaf 1105927) (.fork (leaf 35737953542169) (leaf 12953575613)))) (.fork (.fork (leaf 1548349) (.fork (leaf 99517413531813) (leaf 106114751766697))) (.fork (leaf 12953559201) (.fork (leaf 106115288604825) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 4292929)) (.fork (leaf 12953460897) (.fork (leaf 100615582834823) (leaf 99517413499013)))) (.fork (.fork (leaf 1351717) (.fork (leaf 144476007398866557538582686) (leaf 118211393167559))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 43432789811215) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904835670185)) (.fork (leaf 52228882915351) (.fork (leaf 1908841) (leaf 1843297)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4407775) (leaf 4440525))) (.fork (leaf 4456873) (.fork (leaf 4440493) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 22541666230281)) (.fork (leaf 136902151184537) (.fork (leaf 69827243663423) (leaf 109411541508227)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 137825513366366805143617672) (leaf 13745036271623))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 68727060930661)) (.fork (leaf 4440461) (.fork (leaf 59927477723173) (leaf 53330676293657)))) (.fork (.fork (leaf 4506057) (.fork (leaf 86322065875085) (leaf 69825498701911))) (.fork (leaf 8246941245443) (.fork (leaf 112710479093893) (leaf 81923079708803)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 88521223397517)) (.fork (leaf 122606218076311) (.fork (leaf 87421577519247) (leaf 4456911)))) (.fork (.fork (leaf 4456903) (leaf 4440451)) (.fork (leaf 4211023) (.fork (leaf 62129856700463) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 1630279) (leaf 4456879)) (.fork (leaf 4440475) (.fork (leaf 12953575585) (leaf 112711552835717)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 139639713815582235803861190) (leaf 1826911))) (.fork (leaf 1777753) (.fork (leaf 51129237069845) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 1089541)) (.fork (leaf 12953559225) (.fork (leaf 12953575609) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 69826572574799) (leaf 69825498701903))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 99740291233316286277107722) (leaf 4211019))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 126945623585576176900653188)) (.fork (leaf 136905641074869) (.fork (leaf 141453323896930263274913940) (leaf 4424149)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 30238247673863) (leaf 4210951))) (.fork (leaf 1368103) (.fork (leaf 129968307114532419996565670) (leaf 120295719893919480815894662))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 17248559295)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 118211661586583) (leaf 122609976631495)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 141452438435198677238186132) (leaf 4538825))) (.fork (leaf 4522489) (.fork (leaf 4440533) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4407735)) (.fork (leaf 4407731) (.fork (leaf 4407711) (leaf 4407695)))) (.fork (.fork (leaf 4555177) (.fork (leaf 79791760605869319544422404) (leaf 4227337))) (.fork (leaf 90719172731011) (.fork (leaf 59930430972003) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 128107132035271)) (.fork (leaf 4473223) (.fork (leaf 4489647) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 100949364644900102929465358) (leaf 9060786307))) (.fork (leaf 121510062301325) (.fork (leaf 114912724033677) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 4292939)) (.fork (leaf 4260175) (.fork (leaf 4243811) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 128107132035269) (.fork (leaf 93091568025198314593222676) (leaf 35737953558581))) (.fork (leaf 15944730714125) (.fork (leaf 81000834017453136196747268) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 4227381)) (.fork (leaf 4227341) (.fork (leaf 62129856946281) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 69823350956063) (leaf 68727732019293)) (.fork (leaf 4325759) (.fork (leaf 4243835) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4309327) (leaf 65427989127267)) (.fork (leaf 1679437) (.fork (leaf 68727060930637) (leaf 68725987057741)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 51132458688525) (leaf 59929625469003))) (.fork (leaf 59929625468941) (.fork (leaf 15772254284) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454243913)) (.fork (leaf 114912455598217) (.fork (leaf 91277957943850287122169870) (leaf 4260143)))) (.fork (.fork (leaf 59926403964941) (.fork (leaf 15772221512) (leaf 86441664369572614550765582))) (.fork (leaf 48934106488855) (.fork (leaf 53332555702301) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 35737953558553) (leaf 69823350956087)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 4309323) (leaf 4325659))) (.fork (leaf 35738221912093) (.fork (leaf 20341569134595) (leaf 90068884532267569981440010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4325755)) (.fork (leaf 40133315338245) (.fork (leaf 57730333745223) (leaf 52228882915343)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 4362592317) (leaf 4362575929))) (.fork (leaf 69826975031351) (.fork (leaf 108807751456828358694338600) (leaf 4227433))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 4456953)) (.fork (leaf 125905424130181) (.fork (leaf 152333840858011647692439736) (leaf 16308863020)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 127005338443943))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 4210987) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 139104933028053)) (.fork (leaf 69823350956079) (.fork (leaf 47830836387863) (leaf 4440477)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4424129) (leaf 4456887))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 4243805) (leaf 4227421))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 4440549)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 153543024963568506460930236) (leaf 139103053717709)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 140200686117039) (leaf 129968307114532419996532878))) (.fork (leaf 1876069) (.fork (leaf 2072701) (leaf 109962840309806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 140204444672231)) (.fork (leaf 136905641205973) (.fork (leaf 95667712540696) (leaf 65426915254343)))) (.fork (.fork (leaf 109412615250051) (leaf 1892455)) (.fork (leaf 4362592289) (.fork (leaf 95668786282536) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 152334099125940578825339064)) (.fork (leaf 140204578889967) (.fork (leaf 149311710749391465442230478) (leaf 4407791)))) (.fork (.fork (leaf 1974385) (.fork (leaf 140203773452463) (leaf 131407143526567))) (.fork (leaf 6913040483) (.fork (leaf 8523849851) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 135805190037703)) (.fork (leaf 127007083520135) (.fork (leaf 139101174472877) (leaf 92369177608216)))) (.fork (.fork (leaf 4243821) (.fork (leaf 130307497500845) (leaf 12550733864))) (.fork (leaf 138001260044443) (.fork (leaf 138001528610971) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 14698479688)) (.fork (leaf 4260223) (.fork (leaf 4260127) (leaf 42332338626565)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 128154696961127348041973896) (leaf 1990819))) (.fork (leaf 1925283) (.fork (leaf 1794211) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124805644050563)) (.fork (leaf 53332690051161) (.fork (leaf 62129722466349) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 125908377215173) (leaf 4555259))) (.fork (leaf 4538779) (.fork (leaf 135805190037671) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 123318403422878472489566344)) (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 40134925950981)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 65426915254295) (leaf 4211071))) (.fork (leaf 4210975) (.fork (leaf 34636696870927) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 95509714816837451367415836)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 4227445) (leaf 4227389)))) (.fork (.fork (leaf 4227349) (.fork (leaf 10200834072) (leaf 12214255651))) (.fork (leaf 13422362659) (.fork (leaf 11677319203) (leaf 2023543))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 93091568025196665124454420)) (.fork (leaf 4362592313) (.fork (leaf 6778806307) (leaf 2348851203)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1925155) (leaf 1794083))) (.fork (leaf 1597475) (.fork (leaf 1531939) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 54429248413699)) (.fork (leaf 54428711542787) (.fork (leaf 54428443107331) (leaf 54428308889603)))) (.fork (.fork (leaf 1335331) (leaf 92919001325703)) (.fork (leaf 92919001325701) (.fork (leaf 141453323896930263275028628) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 140244250521373594172883088)) (.fork (leaf 4424145) (.fork (leaf 12080021539) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 84022336846697872777953286) (leaf 4276563))) (.fork (leaf 4260183) (.fork (leaf 4260119) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 11543085091)) (.fork (leaf 42334217707533) (.fork (leaf 1761367) (leaf 6913024035)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 96114251522628260181950494) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 67624193450011) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 118207768879239) (leaf 35738221977645)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 4211031) (leaf 103367511432038939215151174))) (.fork (leaf 47834058006599) (.fork (leaf 117111478853765) (leaf 4538837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538835) (leaf 4538833)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 56631493189671) (leaf 65427854876711)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 42333143965709) (leaf 21442020302851))) (.fork (leaf 33538661720085) (.fork (leaf 99135754527527676485877828) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 4489643)) (.fork (leaf 4358465) (.fork (leaf 4342113) (leaf 4260193)))) (.fork (.fork (leaf 4260161) (.fork (leaf 118209782161559) (leaf 13422714952))) (.fork (leaf 4243773) (.fork (leaf 4260137) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 12080537652)) (.fork (leaf 35738221977629) (.fork (leaf 4243715) (leaf 4260207)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 61026049777679) (leaf 11275231272))) (.fork (leaf 11543666732) (.fork (leaf 4211055) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 93091568025198314593337380)) (.fork (leaf 61027123585063) (.fork (leaf 469803011) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4243733) (leaf 4210983))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 1220629))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 136905775440055)) (.fork (leaf 61027123585067) (.fork (leaf 4292973) (leaf 4292909)))) (.fork (.fork (leaf 4260169) (leaf 4276533)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 1237015) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 12214755382)) (.fork (leaf 11677884462) (.fork (leaf 113810124955783) (leaf 117111747289221)))) (.fork (.fork (leaf 4210999) (.fork (leaf 37934560485379) (leaf 97926681115943859833552900))) (.fork (leaf 4227397) (.fork (leaf 91276186993368266130636814) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 39034206347267)) (.fork (leaf 34636696870935) (.fork (leaf 114912858317001) (leaf 13825368142)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 52231030431771) (leaf 4473267))) (.fork (leaf 29140078370853) (.fork (leaf 47830836371463) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4243781)) (.fork (leaf 4473299) (.fork (leaf 4342089) (leaf 4358441)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8389615731) (leaf 7718363235))) (.fork (leaf 7718346851) (.fork (leaf 1925235) (leaf 1794163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1532019)) (.fork (leaf 1138803) (.fork (leaf 67627683438675) (leaf 67627952005219)))) (.fork (.fork (leaf 1990771) (.fork (leaf 7718330403) (leaf 7718330435))) (.fork (leaf 68727732019261) (.fork (leaf 113039213253971786519593014) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 1275125763)) (.fork (leaf 1253401) (.fork (leaf 10200743955) (leaf 14844816416771)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 14844279480323) (leaf 1946378259))) (.fork (leaf 1275109379) (.fork (leaf 942099) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 4243725)) (.fork (leaf 4211063) (.fork (leaf 4211027) (leaf 4211007)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260159) (leaf 942115))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 4440531) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138005018599635)) (.fork (leaf 3959660571) (.fork (leaf 55531981545509) (leaf 55528088969221)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 8523833403) (leaf 8389615675))) (.fork (leaf 548923) (.fork (leaf 4292957) (leaf 128108474425509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 129363770408741611181998220)) (.fork (leaf 140200686117023) (.fork (leaf 1335363) (leaf 1204291)))) (.fork (.fork (leaf 1941613) (leaf 4473301)) (.fork (leaf 4489629) (.fork (leaf 124806046703747) (leaf 4424093))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 10939949187)) (.fork (leaf 17114816747) (.fork (leaf 15772475619) (leaf 15772459235)))) (.fork (.fork (leaf 1925267) (.fork (leaf 138004481728715) (leaf 138004750229731))) (.fork (leaf 15772442787) (.fork (leaf 1318945) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 136903762026649)) (.fork (leaf 139103053717661) (.fork (leaf 4522397) (leaf 4506029)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 119691183116071077963448452) (leaf 10939834499))) (.fork (leaf 1335387) (.fork (leaf 13691543628) (leaf 1335355))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 11275493416)) (.fork (leaf 110512261243017) (.fork (leaf 131779851142528144019587220) (leaf 17114833147)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 148707174052606756505026764) (leaf 142057860575698924233867414))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 120294539230241169366663302) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 4489681)) (.fork (leaf 4440557) (.fork (leaf 4407767) (leaf 4407755)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4473241) (leaf 4424117))) (.fork (leaf 134705544192165) (.fork (leaf 13691412556) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 92919941079177)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 125908377247941) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 4424157) (leaf 4424133))) (.fork (leaf 11678146606) (.fork (leaf 39033669476355) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104447402121)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 4456841) (leaf 13422977096)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 136905775554793) (leaf 4424073))) (.fork (leaf 11545744547843) (.fork (leaf 135802505322663) (leaf 125736550106432867944038544))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4456865)) (.fork (leaf 136905641205941) (.fork (leaf 127005875314855) (leaf 1613893)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641238745) (leaf 136905775456473))) (.fork (leaf 10671579283) (.fork (leaf 10537361555) (leaf 9866109059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 1990803)) (.fork (leaf 14698111123) (.fork (leaf 12550627475) (leaf 10403078283)))) (.fork (.fork (leaf 116008879808643) (leaf 98416693764227)) (.fork (leaf 13087432835) (.fork (leaf 65428391780451) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 12645390409731)) (.fork (leaf 109961363914776) (.fork (leaf 4489665) (leaf 4473257)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 10200743947) (leaf 13087473688))) (.fork (leaf 4522451) (.fork (leaf 13691740236) (leaf 13825957966)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 16846250171)) (.fork (leaf 16309092424) (.fork (leaf 16308830248) (leaf 134702322458773)))) (.fork (.fork (leaf 4407719) (.fork (leaf 13087703092) (leaf 13087604776))) (.fork (leaf 15504007363) (.fork (leaf 13087334531) (leaf 1925315))))) (.fork (.fork (.fork (leaf 1794243) (leaf 13423370312)) (.fork (leaf 1597627) (.fork (leaf 1597587) (leaf 1597579)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124807791796355) (leaf 1990851))) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 11275427880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 85221614641283)) (.fork (leaf 1925139) (.fork (leaf 1925131) (leaf 16846250203)))) (.fork (.fork (leaf 1925259) (.fork (leaf 125906229502117) (leaf 47832447000599))) (.fork (leaf 62128917192721) (.fork (leaf 16308699160) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 131781917195880447467733156)) (.fork (leaf 53332287234073) (.fork (leaf 1990747) (leaf 1990723)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1990675) (leaf 1990667))) (.fork (leaf 16309313699) (.fork (leaf 16309313731) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 1531971)) (.fork (leaf 13423304776) (.fork (leaf 10201096216) (leaf 10201292824)))) (.fork (.fork (leaf 1335411) (.fork (leaf 99135164195684672269221896) (leaf 52232641372183))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 4496351235) (leaf 4496334851))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 54430590853123)) (.fork (leaf 54430456635395) (.fork (leaf 483363) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 2348965891) (leaf 942091))) (.fork (leaf 4496384003) (.fork (leaf 2348900355) (leaf 103366625961301253300994070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 4211015)) (.fork (leaf 53332555800657) (.fork (leaf 112163608428616) (leaf 109962706092076)))) (.fork (.fork (leaf 83022322917507) (leaf 109963377180726)) (.fork (leaf 109963242962996) (.fork (leaf 137826103698209809360273604) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4309353)) (.fork (leaf 4276585) (.fork (leaf 40133852274697) (leaf 61027123585039)))) (.fork (.fork (leaf 1204339) (.fork (leaf 4260215) (leaf 4260167))) (.fork (leaf 31337759301641) (.fork (leaf 118482109704489460334379140) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 141303956299993)) (.fork (leaf 4456863) (.fork (leaf 12953575601) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 4456959) (leaf 4506083))) (.fork (leaf 1646665) (.fork (leaf 15772442819) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 13690830883)) (.fork (leaf 16309125196) (.fork (leaf 132386453901671256282251430) (leaf 140200686117047)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 134705812644067) (leaf 4424169))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 4309289) (leaf 4292925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 4292907)) (.fork (leaf 31338833158153) (.fork (leaf 40134926082057) (leaf 67627683438643)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 131781917177864399489368212) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 1335435) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 10201030680)) (.fork (leaf 12214296630) (.fork (leaf 12080078900) (leaf 3959676955)))) (.fork (.fork (leaf 1138747) (.fork (leaf 67623924883483) (leaf 77524764762243))) (.fork (leaf 1597531) (.fork (leaf 1597499) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1531995)) (.fork (leaf 1531963) (.fork (leaf 1794107) (leaf 1794139)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 745507) (leaf 4243829))) (.fork (leaf 4276567) (.fork (leaf 4276519) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4506027)) (.fork (leaf 4424165) (.fork (leaf 4473337) (leaf 124808731320451)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 13087719478) (leaf 135801968418967))) (.fork (leaf 91818415939715) (.fork (leaf 140204310323383) (leaf 127005875298439)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 4555189)) (.fork (leaf 14698250284) (.fork (leaf 14698332214) (leaf 14698315828)))) (.fork (.fork (leaf 14698086424) (leaf 1990875)) (.fork (leaf 1925339) (.fork (leaf 1794195) (leaf 1794187))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003542139035)) (.fork (leaf 98967589650476) (.fork (leaf 4440541) (leaf 16980599019)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 128106595131529) (leaf 13422911560))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 13691347020) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 100617327796375) (leaf 4407783)) (.fork (leaf 16309346531) (.fork (leaf 16309330147) (leaf 1990795)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 112160387203096) (leaf 117110136283269))) (.fork (leaf 113259898847256) (.fork (leaf 88521357615255) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 98966247473176)) (.fork (leaf 94568200896536) (.fork (leaf 10201686040) (leaf 10939990040)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4473269) (leaf 12550832180))) (.fork (leaf 12550602776) (.fork (leaf 16980598971) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 12214951990)) (.fork (leaf 100065759117336) (.fork (leaf 128108474425541) (leaf 139104664461493)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 13825564750) (leaf 4260111))) (.fork (leaf 4506089) (.fork (leaf 6107389979) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 11677425710)) (.fork (leaf 62126769446959) (.fork (leaf 134702859460787) (leaf 135802505322675)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 121510599237781) (leaf 4440573))) (.fork (leaf 135801968418983) (.fork (leaf 103367511432038939215052822) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 4362543153)) (.fork (leaf 62126769446957) (.fork (leaf 1450033) (leaf 4362592305)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 68727732084845) (leaf 59928551661581))) (.fork (leaf 4496580611) (.fork (leaf 141453323896928613806145684) (leaf 2007157))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 88255274414891845003001860)) (.fork (leaf 13825065027) (.fork (leaf 4276531) (leaf 34637770743823)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 13690830915) (leaf 12214362166))) (.fork (leaf 35738356211759) (.fork (leaf 59927477723149) (leaf 11677491246)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 1794115)) (.fork (leaf 12550766636) (.fork (leaf 11545476112387) (leaf 4210959)))) (.fork (.fork (leaf 113261777895476) (leaf 112162266251316)) (.fork (leaf 4276537) (.fork (leaf 4227385) (leaf 4407687))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 98967321215016)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 4260151) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 1925307) (leaf 14698512460))) (.fork (leaf 140203773452495) (.fork (leaf 152334099125940578825339096) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 17248559289)) (.fork (leaf 54431396159491) (.fork (leaf 1335315) (leaf 483347)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 65427854876743) (leaf 69827243728991))) (.fork (leaf 68727732084829) (.fork (leaf 1946378251) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 1794067)) (.fork (leaf 1597459) (.fork (leaf 1531923) (leaf 1138707)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 1204243) (leaf 738238467))) (.fork (leaf 483339) (.fork (leaf 12214255635) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127819)) (.fork (leaf 3959644171) (.fork (leaf 4362543137) (leaf 57729259986953)))) (.fork (.fork (leaf 942139) (.fork (leaf 135805726941411) (leaf 134705007206549))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 4440453) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 13825064979)) (.fork (leaf 13690830867) (.fork (leaf 11543085075) (leaf 47832446984199)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 125907840344261) (leaf 90719709601923))) (.fork (leaf 57730333745161) (.fork (leaf 1433647) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 113811198697607)) (.fork (leaf 131407143362735) (.fork (leaf 114912455614661) (leaf 14698528846)))) (.fork (.fork (leaf 4456943) (.fork (leaf 91818818592899) (leaf 4342091))) (.fork (leaf 4358443) (.fork (leaf 4243755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 14698143899)) (.fork (leaf 1794059) (.fork (leaf 138003407790235) (leaf 138003676356763)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 62128917192781) (leaf 286739))) (.fork (leaf 62128917192783) (.fork (leaf 113263388508236) (leaf 13825064971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13825064995)) (.fork (leaf 286731) (.fork (leaf 54430859288579) (leaf 41233498071043)))) (.fork (.fork (leaf 548883) (leaf 1712209)) (.fork (leaf 11677319179) (.fork (leaf 23641312026627) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 4260121) (.fork (leaf 1812094987) (leaf 113260972589096)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 11274616843) (leaf 942147))) (.fork (leaf 548875) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 4440509)) (.fork (leaf 15369789603) (.fork (leaf 1532051) (leaf 1532043)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 14698111115) (leaf 13087367299))) (.fork (leaf 13691805772) (.fork (leaf 139639123456720932223631502) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 4440485)) (.fork (leaf 1482805) (.fork (leaf 4473289) (leaf 122606218076303)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 15369789635) (leaf 13087318147))) (.fork (leaf 124808194449539) (.fork (leaf 1597507) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 14698373275)) (.fork (leaf 16846315707) (.fork (leaf 16846315739) (leaf 16846315755)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 10939883651) (leaf 9866141827))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 4424085) (leaf 4473221))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 14698127515)) (.fork (leaf 122606352326811) (.fork (leaf 17114816755) (leaf 9329238147)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1531915) (leaf 1335307))) (.fork (leaf 1204235) (.fork (leaf 1138699) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4309347)) (.fork (leaf 61029271330887) (.fork (leaf 122713866717090412655427718) (leaf 4456855)))) (.fork (.fork (leaf 4424173) (.fork (leaf 140204578889919) (leaf 4456871))) (.fork (leaf 10671579275) (.fork (leaf 1138779) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 100344827885064449117683724) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 4243789) (leaf 68723839311917))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 38924746820) (leaf 47116083781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5653161) (leaf 45639508545)) (.fork (leaf 5472915) (.fork (leaf 5390985) (leaf 37716295688)))) (.fork (.fork (leaf 4964915) (leaf 41478251061)) (.fork (leaf 5145195) (.fork (leaf 5227125) (leaf 5309055))))) (.fork (.fork (.fork (leaf 5833407) (leaf 48592659017)) (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6177513)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 6431319) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 38656098346)) (.fork (leaf 40133034092) (.fork (leaf 39193231434) (leaf 37850546188)))) (.fork (.fork (leaf 4243787) (.fork (leaf 12644987756547) (leaf 111225898279995991999184976))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 30238650343447) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 68723839311925)) (.fork (leaf 106115288719529) (.fork (leaf 97926681115941660810297348) (leaf 83022725570691)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 55530505183301) (leaf 33538124849165))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 10939850883) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 4243813)) (.fork (leaf 37933755179011) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 43433863667727) (leaf 42334217805837))) (.fork (leaf 30238650327047) (.fork (leaf 93696104703966975552176150) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 53332690051105)) (.fork (leaf 1275158531) (.fork (leaf 25841409253391) (leaf 64328209031237)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 51132458639373) (leaf 113261912113206))) (.fork (leaf 112162400469046) (.fork (leaf 1400875) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 11677319187)) (.fork (leaf 140204578889951) (.fork (leaf 151729562420147570182111414) (leaf 4489675)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4358445) (leaf 4342093))) (.fork (leaf 4260201) (.fork (leaf 33538661834773) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 83418980840616371656237074)) (.fork (leaf 4243717) (.fork (leaf 4309251) (leaf 13825630286)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 113811198828687) (leaf 48929945346057))) (.fork (leaf 9346855575561) (.fork (leaf 12550660251) (leaf 26)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.holeEC 9 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 7 2 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), (sz.scIncC 1 1 (by decide))⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.scCapC 18 (by decide)), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.holeEC 7 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e41030081cc404be0c0104388000400e200b106d08071c3f6209d100fbc07441361017b822083c840e421bb1065083ec40bc2017b0e4081ec403ee0c80813dc11041e420721013d809fe15a21bb105d8832840bc2017b04188720407621db10640836c40b620dd1013f879041a220e910398826c413a21e3100ff804c204ff02010e008300403620401000087ac401620d910188806441d6200a10300816840d621ab104d082ac405620da10e58832c204f71bd1013b8051c3bc205910f208300404d50277810080884192203c10f208180417820d1102c88280437820e9106c8812c404be08b10137c0004016204008121c11040e421f3107988090c0a02026f0117c79041a220e9106c881cc40ea2022f026886cc417a205810440826043b020b31019880f4403c61d310e4080b441a6205310528824c4026205e10f188074413a101e380f181c8204e704410318828c43901026f822083c840e420c0101108093c15a201470135838c40c620a310e40876040902058104408210409a2008100f981d4404620d9106408095c38620c3105a0810c4106200310f3087f441fa207d08135c6f4404ae02678748836440ea201f3026882f440b020981009080f4404be02638ee88000204bf0f210390837440ba20c8104e88074402f50253806086f8413c2060102d0826443b420252812dc7b440001025780608064416a2060105e08264436a202538da08778439820f41076887d02049f044101688734439021d8102c08134404970c510123c1b443ea10243822086b4404360223011bc2b4405a21cd10e40876040b020cd10268808dc03e5023f8748836440c22023b8ea881002046f0f2104688034418a21f508119c3d441e21022f8688836440ea201f28111c0804028e02230f208700418020e5100d9808ae36a20bc10113c2d44042d02238060834440b221dc106c887304112203510fa083d040e81021f8109879041a22059106c880d443bc1021b810080884192203c10f208180417820d11050086f04042f0e9106c8875441aa201968109c080401821c010110839440366020f82a88180413221de10da08254402a204010f2887d0204170c6104f0879040b420221072887684040f014700d94080e10a2065080fbc788403ed01ff8d288294203f702510788407de38a2004080f9c314408a101ef84288014203d71f9100004079e1f221fa080f1c1e4437220b9080efc32841d0101db81c88075e3b22028080e9c73041122009100e14073e3c8201cb868883642038f020102c8826443c8206010e008064408021e9107484070e01821d41069081a44037f1f410788832440c021a9080ddc2a440522000080dbc300414021c910f208180417821dc1064881244036700c10ea0873041122009100d7c7d043e220f1080d5c1c44007501a78f2086c4203470b11005080c42028f00c10e888051a033f0201011080f043c820bc1068886f040a22091102004066e0e420e810088878441c2101978000818440801012386308048c13c101938390828440421018f8e088320203170721060881044102200110ff083f840fc1017b80bd81c82030f05a104f04060e0c021be080bfc2f8407c21de080bdc37840bc101778fb087e8202e709e100f04053e3dc205810770405be08820f210d8082c040dc21ae1057080b8439c2016f00208053c1d81016f822081c8410820ce10db08160409c209810ec08238406c21c810070835843ec20f60800bc005c007d016b8e008100202cf0b01007587e8400c2096102b083a8202c707610e604057e10821b6102c08260416c2036100854056e0782015785e086f0202a708810430803aa02971b0106c08052c13021e810d404053e3cc21d6106b08007a02970b010ec081204021e058104408158408c208610750825843f41014780b087d0202870ec1009fc0a843901013b8790801041d821e61073083202026f1e410ee0404ce0cc21a608097c298404c204008095c220438c101278f208318202471e4102d0808843b42006e808fc6a840d42011b8d408045e1c421c808089c7204021f1d810240816041102046104308042e01d600608083c6a040f021d21005180102020700eb0fd0403fe01820921011087d041f4200fb83d08148201ef1ba105d08100201e700eb01d0403be3b420da102d08268201d707210580806843d420ea0800bc005c154100e7835086a8401ad00e3844082a8201bf02a10e504036e08821b0106508128401af1c810069c6a04019f0d8104c087a0201971e2104504031e0b021d208061c2c84190100bf8fa0802ee3c820220805bc0604038100b382c080602015f00a10f90402ae1e420721009086c8419020b2101904029e3a4200a382c082102013f0d210e60814843b821e4104904026e0b020120804bc010401271e210640401be00de00c08043c021c0181008f871086a0201171b0103108288435010087846080a040f820083854087d0200ff0201011080f043c820bc10e108390418421bc10460810040842082103e0800843f820fc0803bc0804018208c10140801dc00f70ac1020081f043e81007780608700437821e4105e0839043b8203c101408730415820cc10fa0401ce3b821cc08037c73041b82006b82e087d0200cf09c100e04018e3d821d40802fc01041d8206c1002dc6b041901005380608730400a60cc10fa082b0409820280802bc030405821cc100278330400a704c104604013e01821f4107a081d0436820b4101a04012e3a820d4102a080002008f094100a08000200871e410720400fe36020641052086a02007702410e2083102006f068107c086a020067044104208060400820e810fc083e040f0200270e40400be3702002b85c080e02004f1b010ec0836040b02098100c087a041d0206810d404008e15020280800fc720400370c8102408005e110200808005c08043e020f0103808002a00271b01058080c043a020d0102804003e0402090100808780400170401000083804000f060105004000e04021c010600810041002) (ReplayFast.packedGroup 6 0x22301c983644060605108197c1c84044203c10f2082f041a221bc106c88144405de1e3101974088e0e4200c100a382b443c2209d10f18838240a220d110f2087a240c120e8901abc03243e92037b87a487d0206cf044101b380dec11121ff10e8483fc40e92019f028080d5c1c62022301c7c35c4028e0ad10740806040702034902c082e04130201210d908052437021a4901b74088e0402022301c9836440a22032b00c5c1fc43c821b4905a440d5e0706039306c880cac06ae02e281c1c08041e42072106b88051c15a20e8100c081dc40702034902c081384170209810ea4804841a921b2102a48252402921e4907248192434920c81052483624391202490e248162402120c4901c1811241092004900c580d7c0fc20031028887e241a220f890f2081e2438021b890171810041712038881bdc11041e421c810ec0828240902058102708220419a208410044806041dc21d890484808240102036f071880dec0a0208d10fc882fc41b12037f01c780e5e1ae20147056883a040b12098881c7c0e3c1b220393868882d443c820bc1072886d4406e5038f837880cac07171af10005879041ce2038786888144207070d710e448062400c1037f810d81bc4033d037b879081c8404620c8106e880dec06871e3101a180d7a06f70511068882d443c820bc10f448182404420e510da883a2406e6037786b887224021206890d4480d6a06e700c10ea0873041b820a89017d40dbe1e42072101b78320438620041060481b04051209b1000880d7c13a21c890288838241ae20b510e6082f0436a1036f879081c8405e20bf1076040d9e0e420c89024480d9c0585036b814d81442044708890e848067c0a020223017780cac06af0e010f20818043b821a9100d940d9e0e420367044487424033e0501015f80d5a06cf04410390872043b020a0902c08138401121f09048480d7c0a220d110f2087004044202e301ab80d3e0e42034f000940d8e1e12065081afc1cc43c6209b104e840d6e3a820c01072880c6e03f60000813dc1c24060d02438121809ec0ea2031b01a5838c43be2024b039083144048e1d09028080afc04360357811180aea048f04410e408091c3b01024b812581c2406ae01e1036886c2418a21f510268819840b0201310598869441611024b812580d5e18c209e10f208168438020eb10171836420497024b062882bc434a2013101a9c2144060d024b812580dc2069f00f10184814c2069704f1039040cfe0a620d00818dc0c6c061f0e31079880c3a066f033706c840d0e164209d08187c11041e4207210e2880c3c0a021d09011880d0c1a1204710e18832040242050900408160409c2088107708242409021c81019f8110402121e090d28826c4026209d10330878c41c1205110d3083444068f1e41030440d0e012e034301a38010419c2024b827086dc4049503478220873c4067d0343822083c8439021d810504812040b0204e104408210404121c0900408010419020c090360810240ce20011019f40c3e35a2030e819fc314415e10097822083c841dc203f102c082e043b0201210dc08025c3901030b8f1080102061f0f21039080c3c061608090e18823441902009b066840c3e08820f210390800243fe20ff10187870c4190201210123c160409a202468187c3b04061e0ce0819dc70041c021bc10f208180417821dc10d4880f040365033783f881442065702010e0083944080201b3017bc1fc405ed030b862887144061604e1067080dc406560af08185c0c2c1e41033380f886fc405bd032f84e88784415a103038f18827443c220ad1018180bba065704410790801041d821cf105f88720411a21d8102c083342064f1ee1076080fc406270b810dc040c6e3be2031f062880c6a04d705a10758836420637031b0280836441a221e41060080884062e026b018982b42064700c10ea086f4404261e4102c886c443b821de10da0873041da20f410048837c43e820da10648833c4056d031b86c88086c1a220b510f2082f041ca21b51018d40c7e11e20ad1062880c4a0637031700d940c4e12e20312818bc35c40627028701b880c3e09c21b71012340c2e0be21b710468803443ea1030783308078205bf0001078887244178204908097c04bc0401027b8798809ec058f02c7016f4001e000e0c908181c1c8401821d410e008380437821e41030082f043b821a9101e08051c03661cc102808074413a202ff869081a4405f71f4104f883c4205ef05110da882f0416a102f380f88078204671d41060083944046600008177c08043de20ef1020040bae09a21b7105e88160409c209810ec08048419c203d100bd8078a05cf00930e4040b8e040206f10d788100205bf0c5102288134436e2058102708760402420ce101b880b6c1c6208f1014582b4205b70f2103908714415e202d7816780b4e386202f1064040b3e088200410760873c4027d02cb867883682058f0721015f80b0e09e20e30815fc1c8411e202bb807882b42056f06010d4883c4205671f710788409ee04f601f28157c138419c102ab87b8813840ee1025386308790404420147012940a9e00a202a3830086ac2047f02010630827843c8205a10e0083ac4047d02978630827843c8205a10110839443b4201b2813dc134436e20bd102c08138413021d81009086c8416620b71067080dc407a2027a814dc344416a21e4105e0808841ca21b510103409ee04f60501010d8088c15a2029b014b80a7e0e421d710748836440e621d5106a88002c12221e9100988274414a206710d388784414e20b2104d840a6e3ae20dd1014b8071e1d22073100e340a5e1a220b510f2082f041ca21b5100d980a4e1ae202868147c01440ae201e08145c25c4050f0c5100b887b82050704410740807040d421e710e404071e1ce201310528819c434e20a70813dc11040e4201e30138809ec1c62017b05688071c03ff0c3105a0810c4106200310e38824c43fa21c8102f0831c408e2004080e3c1c8404ee01470ef08095c04bf059104c883a441b22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e104b44121e0e421e110dd8805a209071d410630879041ca203e6823fc110c1ce2047b0d4480b7e3a821d29075480b7a08f700c107548000418021e290f20802843cd205c907a486ca41cd21f4902d4411de01820609011080c0c0b5104738334800c208df09c10e40411ae0882045702f0872043e1209c102c086c84399104678d34829a404d10463875486ca400021c6902d44110e3a820a890e9483aa41e22049105e08724408a70e710000410ee018208a9005487d0404420dc9064887904014206010630817243522043b0213c2a24084d043b8ea0834a41e221a890d94810ea088f00c107948111c08a60443022fc22a401521f4101108324407821e41030082f041a220a010de080d9a087701e10634816a206cf02010488809bc0802046906c84110e0402072105548090c04f609110f18839c413a21e11022180884192203c10f208180417820d11050086f0404de040106c887cc40de2036707d8838c208870201022081c84018200f101cf8030c3c821b4906888708436220c21022183d243e821f49021d86a4410d2049103008168417820e0100348724408021fa90000809bc11120d910e4083ea408ae050103d487f0208771d41022d83f041e221a890368810ec00021e290dd4802840b4205c905d483a240b51043b81d4835441b221f31062880f6c087600310444876a416920da906d04116e14521d40822bc1c843b020a0902c0813843e12090902f0876c4136104538060831843c821e890304808841d120f490fa087d240b521a8902074111e0e4200c1070483704151209a904e887844088e044f86308790404421f410054803c41552091107388030c073f02d101cf4111e0402072100f081b440e1204c105548090c12220e7101ad879041a2204430225c112c3522060107008111c0801044b8390807ec0016044784448314401e2043a8221c1d440446043f8f9883642087704410ee4813440b021d810e4080b44075d0437851483c42086700c10f448182404420e890fa087d240191042f80d486aa208571e4101ad4109e01821d41005487d04192206010d4880faa084703f30ea040f2e12521c2881edc1c8400521ea900e080e6c1f1104038d448078434c20ea90000808a40d521aa8820dc102c1552041b0288834443c82060901108394408060c29020f4106e0e421d4103a881ca41e520243020d8107c3c820d11074887cc407b603cb0f0886ec41b920c9104e8814040142060100488354405521ca9050086a441e2200010114832a2083f1e890304808841d120356820dc11041e420721070482a2413a21e1101ed8063e3e6202d10e68812a41d221c8106888760409021e4102c08220409a2008101ad877241ba2018e820bc080418c209e10f208168438021e890304808841d620e89074880d5c082701c90544810043d9206890207c0ca406b5040b810080304115200a90fa08088407821e4105e08344437820511074880724080f1f29020040f6e07b60f290394814441a221e410304808841ca2040381ff86ca406ad03ff8ea080fee151203ea81fbc790407e70e5101f540fbe04021d410da4834441d220b490f6480fbc3a520b29078881a241c5200a102e440fbe3a8203290000872441782049101f5c74a41e2103e7869483c4207c71e4101efc34441d2103d3872886a443c82060106888380407a503db8390814a4079603d7811080f0406ce1e4105e083ec41a221bc1071880f4e05c60e9081e5c0f2c185200c107a487d043e9209290099c7504026605c90094802840b421e290714818a40cc20a290ee883c44000203cf8114870a2079705110688879043d1206090744830a406af0357006040c0e3e921f4081d9c0804072603b302d880ebc0a220e9100e481004060603b681d7c1cc43c62039f04e88270439921b2102c081344075d03b3806080ecc1b2205110488878c41ce209d10061879043b821cc101b98370435221f410300822440da20e01028080b8c1c6202eb01e3c31443b9100c38100811041e4207210e008300408020001044487e44018503b381d9839c4077e03c38ee08790438020c01013740efe06e6049105e0877443922000081d9c0804088200c107488072407661c8101db879043b821cc101b98370435221f410300822441c0205010171832841c620b91017583dc409c2077101d783a02076f03b7010040ece04021d8102c08060409a203af07408070404e203b301ddc7904076f1c010f44818240197040107448032a076700c10214820a43b821cc107048370413a21f410014822443f920031028083f24176207c90038820c437920bc881d7c0f240da21dc881b3c080404420dc9064880f043c8200a1030082f041a221dc102e48280413921a910de083a2406ce026f074880724080200cb8f64819840d11026f8100824441ce2026e81b3c11041e42072100cf836440a2208890778878c41ce20ad104e8800043f2201fb0e60835c4073e00c38e4082824090204e1044082424010200c301af407ee03f61d408111c11040e421d4103a883b240d92022301b3816c4359200cb01d1c0884192203c10f208180417820d110ee08280435221bc106c88144405de02e30f18839c415a20e3104e8800041f6203a306b88730403f70a8900fd4032e0e4200cb01d5c35c4028e0ad1007880e7c0a220d110f2087a240c120e8901d182744074f0e09033082b220747044104e0807040302034902c08260436421a490e64878243911039f8398878c413a209c10e6480704073700b30d904032e07260d91028881cc43c620e7104e88032c1c6202e30e0080c0e1c021e41030087704352203728065c1c840196033f8644812241f6202c901af82b4436420ef102c08002c19a200890f8487e44067e08d08065c3c84019600ab8ee08790438020c0101778000415a21f9100554032e1e4200c10e6080dcc1b821a910fa08180411220e01028080bbc04620ad10055c270401561cc902c082424199201810270822040382050902648232401960c808111c1c84065e) (ReplayFast.packedGroup 6 0x20107908161c3c821c01060087a240c1202210728810040002026f0744822243f220c810291816ee39321fd102dd4148e3a8206f106c880c4416a200a105e080a6436a20a290291416ee0e421c31004b819840b7605a882afc051c02b60221064880f043c82060105e08344414021bc102af4105e0ec20a8906e08105c0b87014700ad8088419221e4103008344414021a91001383a42082f0201079081c8401821b010ea0800640b561f4103f48105c0b5f0f11072886a4409221e41030082f041a220c6102a18380439220e7104d48244404de000100f0810041b221f9103848222405c60c810e4c82c8418a21c31004b8722402261a810e90816bc0b020c9900d082ba40741041787f48003c3c820c010f44818241ca20e890207827840b420eb1020b816fe1ce2035a820bc105c0a21040f820781c24004e05b7033081a240b77010902c7416de36020b01077080fc40b020b810e9082d840c9205b30d404003e36020b0106308150c1ce209a904888078404a2070900078222418a205af0d408044c39120ee101f88160417020b610324816ce1d4200eb040c80182022704410d80812641132011282d7c11040e420b010e908026415421e8102c0813841102098107708242410c20d810e4483a8439020be9010c86fa20b5702210648879040c0204290688828043522053f0013c39c403f6000082cdc7c6401821d4101e78162c0b0e1e410e0087a241ca20e89021983c4435120f49023b410ce01821b010ea082c041e320fe9021981c640fd201eb005b86c64163201c102cd83a8208670201022080304160203190fa0810cc14320911005b810040942088907408009c3902018101c0827040b020b8101ab8746416c20649068c8146401d60419048c4162e01821d410110879040b1503cf8ea081d8415120dc100f58088419221e410300879a435220e6901e783c4203d70f210390803043a821f4103f4802dc36d201c101ab806041fd20581078886c841ca204910df48790417820b2102a18724419020e7100f5402de36021a810059802dc3a4105a78178813ea0b370181029dc160416c1039b80e080e6c064104bb825d814ec0b36011882cfc02a411521f40825dc78641c1204bb02cbc78c40af705430f208107a0a77056f029d815ec0b2d015b80a38056c05dd059782cd803ee1c32014701108324407821e41030082f041a220a010de0806ec05de055f82af83a420b3705870047c79043d1206090047412ee0182061900dd830043c5204bb0dd4415ee0af60f3102cd412ee3c8200a102d08770439520069025d81da401f5059b80608166c18c209e10f208168438020c010f44808841d620e8902cb838241e92059e82cbc030404de0d910171830643fa2059700608164c0fd21f4106e08167a0b370e71013d8161c3c820c010f44808841ca200010744807ec0b3605a382c981fa40b3f0661023b4166e01820597850c80dea0b0f0c2102c34164e08821b010d40802cc3a42058100c083b840382021902c7c31443911058780608161c3a81058b86108161e1e92056a82c1c6a24081d057f8e0c870a20acf05670580415ee1e6205430f208107c1c120a8902b982784082e057782d083ac40a210573813d815cc081d05678e9082a840b0208810230821840acd0573879081c8410a20c19036880d6c1ba20c8106f080bc4046204fa8207c103c03c1056f8060802a411521f4101108324407821e41030082f041a220a010de0806ec06cf03670205414ee0a761fe882b5c28a41f810567807583a8406d20060829dc14ec0ac70dc90648802840c0205c904e48023e1d121e3101d3414ee3c62053a80efc6c040242008100ef8160411020181055083a04038204a1004740efe1e620e7101df877043c821c01060080bbc0abf026f06c840efe06e61a91030083804077e02ef06c84156e024201df005bc1604138200b682abc7e840aa704190d404153e103204ce82a5c382439821dc10f2087a240c120e8901d3414ee0e420d7100a38006401e20f31029d8151e3c8205438214834440a7f052f0100414ee01821d4107288107c0a6f0761070482a241b821fe9078887d04079f0fe903f480d5c13821b69005940d5e0e420b0100e0806040b021b2105b086fa417d20ea0823dc03043a82047b07a486ca43e820357049481724025200a102d0838a40c5203cf0788414ce095603e900c0816043a91010b82c082e0416c206490085414be1d22051100e4877441f9100cb810083cc41d22051100e481ca4076e0373071486a4410d200a10300816840b920e0105d48032a076f1dc10f2080eda0a571de906f44149e03c21a8901948140a0a4700c101b983d241f81051f83b88146e0bd204e104f4413fe008201e9027f821020a2f04a107404144e3a821e890304839441d120f11054482b220a1f1ee903744142e3e420507805083ba40dd100f384a486ba40b0204e1057480ba401e5050382158770209ff058104a4413ee0e4204f10d6083b0404220ce10270873a209ef1a890788413ce19d21aa88277c1a4409d20ca88199c0ccc3a8101df82208048401020581044080604090201de8275c39441e2104e780dd8078209c71e41026fc318405e504db8fb88078200d700c10630879040442006a826bc3da41242076906544123e091e01208263c7da4037604c70e604134e03c21bf1016f4133e11d20ea08265c790401d104c7809b83002024f012700f04130e090604bf80f080ca405bd04bb806087da403761cc1050083d240c020c910fa0412de00921fa08059c6c0401b61a810740802cc3a4104b38ea083da412420e5103b483c440d2205208257c1a441e2104ab87408070436d200da8253c760409020d8102c08220413020461043087a0436020b010087803ac16d203690fd086a0412c20ea08251c7e8417020648824fc110436020b01037086b843ad20d690230819240b020b810ec080e0403bf01df0e404126e0b02088100c08120415420e81024bc72040ad21a808249c74843501048f82c0811820917))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4410e6880b44390106878754800020d07018101c081604170201210dc080b4c0cff05f7064040b4e1e4202d30390418fe04e60d810291819ea05af06530089c19ec022605a701858260406c21a59008140c2e08820f2103908196400f21fb90124809641c720fb90d608720419021c3101854044e1e4207210d808106411d205b7008986a043a420aa102c08220410820539004080b5c0c7d011382d98260410f200790fdc809240c7e0113015083ee41491063f818c875c40c7d05b3858080d8434b205b2833dc1c8408fe1b0082abc76641b21047f8ec08360408fe010f02c0826043d420819023087a040aad052384c087a04007d04a78304839440bfe05a8833bc19840ced0653839086c040ca61c3103608129c0082041904748210436c2056702c08260435020b6101b08148a0cef04c103dc80c1c3772015f86308171e3c820bb88329c3c840e421b0103298106411d205c702b383204350202f10d6082da402be0ec08329c3c840e4204a7002480bc40ca5067384a880ee411b1066f8de4876e41b410307826080c1a0cd71b010ec0812041b02058104408260408c208610f40803ac006e06678030811fc3f42081902a94198e0c4e07d0832fc23641b4104a782d38129c1b720040801bc00dc360104938d80821040b4e0581034083e040925065b81008770436a21e4105e08700416a20401048883a420caf031106c8412ae0b7209b9055c4129e088204a702d38050a00cf00670255418be0e4204f100dc415fe0b120fd102d383b020ca71fa10247832020b4f08410db08160413020b6101b08040a096f02ef074840abe055e08e08325c692413020348831dc75043d720eb906d0410ee0d721ab9055c40f9e040200c1025f81c2407ce0d71021d808e438720839001c87f641fb207d90dec82f6407b21dd9015c8376439720353056c81c843a8204f1065c813040cc206d90368874a41d52063b0321c3c4405be0e510714837443c8200a1068880b6410521e69066c817243eb20e69026c8190c3e620e7107484190e0e42064305a0834e41fa2058903258160410820461025b83b020c870f210390803641a720e71028881d44165204b90344822e402120931032181604024205a70640418ee01720a89031d811fc04e6065302bf818cc0c5d06538ea0808a43b521f390000830043c520a010f20802840c0202d90414833641e7207390d9c87d6409b20b39019c803643a720d39008483f440b1206430327c16040c971e4905b08092401d60647871c87e840917048b07244190e06321d710770814e40c7f0939009c415fe1b421b110f20815fa08ff0b010ec0812040b0208810230821841d4200eb023f418ee0e52057f0f20834443cd20e690f1c836420c6f0249071c415fe1802075903048394436b2057e8319c7904180207590304800041ce204028317c0b6410521cd9066c87d6409b200d9062c823620c07060303b84187e021605eb8390878440bd5006f8220818e414721c80830bc25a40c0704e1047040f9e040200c101f38180c0c2e006f011c870e418720439041c800e43fb20fd903ec86f6417b203d90eec837640c3d061782ec83aa43a8200010194874a40c2e0f110728879041a220e710394814420c2f0a890e60877043c8207590dac8185a0c5704d904ec4189e10821b6102c08260416c203610311c03ac01c1060386948180a0c3f0be100ec874a40c3d06038ea08300439221e4105e08770409220602830fc1c8401e2061f054486a2439821dc1075487904180209210dac8000404521c29029087b641db21e11026081b6412e2010f0085819a435b2002904288070404e60ad8830fc75041e220e510f208344405b208290e6c86c4419b20c59075480b7c0e5204d9030f8236401b203530fac4187e1b420f59028840f9e3a82059104c8879040c020e5102a887304151203e68037c186c3a52006e830dc2a2435121cc10ee083aa43c820c0103ac86d6400020229030bc70a416b20613873886aa209ff03590638813fa097f01e10d44812fa00df1d41030383c4400de060f809b839420c171da90e144181e3a8202210648879040c021dc10d488180e398205ff854483c420bf702010ef082f8407c205cf8eac8100208771d41021d8166c028e0c91030086a4418b205ce82cdc108c0b3505f78d6083b020be704410790835640ab2095900ac417be360208410dc08160417021d2101c086a0436d201c082f5c00a4038105e7879082c040d3203db0f2c4128e0e4201c101ab80e04034208e902514178e1cb21a8082e3c6c0402420081032c8160411020981023082a8434b205c682efc03043e820e690110879043cd1046384288078206071b0100c080d240b0209810e908692435020a590e44411ee083202588261c23a408c21fa08155c3a0405561c58823fc23a43f41059b8060875043a520c5902cd811fc09860f11022c838a40922047b005082f040b921c9107a480c0c08c5047f8d44811fc08f505db822081c8436020859002c87e641f3207990dcc82e6401e2010b80c08042c070105d78638801020ba71b01058081b84093e039906b4827040c92002b801580702090700c106308120c3c821a8907a486ca408ed042385448750408461e410688874a41d5202df0788839c40a2203d30ecc80fba0b9f03fb02cd4172e10a21c9882e3c6a040a4700eb05b4801820b37022106e4832443c8200a103008166c1b3205c902cc828043522057f8ea0834a41e221a89020183aa408c600010114815fa0b37058700f086a24098504bb8294812ec0ade0f310390803043602039b02cd826640abe019900b88148c0b1f076106e0816ac3e8207e9005b86da40382018101c080d240b020b8104c086c840c921a490df48212400c2089902c74148e0cc2058702bdc790418a21e89030483a240b520477008481fa4391200b70d2486da41302034900e040e6e1e420b010f4c83a640d32055f0d4c8105c016e1b6901cd4105e153204a1074080aac1a01059b82cd8105c0abe001902bd839c41222) (ReplayFast.packedGroup 6 0xda103cdc0ea40dd1079787e4836420e9f1d410438819141b4107038060875041ca20f11031d821c41da2060104c8877820f1f00c1005f81e0a0dcf1e41072841d1e01821d410d2282914048a1c45062281504088a0845002287e141f0a07850dc282e14070a074703738012c18021e290f20802840b221cd90d88877040f1e1de10da0873041b42070303c141b9e0dce0a690754818fc36f2071703a741e4e3bc21fc104c887ea40c02040502a8873020f1f1cf903a141d3e04021dd103a781aee1df21e4102c881c141c821de10460810843609074f83a180284053206d307e041d0e1ef21f2103a141b4e162209850369873040aa2060103a741b4e05f2040502fc87f04368209510ec286c1417820d850460418de0242008102c0822043b120585031b41b9e0dce071701d481b4c1b4203790438818fc014206010dbc826140e9f099100c287784118209510d8241b9e0dce0a7900e741d1e3d0a01f1038b81d1c03c2074f035d41c5e0982063f0dbc41d3e0402068f00f083a1418c2074f0f20870040e2e040083c5c1a143b7209f8835dc75e40d7606c283c3c1c8400920d090169804840a12008102c081384110204610d7486a140f0d074783a381daa0f0f08110208803840b12044883b5c2a1403c10737839b80a140ea60d7103b541e0e0b221b110610877841b420df107e041dae08820f21065c81dac0eff06770dbc800fc3a420aa10f4081604110209810420802041b020ec1002081dee05421ac1017341dae390a076b016dc6de4190a003f0e9082a843d02058104408260410820ee100408360418a202da8347c1a3c03c1076b8100813040ed601f100f0831843af209e106bc87904014205a105e086fe412420bb9077c80a643b420579023c86ee43982048500d4822143da20fc1017c836840d7600850f8283c120ed7020103b581afe3c820591041481c141c821ee9046086c14160a06e901d48108404f21de1047c81b6c35f1076b822083c8438020c01018282ee41df2004b0fc881dac10820ce102c0813843b02012106a4879243a420e49064080924006e1af903b781afc0eef01e10d8481b440ee61c81015087414149107738f10834140fc106bf83a381afa0edf07210fd882c84182205050482804143c09076b810083b0400821ff907e88381411f20605027c8764404f204010358828140142060101bc808143e421c0506028368411821cc10210800841f8202f9020287f020ea70441079086c040cf6072307608010405421ac10e40878840ea507678ec8810020ec71b01042086d840b0209810e9082d8406c200eb00308059c0ebf08050d4041d6e07420c9907504135e1c121e310748834443c8204d6836fc300414021e410300834441c02067f8100836441d220911011d41cde0a520737000281b441d520729033f80b5c0dbd067f833f8012c039e0c00833fc3c841ba206770dbc800fc3a420aa102c08220410820081033f41a9e18c206a704f041c7e3ff20fd1013c823e20e6f073706b883c8436020ea9038f81d5e1ba20723076086b040ea70c810090802040cb2058104408260408c20aa10d2c81c4e01d61fa1020c823a40b6507238d808210436c205a702c082604083208e90e90816ce0b661a80838fc012c0e3e0c00839bc1cdc1d5207230389805fe00960c010f1487904014205910ee0873e40e85072386e881c8c14d20ff903fc83d6418b203e3010086fe41df202f90e6087c840aa200a1030082fe407f206b104c886d043bf20df900bf41c8e18b20723037c41d3e1af2074705e0815e41b4106d784dc81b5a0e9708b1020041d1e18c21be104f0879040c0205a1077c826443b4207438da0873040bf202f8839bc6be40e6e0713039fc29a404020ea9002581b6c180208f90f2080b641052073b84fc809e403f21f58839bc37440e1e0733879081c84376206ef0249832020e5f1e410e004124e36021ac107608210436c2049302c082604083208e90e9086a04006e05b28391c11041e4207210d8081b440e46072b8d7c819ac376206ef0037832041bc21ac1027d83b043df208410dc08124c3902058105c0810643a4203810d40800dc1c4201c08391c1c8c1b4209a102d081c9e1d6206a28391c1c6c0e3f1e41068881a8a0e3702010e0083be40e2e04010308812dc03220b51030082f0413221b510da087304137202f8838bc1c5c014207790339877841322060100c88155a0e2f031102ab41c4e0df6070f862c81be20df71ad1037d4173e072205ce8385c79e411810707826086de20e0702010f1482804014206010e7c8380405f209b9020083aa40ce506fb810081bec35f206e70f20834440b221dc107488155c36821cc1057c822c40dff02f90200873e401420cf8837dc7c640df61e4106008012c14f20d9107588168413420da1027c81b6c11f106fb868880b6401f208290e6c86c441b22055706d0829e43ef208d90fac803620de70d110ee081bcc1d2106f786d083644134205a1075841bce13521cc08373c30040dcd06ef80408220409020aa10037800dc03bd06eb810083ea43ef106e787548012a014f00a7001f41b8e1ef209910050818040ef20871032f41b7e0cee1b788331c3f440b120b7904088198a0db70fd102c4819ac0926006f076041b5e0ce604008369c1b1c1b4203a90025830040d9f1e410365c30841f8106c781bc81b0e0142029907e041afe18c21d7906bc8790401420bc1060080a640af2004b06d081ea41f8106bb8df0835e40c020bc104c8815e43bc20df106d041ade01320aa10270822041212097900bc83e220d670e410f3c839e20d5f0679046c41aae34f204008353c79040b420c0107588012c14f20d908351c1ca41b21017f80bf80d043eb2027880bfc05fc0401069f8f20830020d371f410e3c831e43a71059f82cf80302030701830d5841a5e3c820c6101a941a4e3a820609072883c4415121a8905644130e088207210d80878441d0201c10db482704092d05678390874840ace058100d08130a0d1f0c6102e3811e20d17)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa248443c7c24044a01e28441c03041ba206c706128162e0b161f408363c1b1c10f5087f8688828040fb5087b8390813c40ea506c78f9881b1a0ad704f9000041b1e0f4600c101e287d0404420c910f20818041a220a0103eb8011a0f470877039041e4e0e420793003181e8c18a206c702b58219e384a0c2507808219c10ef04f1031f4219e0e42034b04338012405a6012100408160411020ee1023082a8410d508738194821be1ce206888435c6c04007e1c890fd080184083208990d404219e1e4207df03a9800fc3a420aa102c0822041082008107608010401271ac100494218e084a0ea0842bc1c841bc21ac1042b4217e08b2035b0544816a210b71d41078883f041ca21e4106104215e3822021082b5c3cc40ad5081b840d873021087027104124206e01821d41051487744105606e9076883ba410361de0841dc77040aa21e410300870041075084b801f81c8a0ad71d4102b5879040b221b110ee08730410960842804dc026c05a5084b8177838040c021a9105148211a108700c104198778408b60ed10367415ae38020c0101778095c096e0d910100877440002061107ac810043e8a1de104c8818040e9e07b2806fc110436020c85057887b84004a1a510d40872043f8a1d09006f41ece10e20fc503cf41b1e3a8207c50de282f141e62063b0d8881b1c3c8207b3038141e8e0f46083f02b587304098208428423c7504108e0f108421c05041e6208430425827c4109e02ee8429c1804140200008427c030438021bc10f2082f040b2203c105f083d043e81084b8ea081ecc3c821b11042383c4435220601070080bba108f1d410678836840752050e8421c03043a820ed1022d83f04184201ab8f20808841ca201ae83d3c11041e421d81009083524390207730640415ae0fc61dc083d1c20fc01821d41012b81d2c398207a3038c83d0436820f79005080a640ad505fb83e4836420f4700c1022d81b3c1da21de102c883de43c8200a1060083ba40f460a91014881304008d074b8ee0815443c8206010e008300413221de10da081d2c152202910023817ec0f4e1dc102a8879040c021c0104c880614035507a380608750439820ed101ef8778419e20991030081e8a107f04c101e2420ee132208378ef081d2c368108338060816443b82082f8da083d043981082b8ea081b1c0d9e0fc1031d87c441842003b837383c42103700a107bc417ee040200c10ee0815443c8206010e0083004132201850023817ec36820c790f288206c007501ab82fd806ac368106cf806087d040d9e022080d5c080401821dc506e2806ac080107938ea087b040f2506c38361875e20f27045b040b81e4c0fff029103ff806ea0f2700c10ea08208c3c8205910d8887ba418c20c210ee080784398206e907e087dc407520719076883c441b420be10714817e401421cf903c94209e1b121d2102c08762210471d41072883c4401de01e10ebc827841af200a102d082f041dd21da102bc81ba4398203a901654205e3a821eb9075c817141e62081706d04207e1182028103888206e0842040082e7c173c04010817837480de401420ee88077c75041e2202330fb880d14075200ef0e604204e360a0e788365c078437e201f103654203e3a821bf100f880d6c3c820c2102b54201e3602080705804202e38d200008403c1b84138a06c48401c79040b0d07ff860081fee0dd21e410f744095e1a2200bb012b41b2e3a82035b0f20828a407be06ca800bc1f7c190a0c51031f80b4c002e1ee083fbc038c007d07f3863081f8c04a507ef8270802620fd7042b072041f9e038a0d6883f1c79040f671c01017741f3e088200410f6281f4208770c850f704195e190a024280e5c6c041d8a0099012486a04083206c483efc11040c7e0753001f874843d02058104c0821041b02014281efc03041da209f10ef081c0c3c82059083c9c198405f104ab8100803043a820a290255870e4358a1de1078881b9c0b2104ab825586d040b2209910f20818041802019103c981f6e0fae000083c9c3d641d2104ab8100803043a820f4102fc812ac3bc2059107bc8790401420c010dfc83da43d120609077c8394416220299017c83c440f0a0793002581fe4150a0f590efc81c440fb507938754877440f260fc08255c080401820ed1025580f7c0fbe000107548774403961e410e008100412a20fc1014c802840cad07df8600828043c8206010688838040e9503df83fc83d643bf203e30dfc412ae040207110458812ac150a03df0f2087a240c120ef9017c81f6e0d121b290744412ae095603e30e6241f4e04020c010f14828043c8200a10300803a4158a0e0102558100403f2020280dfc0304037e1d4083e5c18041921018380288060c03c107bf8100803043b821f2102a88768436a21e410050818040b420bc10e0080b1418021bf90e628331417720221026283944118a1ab104c88278416a21de10da08018c387207bf03e5808043a8207d303ed81f7c0e8a1b45006283c44087607cf03d341f7e08b20201006080d6c1ff207f9024280ce40fbe07190efc81c440f6507df834d803020e97074b010041f6e04020f4503a5c36441d221f4503a541f4e03c20a85021d81f4c1e8a004b03ebc77441b2107d381008750406b607450da281e9c1e2207cf80a8874a40f2d07cb810082d141b2107bb85b0825a40c4507bf8ea080e143e7203450114813a43b5201e103df81f1c0f8700c103e187d0418f21e5103dd41f1e04021d4500a280ac41a8907bb842881eea0f870201006081c640f8507bf8100815140f7e07c38efc825140e221a7903db41efe01820c790f2881efa02770041009d831c4390107bf810081eec028a1e450e9c41eee167207b7819c874e20f670ab9054280ce41c8a1d3883d7c1804032206a283d5c080401821c390fa0808841b920c9101e083aa43c8200a1030082f040b221cd90d888366414021bc10da083684000206730200822c434f21aa883d3c080401821dc102a8879040c02022104c887d0438721de083d1c21c40f3f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49101e98790417821c6900748724406c60000849fc71a41d21093b83848087c126f01710e72424ce0dca0400810fc23cc02d608fa8365c1fcc118e06ca8489c19940bc5092f82c0869921247092304d282d04086201a500b2824bc0be609130272800fc3a42009902c08138434ca1ae9010f4244e35ca09130672424be10820ce10489c160409c2094904708087e08220ae507b0423fe11fe02e5010b87cc40be6084102c087484043e06b783918212c124d043b8628810ea042f0201010d8089c03660e510d48812443c82060105e0834441c021c91010b4087e040200c1010f826940d6e072302f987cc40b4a021b0e728089c39820c5900d9822441ca21f410f2082b041a22070507208244c1881022781008770436a21e4105e08700418020226810fc087c12571f31048dc7d940be61ce504208031c109506b7801b874840132058102708210434ca1ae902f987cc411ca00e50f328369402ca01a50edc8238c398201d303b081adc0ec908e38ee08768436a21e4102d082f04180209a105a8836841b2207f906a88000211ff1ad1046b8739411fe08e307328249c115e09a5001b874840b020841048d4249e124609a505a0806940b120f6104708138419ca0ce10272817ca124700370e90802640b0204e104208699435d205f30472803943cca0da5048fc0594379201a48471c05ac098208fa80b5c08043b8208eb0f20811a43e52016a847fc23fc11c609a5045787d94118e0e648471c238c0a520723048dc17cc3e6200438260823ce018208f3038c8245c3982090f05608394400860280848bc08043e4205510da8802840c020bc104c28061416a208c10489c364400421b048487c750439821f11021b423ce040208f30485c77040aa21b510f208180417821c0100c282d441182028107488364400420f650200423ce3a821cc10479879041a221ee906c887744120f0a290374423ce01821d410110839443e820cc104f8823041e2201850678818040f65040782348101a11bf05f3001783a0211c708e30732423ee01821d410e60817041a5201270f8882b041e2206e703594049e01821d410fa0806fc04421f7100934238e01821b010391817cc3e6208eb0e6081704044a0d2903b08070c0eca08e304b28128411f605810d908748437d21a810398828641d22089b0fa0423ee3ae21b650ec482d9408c203650fd08292411d21d648471c238c09c208fb0e908160419a21f09046f423ae04021dc10da88790417821c01060082d44032d08ff84698269411fe072302f9823ac11e605810132825243a4208fb0270817c41ee208e105528369438b201a503d286f2402ca00290f324240e0f4a1c58847fc6c040e4605f30475823cc0b0209490e90823ec09c208e104f483694034a1bc900b28799408220e590d4082a641aca041902f4423ee3602077104b48159411ef1fa10030839640aa508f38d8082c0403021a650230815941b4a1fa1003083964034a08e9020c86a0437920aa100b2822040ac208610750423ae36020bb104b281284034a1bc900b28799412921ae902c08138408c2009903af8018211af08d707328314411d608ef04d28234c115d08ef8d80816940be60841067086e040b0204e105c0874841c92038101f881b141d0201c10e44819943f4a1a808475c239c115e00a384d28022c0b4a1d210051817ca11cf003f04b887484134a058105a087624118701a502c481b1211af0529046b8230c1087003f04b887484134a058105a086994034a058907b04230e118605f30f9881694118e09a48461c210419c205810270874840be20f71004582a94134a08c304638790405de1dc10e60808940b82084304274238e0be20f71046fc2a94104905ef8d8082c0406321d7102d2817cc10820ce1053286e040b0204e1044082e043a9202650e3282cc418ca0b710e90817c41ee20465043280e0407e20065055283a04038204a10d40817bc1cb21fa50d8c83e940f4a1ba5009c8178412720ba501d28769414e108db81578369211af072302f987cc40b4a09a504638234e168201a502c483d840c2e1fa08463c095c0d4508cb822086c0410b200590712802943d4a0c25075281a940f321aa504658231c028e0c910300822fc140201ba8463c03043a8208c700dd8131c14021c91030082f041922049100d7c17041a5201ae8467c3aa4066508cb839081ec408e202f10169804840b020cd10f8482a9438b108c7806087504118e07510461879041a221dc106c88730405de05c10694838043782060105e086a44078201ae8463c231c3b821e4104614231e1e420721058087304044a05c1069481d84038601e3015287c24394a01d102c082e0402421b2105b0832941f121db1059082fa419020ea10d6081294042108c3810087004180202ef012b8065e1b2201970748422fe028e0221064880f0411771e41030082f041a220a010de08220e0402015b025b83644032f0557053c8065a115f044103908030436020529045281e4c1ae21c4100b087444115608af042c83894014a0c250f9287d0418a2022101e08220c0b171e4105e083c940f620471016983444378201210177816041b221f0903a887162115f00c10457870940b1508b781398037a115f08b30169822ba116701210040819640b02088104c08118415421a590389422be01820883062880f140b1508ab8d8082c040e4a03010d9282c943a0203250f8083c040e021d25069281494155202430453c32141e62055f00984220e0182089307988220c039f07510451830943e82022100ad8073a114700c1043d87cc40f4603c50fa08227e1b22089b81108225e3c820d108449c11041e4207210492835640ab204f1039181f4211070f31065c8220a111f0001009282a141b41088783d1821ea000f00c101e28011c000e1f408441c3c841106088b02c08789408c208570640802040cb2088104c082a8434b208870389c1c84360204f103894221e08821b01042c83894110d088b8790804843c920c81012486b04382208570524818941102) (ReplayFast.packedGroup 6 0xa27846a83c040cf5099b82cf8266c04410a2380b08744438821b79006a81b643eaa00068021c6c0416020f5503aa809140dc21ae1057086d5416aa081501ec80d543aaa0d5505038010c0caa0155079880c8e0646080b824a871040b3e0c9501108324407820d690f2081804178204610688803a414021bc102c08760400de0e5502aa8139c1016040a8191c0c8c0d95080b86c88268c1015032380a380884192203c10f208180417820d11050086f041437021b04418161a00870f31032a8010c1caa0155050d80c8c143f1bd10365c283c1929032381918283e141e068a8191c32540646085103654286e092a055504cf4285e0e42093105d8825520087015500218284e141e02728021c125400860c9500378283e3b0205810230835a200870721002182d0405c20d6904b48138411c202170eb4824c41fa20f608021c231c00850a0786188281a1417005101b1815c400010a078390813c43caa0e550e70877c40caa095784288695412ad05b382f282954153205e884b9c0b4c05cd08ab85808225418aa02550455427be16021c55044a8315411570455045583ca213e7072104f986c0205570441079081c8410aa00550fca83e540f2a1bb105d8824c40555041b87988106a11bf07210d808012408e202d30090802040b02088100c08118415420e8100e08018412261fa084f9c27cc009202d30090802040cb2058104408260408c20aa1046f427ce13e600eb04f7825cc36020841023080b9c3f420081032c8179407ca088104c082a840b65015382408054c13dd0a0384ca86e54352a05a5022083c8436020b9501ca876541b2a059504ca806543d2a0e95034a86a54152a09bf0e4483b8407e21a4902c082e0413020121014a82d843702064901a480b4c01d60041076087e843ac21c95064087984033509ff84cc81694033109fb84d28169439c909f7864a816940929041b8d8082c0406021b25059287404112a1d250692814941e52041b05684111e0b020b6100754106e155202430642804c4083607310223427ce16c208610d2c81604110209810420812040cb202e684b9c160402421d2104b980b9e08820f21002083b041ac21d610173427be36021d8106c081604130204610f408237e11be1fa084b9c6d84130209728273c088419221e41030083184140204e681e5c03041f4203ca84f5c02541b4109e787a48030213c71f15021d83c52012f02a10d608025a13bf09d300004276e38420b110f20802843af209aa84ebc1c54049109d383d4835443f8109cf84ab833a4000207a904e7875e437c200a1030082c4435621fc103e481942139f01e10df880d6a099704cb01104068e0f520d5106c88068c3f8109cb80748318406c6009104b14271e0b020b810ec080e04050509c3870a82b040c0909bf8fe886c5213771fd10e4c426de3fa20b1484d9c7f441a8907f386e080c540b51096f8100812dc05de096f03f941d6e0e420b0100c0874540b02088105b08345401d6075a82f3c179c023109af8ee0876843c8205a104f0826ae03c21bf100f880d6a134f08a500b88145213470201005881f24080209150f0a4267e12a601e1063086f8413c21e41030081684044201850ed0801dc3981099384c98078437e201f101ad8266e3c820997868887ba4131509938ebc82784131f00a102d083ba41d62098b84a383642130f0201005881f24080201150f0a401de03ae007683b3c021c0ece028084c1c2b041c2a1bb884a9c03043a821bf100f881fac0a06028104608730415820cc105148049a01c700e30430425ae08820f210492818541ab20559050a80854382a0c15020a80c94102a00150ff283f940fca096b00f081b4412a6053b0452805641b6201a503908085c1276097f849880b9212f70cc10460414ee0e4208a50df282f9402b20da906d886f4402ca01a504d2800dc3a42009902c08138434ca1ae907b0876c40821095384a9825de1b621bd100d28269412ee00370e90816043b120589071c425de12ee0589032383d8401d6053b0d32425de0e421f610323c16240c8d095384a98056212e71b0102d38237e07ca05e502d94254e11fe095303e8423fe0e4207b10238823fa12a70ce102708392412a6090f8524873943bca08c10df8807c40fd5096b80608318437c209e1014b879040c0205a1017286fe404420e5104c8806141d621da10e60825ac13e2090f0fa0425ae0e4200c10ea083c440d221f1103b28049c03a20ed106608230439ca096b0452805641b621bd100d28269412620971049d425ae0402096b00ac83a4411be097104d2825be0e8204310458877e211bf0721049d8237c126209a505a08069212d7072106d886f44034a09a50498825c4043d00ef8728803ba12cf0ac101404258e066601e084afc75041ca204b3027483c4212b70bb106d2403ce01e6072084abc0144030600e900f886fc4085508d78f20830040001093b839086c043ae202170172824ec11ae025b8452805641b520db10de880594034a09a50dd882ec41b4a1a6504708160409c21d2105b0827940ee201e504b4803ac3dca056501d0837941dca1a8102f28246211af0721010f8056411ae091f823886ec40fa209a5021881d8c02c908df82d2817cc11be076305d88247a043f07210eb8815141b520db10de880594034a09a505d886ec41b4a1a6504708160409c20b6104f281dc403ca0969007587b940aca0061077280e821277093b010f8214404b509538368806ac129f0a49062883992035700c10ea0823ac3a521cc102e081ca41b2201ab06884096e0e420159012d86ec411af08ff04494096e134a08c704578399211ff072100248342411fd09478ea0877440e520906810fc1c84043e1ce504a38318437c209e103f9817be3c82060102d08269418021ab1075886ec41d220d9102f78194400a207c9012d417be02b208ef0628817ba128f072100f08116c128e015904498012408e208d684a3c250c128e094b8f20803ba128f020102148344401d20d91032880d8c0e5206e507e44250e1ca2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x659058d42c8e1e42012106a482c6e0fc20c808535c6c0414d60b1b02b0822d4164605810e9086a043542051f058542c8e0e421b01058080604016a0b0b0d5086a0415420881043082c7e1d421f3506f442c6e36020b13058586a8435021d2105508160411020461043082c3a14d70721040283794162e058102308246410921f610024829aa162f0f2103908048412920c810608807a21627018101c08160417020b128583c1c8437620bb105858060407020b0702c082e04100a0b1385b081924161f00eb048c42c2e088205650740879c439020f350ec08160435c90b078d80806040ee2058102708748413d205b30d4042c0e040200c10ea086b143bb20dd903f5829fc15160c610ebc823043c8200a10728826141e220d290d824298e01821d41015b87114188a03350fc282e1414c50af787ec8211415ed0aef857783f64108a02b6830bc25540c2e0d688577c030415de1b850e5c80ada15ff0393032dc196c01620d90857dc0c9408350af78ea08774404a2035b07888790435220d1103008364408570e01017140ade3a8208510145829fc04a202b7017140a2e18c209e10f208168438020eb1017181f5a15df0cb9042882bbc0516042b063040a2e3a820353053f8094435e207350788838a4352200a1030086cd40e720b350d9c800d41c8a0339030242bbe01821d41052280914388a0c45022280cd4008a1f8507c286de435f208f904b882bbc06a606d10754872140b12017101428054c190a0c51034580a2c149e0a9f077042bbe18c20aef04d14203e040200c1056f870e408721ac506ec8203a15e71e690ee082baa101f085104ed8274c101d05fb8d5883ac40bf606508407c7504101e0c610ebc879040142029901ad83c6415b50aeb87348730215b70ea907e040d5e138203568407c07841d52080e856fc750415be0adb05758214415ae01e101718094437e202b7815b8380215d700c10ea081e14370a0385057582b9e11e20ae6856dc318415b60aef8f208700405c50aeb8575839a415de02e3057342bbe38020cf90f20802841a221b110ee0873e439820353017c87744075205110e9a8368215d70555069a82b5a15bf1e69029a824d43c82060102d08700403220135017182b7a05671d4100f08094405650ae7842882b5a15c703a9016580d6a15bf0d91056f81f2405610adf810083644144600b1048a8100215b70201063086f8413c21e4103008168438021ab1075883644144600b103e481004122a02b0856bc0d8c3ba21ab106c88180403210ad381008051c04421e4106888195414460d910f1a87744158d0acf8628838d215970d450de881f1a158f0201050d82afe18c21be104f0879040c0205a10e008300404421ab1075880004028e06550511836443da20611020081b94158607a3055f872621587067b034542afe10a21e14850dc286c156600010600879041a221ee9055dc1954131509338100801440ca20915049942ade3a821c6907a880f4c086d0ab3833d81a2c04e61c99032a8118a155f0a23002880a8c03210aab87a48177a08c701f102314286e028e0221064880f043c82060105e08344414021bc1032a8286a09e70441079081c841e620a2b0e2086de401aa014101e282aa43e4a0941026a81b643eaa0147011083724192203c10f20802840c020bc102148344401d20c6106cc8280437820aa7028a813c409e601ef85a0810c40c6a0a3500a981d8c0caa021b04418364411660fd1016981f44046a1e610e408320411121f9107e4413ce0caa021b0441870d4115e0c348511c19541d210aa78de882a9c144604f30f68807ba154f0aa7022c80d8a154f0463021a80d8a09e70a2300f8813cc090a01ee8535c03cc03d10a2b85158195414d61b79006a80504078a0941036c87d5410a20aa70541c7a1415050aa78ea082a9c1a220eb10f208168413c20a9b80f0828a404650aa7874883644154e072f863081cbc15350aa780f0871a4008e0aa38600879043dd20946854dc080418c21be10f208180418021ab1054d42a7e088e1fa084c3c700418020835066282ee4135603390df0827840c0205a10d5883ac41d220d9104c3809bc008e01f10f6881844006a1fd4854dc011c152f1ed10308824cc3c290a6b81008155414d60a9387ea81f54168a1bd5044f429ae04020a6b003182a4c09970bd501ea87514028a1e1502658167a15270a7705454240e08c2096902c08138404ca0f71048142a3e151206910eea42a2e14f60a878f428171415070a7f04f0816841d6207d6853fc078437e21dd106c8810ac1a210a7b8ea0829ec1baa1bc5052dc167c14b60220853dc080414f60a738630875e437c209e10f20802840c0205a1060082fe435620eb1000083a441b2201f10539429ee040201e100f886fc400020c010f20810a41a220d91051f80ccc05be1dd9004883f2214ef020100608175413aa01d503e287b541daa0ad50720806143c82060100c886f841d220d9100f0871a43ba200028539c7b4403061e1506d881b940da90a6f849f8078214d70721006087504348a0a450e22831141a820f45042283e14170a1af900788298a14cf0de502b24298e197209a300f0807c40da20a5300258297e18020a5b8f20834443dd20a57835181ba214a70f090ee883644032206010d588061406c61e1506d886b5411f20ad502c487794149e1fa1007582d8410c205810440876240b0a0a4a8527c118412d205810270879241c920a4b81248096213470c610df0827843c82060102d08700418020bb90d5883ac41d220d9104d18012c19d21c69023c4291e1b42012503744290e0e4200f10335428fe3a82059f06488139c0c020a010d4880c6e03e21bf1018d428ae145600190d7c8780403b2010101208266a145707210515828ee05aa084507c2806e41f620a328515c19541455089f844f8167a14570a2b0e6a82b6419aa099b028a428ae0e420fb10515828de04720fd905ec828ce0cf6006e8515c018c14560c2504cd87c921457006f0515828be155204d5033d428ae1336) (ReplayFast.packedGroup 6 0xf210390832e40e0e01e10368877441d521b09033083644050a1c850188806441fa20589005081804104e063704c28061436f202d30640823043cc20c110d8281f441112084102c081e9a09570837002580ea4095606f78ee881bda0f07085105d581f4e040200010600828040fa61e41030081e0c01d205910e6c86c441c020c590ef086d041b420673046c810040cf21a790158420de18020a010f20818041c0208368353c27840d4e026b036141c9e0e4e0bb385d982e3a09570a6903df812ac39810bb38390813c40e0f07170383420de1a220591041b4137e3e6204df038482e3c0e4204f10383c1c1c1e420093801f8748415420581044082104010202d3002083b04012607de826fc137c1766071f00dc804bc18ea1c01070086de43c820601041482804000206d101d483c241d5202790142800fc02e208f9062887484356a0cb902c48160417021d89038a8292a0e3f08a5036880bbc38020e010f208180410520a01000080ea41e120ea9038f809e4050a08f902c48209c3eca1b788413c00fc18a2082685d9c69a408ea02ef0e00838043c82060106888708418421dc10500821d4398200010ee883aa41f821fc10fd481d1e00ea05108357c2e4c0d5e0c310de882d04086201b9047c824140e8e0baf8f9882294173507478393822940ec60a5f039bc3c843f2208b307e882e8e05a60c810f3081f420d5f06af00dc81b5c1746072780f88078413c2023f02d081c9c0d850ba383178229417461e410630807840e6e06f303a342e8e38020c01000082e8c0c02099100c2877843682081f0dbc81e8c0e6d081f840f808020daf1f31045280a3e172e087a826fc1f8c09bd06af85ad81aba16af020105ab80a3c3c821c01077c81aac0c021fb5043886f840aa20da100f08730406520571017c80144026a05a107da877840dae1b408355c0804356209910328801443bc21b4100fc81aaa051f00e9063080a3a0d5f08f105d58012c180207d30f20803a40b221cd90d8881e0c0ca21de106d0831640d5d0bab810082e8c174f0601070086ac413220651002886d043d6206aa85d1c21c40aa21cc101d4812ac1b410b93838482e4c10a2062e85c9c2e4c171e0b9f85cb81d4a0fa70c010f20816443bc207d30da042e6e37a20b4100dc827cc11f1073780dc81cdc172f08b3016942e4e0e2e0b8f8428806e216e707210d7c82dbc03720fb105b982e2e00de1d810240836040b02088104c08118410c21e81001b822940e250b7385b98244e0e1205a704b881c1a0b4f08df043d42dce16e601428063c2104018e1b01042086e0436c205a702c082e0413020b6101c080d8401d60e8100e08244c00c1011f82208047c3601014380a18229410f5014384528237a16e70b7302718050c170f02d305c1c020411020aa1001b4050e006e1d21055087a040b02088104c08210401020d8100a14138e12e21b7902038138c38010b7f822083c8401161c510e9082a843d0205810440826041082008106c080b4c16f70c81002083b043c42013e85b9c1c8412e200370dbc8748401320aa10f408160409c2088104c082104096a008106c080b4c16e60cb50f08814140ee6040700a1c229405ce013b039b810ae085608f883b9c11041e421c010700879040c020c610ee08280403c21cc1002586c241c121f910e42832040ee608a500a142dce16e60b77845280b9a04d70d51013542dce11f200330203822940e6e023b809d810ae37920904809dc04ec0881040782038080200671c010700879040c02082905008012c07520f0904ec8229404e20ec10150800ca16df0545042882dbc16b6080f0000828040c02042a85b7c2d6c16de080f0000830043c520a010f20802840c020d1106108770439f20e010e6081a8e0cc202f9010083644144606a30f48808ec1f810a5f852f8000216df01e10630879041802080f002542dae16c600010600828043c8206010688803a41c020b6786c8824cc14450b63855780784030609e10f68816841d620a228557c15c438d20aae85afc7b2400690b5b80f8833a40d1d0b57854281214030500f7807b80802101f1f91040742d4e11ee01c085a7c1ed407490b4b839086c04160203190090814240102065902c081384110209810dda8118435d21a850d2c803ac01c2058905da823a4089201c5075080ed43b6a0db485a3c25c413490b4384b887e52167f0c5102da42cee0e4200f100ec42cde0e4200f100cc4046e09420ca1008d42cce37e20f108597c0f9c13690acf864282b3a099f04cf058042cae36020b01037086b841ad104cf877080fc40b020b8105b08192401d600610fd080da4099d0b2782c4825520a3f1e41066242c7e036a1cc0824bc07041bca1e71024b4271e08c209c703244298e04321c8081efc75041e220e510d48879040c020c9100a3820cc07be01be8407c7504101e0c3102ec86f441b520db1053180e141e320b1e858dc266412e20198858fc08040182085104ed86fc403c2028b0e1c810e41bb209d3075481b0a14d71eb5029542bee36020eb503928095415f50a63853182c0e047202d5015b4298e1e420aef035a815541a6a0af7065c8298c1ae20b03015b80914088a0335002287e141f0a1af9001b829ac3a420099055086ad40b0204e1044082e043b1200b5055a8020410c207150640803ac04920721058180adc120a06d10ee8830441b220b1f00c8809640c021de500c28230214d70b03015b8162411f10b1f83908030416021be505f282c0c051602b700f081e1411f206d1075486c24122e1cc103b080894056a0b1e8531c08041e420721006082c041606028b015b80784048a0445019a801143f0a0f850dc286be411f209050368877441e120ea90d848298c0b120d91014283444062201910f20802840c021c010dfc83da412420b110d58806143c2a0e05008a86b5408021f05056a80a0411121de5021082c1c0df209d30112830a43f521cb50398829ac08e20f91065a86e44164605810230802d412320de902b083a8405d21a59027082604096a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249071c809ac0d8907df879081c843602082f007981f7c126207f702c0804843a420c810d408798414aa07d101578003201e707210d8080c640f6202d30090822cc0b021a650dda80034014f1fc500e242b8e10620ae282ebc1c840bae050d04188189c091e07cf00538160401e6046107c8803820baf0f21039086c0416020b4b0d92874043a4a0d2502808123c1fa2093103f381604024207cf06408338436c20c110f308138413020b17047080d840f12000d0070809c438e20f9103a08175c0b2209d10f2080944096507e7818c82104376a0461000d81f9a1697072104178123c0c4e07cf02c08118401c20f9105a541f3e08820f2103908760402420949009d8320418221e6100f481f3c04150087822083c840e421b01058082434021a1e0d070683e64032a060d050680834381a0c0d02068162412620fd1071c876241c921fb902c08138413021d8104a48748412d2080d00068295438e21a810e408201418e21ff5004342eee09820c51026a4006e1e4207d10760879840036027284c1c6c0416021d2105b086a041fea0ea08105c1fd4390105d782208760436421c8101ac83e220fef08410d3281f4437ea0f608571c2b8c014e02d3004081fdc116500a784438029c0bad082b85fa80fd41fa207d30260828d20fbf04c10e1a4175e0f4605d703ef41eae08821b010efa82a541fa206c48571c13040c6900f3879081c840c4e048f05a5811841bea05810440804840a92094905b083454190200eb0608879840742041104988112216970f210390835a401c20b4b042487d8401d60c810079821843cc2088103e881044350a0fd1022442c7e360205f50230802d401c605610402814ac10c20881055086a04007e0a5502f4414ae160200eb029583a8201c700e106b4803ac01c6003e8311c099413ea058105c08118403ea062283ddc7c241ee20581027081eea0f8704c1028a40b2e059606010f7a83bd413221b39037a832443bc21b41006083b443e821c790d5c81ae408b207c28165c21c40aa21a910e6080b2c163e1e41057142c7e01821d4102c8820cc3bc20ed1058f83c6419e21f7103d5820aa163f04370ea042a6e3ee204368571c2b8c3a810adb81008030404721c39061c820e400721fd907ec81f6415ea1bd905ec80f643bb20dd903a0816441ef209910f20802840c020e5105fc81ac41dd202990d7a821c40aa21cc1056d81b8e10a20ad8856dc1c840a8a04f1056d87d640dc60b410218834e435b2082f054d41b8e3a820a29037483c4409b20c590678803640dc50adb856d82a6e098206d8856dc2b6c16820431069c820bc35b10adb81658094415b502cb8ea0802440f5202cb0788425be040200c104b7870e418720dd5057a81d040e0f0707054d4094e0462085685dbc0484010205810440821040902027304ac425be0e42096f05db830c409e2006300278094a176f0bb7058f822940415004f8ea086f14178a09750de881c0a163f0b1f00ca8013a163f0441058f80bd4009d0b1f858f8260c0b2a004e858fc6c041eaa004f8027873d419ea0b1e8027c013c06aa0d55058f4013e009e1ea5035282c7a009f004f027a823d4163d0bb7807a87dd412d6025284c1c013c1eea0775058f4013e0416054500318013c163d008780708212403d10a9b8ea08164413221e41030086f8415350193822083c840b120fd106c4876241c920a2502c081384110201210672833840c4a02d3064083b040fa201930dba808d409c9004f8100875043d720b7501ba87c043aea1bc505e281c0c1682043106ba815d4105e014100278076e3b8205510f20818043802022100c28076c010e04008027c013c3981082f8291809cc13e6003f0e9082a840b02088104208020400ef02d3009d4148e1b02052300a94013e1fa207d300a08013c3c820e41003b8076c00fd004f810080304058a0cc505dc808840672007701028361401420bc101fc83ba43b0a06e9062c81704009d07038060818ec3622087104d0879040c0205a1011081c0c13221da1041787d0204170063058f80f7e12ea1bd1031d86c4410e21e410300870040d5502538129807843a82045b01ef8137e00e60232858fc7504163e1bd101298078408b604de858fc0304135e1cc103278318437c202530f208180408620cc505dc808841ca20991058f8082c06721f4100f88260a0c9f1d4100f0828a40665096f8f428171402ea070704b74040e3a420b61001f8040a104f0d8904138193c3b11071f867082e3e09c20e488247c1c84009202d302478038204d70c510eb2419ce10220b7902084082e040200c10630875e404161e41005080b14198a0bb901108394407f20339058f8013e3e82004f070a82b041bf20b39030242c7e01821d41038c827c4163e0f1083e9c18fc0fa5096f810b80804018209af053f8730418c21d7904f087904014205a10e0086fe4044203f9075883644144600b10027810040e320ed10f48825ba0d470221072880dca0e0f059104c8879040c020e510df0815440d4f02b30e6041e0e0c7e0fd103e9c27cc007e1d2105508160411020841004080b4c1d81078785bc81e1c0cc50b1f8ea0826bc163e07d285d5c11041e421b01042c879d41cea1f99033a869d40b120fd1053a8699411c20ba382c08138402420ce105d141f4e040200c104d786fc4398201e1034883b4418c21be10f208180437f20cc504c880ce40e82068f0d3c877e212f700c10df081804030a097a8393c0304024e1f410e60804dc044104df807780f7c00e71e410fb8801ca0d5f00c10ea086914148a0245013a87114188a1c7506a081504088a0f45019a80b54108a00450fc283e140f0a1b8505c280e1416e606af026f81c9c0e1207d3025582294175601b883e9c1f4c09571bd1025541f4e16ae08a503e9806e216af0b570255c2294037107278393812ac186207830317412ae09561bd105a0810c4037208f9048281a9c00020c010f14828043c8200a103008344418c20c210ee0873e41c021cc1038381a8c03c106a78fc881a9c0f4f) (ReplayFast.packedGroup 6 0xbd703c4879c41bca002904a681534093600d304ba877c4177e009f80c081dc407020581027082e043b021d2104708192439021a8103f4815a4013e1e410d88818ec1b620bc706ba4034e05a600d2824dc110436020b61024d8218201a700eb04528052c01a50bc78075817941232074d0d46829d217af07210d8082c040382018103b8874540702058102708220417021d8102a4825243a420b61047086d341a2a1b81032482f5c16cf0f3100aa82d9c01d60bc702b0820141d421a81007982f2a16cf0d7505b3825d4114a013a85b3c15541a6a0db1031d86c4410e209a10f20818040b421c010d5883ac416cd0bd7839083c9400920d0903d880b4c12ea015502aa834d417ae0bdb86ba811241b621e65031d83814054e087085ebc6c0416020bd700b3c2ec416260561040283a84350200f301868059c001a0b4d06f442f5e029a0bd70589c162416250bd78d8082c040ac20805075086a0401e60a6b05e9c316406990bcf8105825d43be2065505df8260e0302038102c082e0416c206490075805c402ce1fa10085823a413050bcb8f9a86a8412aa1d4d01d042f1e0e420b01058980f941d421db501d0835341b690bc380b88231a177f0e8102f5807040506094d03c4879c41bca0d7502a68036c1b62063b00a686c443c820891004f4082e05a6020a824bc11043602012100408160411020181024082a84092e0e808105c6c0404161d810240836040b02088104c08060408c208610f40807041bca1a810fe88059a013f00c10110803fc013e1f408105c7f4401a70763009d40a0e36020e8100e080a0c35420de5006942c3e16c20983058741d9e0ece0200803fc088400fe1e410ec883904050102af8390803043c221bb104a6805341a4207cf844887d02118f0523034580a0c138e01810085816040ac2080500798040a1327006304c941c0e3c9a02808027c7c6415b71d4104b781c2415b60e4d027a80dd401ea0dd50f5283dd419ea1f0101aa86f14178a004f038180b2e18620b4106ba81e0c09820140856dc2b6c00c602cb0463810c4035607ce8071c2e040e29012b809582e3203971b01018c833843702062703b1813841702080507248193403960c4d00e24048e024605b283e7c085c0f9e00010600878a414021c910f20802840c020bc10214834440b221dc10d268324409221cc101b98038a05ff00c1017f8750201c702010511836441f920df90fa28775415f20740858bc7ee41302080c8483c130409a907cf8ea081f3c062200a107748241a0f9f0a2306c8818440ba202010ea08251c14521ee902858790439821c0103e787d1408010ae383c182b8c07e907cf8ea0828a40dd2050f07748790401421bf9072880c441ef20f11051181d043e2206110efc40e4e1ce20a230688802ec072508c7812b8231a0f871f110e60416ce000a03e68053c2a24398104cf826782b3a0fef0a4d028dc39c41445078f812683d82003f0441000f83c821067085100ac4084e10a2078c85d1c7504174602130ef08790402a21dc104198730418b2009103c74231e118e1d4105d18084c3bc21e4100a88770410661cc1062c8116c0f1f01bf067881e3a119708af04654206e0d0a0ba30ef04231e107608c7040d83642176f08510ec6424be0e4207b1016983694125e01208165c7a143f2202cb06188176437a20b41021882eda12770721068481ec41246093a8079c6c0416021d2105b086a04389a0ea085dbc085c176d0b4b839086c0406320b4b07e881f4c1022080500798146c0b0208410d3286ed408c207f703e887d8437ea1fa10053829d20a370f210d80804843a420c810d40879840fa20ce103b181384189a0e4900e542e8e0b2209910f208180404420e5102a8806ca176f008705dd82eac176e082b82268796439c200310426820aa17770441079081c84124a061506ac82854182a0325040a800543fca01a50172824c40b120f610d32823840b0204e106728338412d205f3008181392176f0f210580875c417560bb70339c7a641d32004d02ca87e341f1a078d0dc683f440b120f610d3282e34101a058104408260412921e4901c687ee40ce602490362838e417761d6485dbc11041e421b0105db81eae172a1d95054a86c540b120fd103d58762417460e4885d5c2eac3b190bb7839082edc0c470e550718836340b1a098d02c4824c40c46081102b08201409820515028d816043b120b6502fa802d40b660881043081f0a0b671b010580875c40b0a0aa1012486a04007e0a55052c811ec0b6605e900c6875920f870b01075081eec1d520a8c83ddc7a340a550623822083c840e421b01031181eec0f86004902388038408c2096902c0813843b0201210e908238419020e8d03e782c5c001a1a8d075487204151a03590ffa81e9435020a99068041f0e0f860441079081c840a4600e30230825a41bea064902c08138411020b8100908748416c208e1068a80fc41902003f007583044074201d1060c8135c0d1a07cf000686a341d521c81054686944159d07cf822086c0414aa1c710d4087204051a1ff5058b42ede0e421b01058082edc0fcf06e10d7082b84391a0c8d024680b843ad2048f049883f441ec207e704708160409c20ce103e742ede176e026b80b18162415c5016382c483e52176f0441079081c84360205d7042a8015404aa0f9503ca83f44126209d7031381eec0036046104b48160409c21e490e908223411c20e49000683d8414aa1a8103ef82904176e0663076081f440492008d0362831443e1a0f0d0386823ac02c50bb78390811c4044a05e0800dc038c0fbf04c10d864275e0e421b01040881584100a04c10d868146c0b0208410d328762408c207f7000683d8400920a550dfa87e84350209590d5a82c34170209d703624146e36020b010e9082d8402061a81001f83a8412d20a550186829640a3505d782eb81c8416020811040282b8c1fa207df0e8681404126204c105548006c05a6012105db8160437ea1a6507b04006e3ae2001b03fb833840b0204e10f24839241a1a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d03728364205ff00c10e6080dcc05fe09c3017c406be018201af0ea04031e10820bff00634152e3c62054a864bc03043a820c6104f0879040b420221072887684035e1cc0804bc0bfc3981031381f880c4c012d0c938630827843c8205a10110839443b4203728647c1304133d04f386b8813ca012f0097076041f2e0f960146863dc380419220c7a8645c10640b6d0c87822086c043dc2013907dc82964004a1a51006b4061e3b4201870293404fe08820ee101f88160417021d810dc0801041d820781009f4320e38020221063dc051c18f50c7f8060831843c82022104af81e8406f504eb83848264a06af1d4102878142c3c82035702754256e1e420b010f4c80134085a095b0dc6431ee025e0ada8637c750438020e010f20818043b821a910637431de164606e900f083ba401421d788591c1fec04650abb87fc813a405be07fb01ad4297e0e8e082d0fc28786408b60bc385e18750414021c91030082f041c020491017183c440d2205fa83a3c03043a820c6b0d2281e14370a0b85035781d1c18020a010f20818041a220e01017181f5c14de0a5e83a3c318c0e8e1e410f34839a41a6a0aae83a3c700405c60aaf82318203c14bd0c6b863582aba18a709af00e942abe155e048700168116c17860c530ea042abe155e01b7004882f0a155f02010060875043daa00cd0fa687f34189606b5004882abc18a70c010e488790417821dc10248831ba155f0c7300f081b4436120aaf06d88314c1a2200f90e1087ba415e609cd062c81ba43ba2074704e942abe18860aaf0f2087cc41a220abb0591431ce3a820c6104f0879040b420e510ed0831be06ae0f108625c0f141a6a0c4a8635c030418b60c67806687d3401c60d35053b4038e01c61be10300814d41cd10abb87e681ea40a2205d100004038e1cd20c530f3442abe15ae0aaf000042c8e08821b010ea08344401d200f90e10820a436220da1054280d140f9a0001016f83c44379a1f91078487744179a1a9101e6814440c020e050398877343c620c5106e682c8c13a605cd065881604044a027104e6832e4190a0cd100c0813443b1205f5013c80444039a1ecd06f2823440bd21ff10d4083b34356a00e301244316e18b60c010500879040c020d110f748380405c60aba862dc311c17871d4106318078437e20f1101e9871a418bd0c4786238318e18c21be104f0879040c0205a10e0086ac41d620a97817182a5a188f0251060b429ee3a820c2b0171870041c021e41030086c4418c20a010d4880784111e0f1107a88317e101e00008447c750404a2088e8409c0804018206cd0e1c810e41072003901ec8776405720dd90e5c8204c18be015507348308c1a6a1e85053d4273e09d20520862fc317c139e0c470631823341a6a0d9105e18230409721b0485e1c05541a6a0d91036186b341181035782a681a4439810c478694834d4360a08c084e7c75040db209cf03b08311c1e220fe90048822e41676035706d8836a41a720bc30d6c40d5e06ae0d2904da40d5e088207210ea08272c02aa1f31011282b340c8a09f9069c824c417620e8100c081dc40b0204e10ec0809941ee20825068081d443a1207a50288872040e6203568623c7504036a0a89001a8311c184508138ea0835c418be081307888316c023e06b50633834d40bf50c67822081c840ec20691076c82cec006e1d21004c8160409c21ae500c087c2412120c6306d8836a418b20d390d6c808941172093105d887aa4005208250fc086fa436ea02cd079a4204e3a820f190048822e41a5209cf008f81c84102602250631836c41a720037049882ec43a4205810f84820940ea20d3506c84318e1a6a09ca8409c153405f207b904094273e02aa1cc0862dc75041e220c5b008f800dc01320aa10270822041212097904e787304399a1c2884e7c1c840ec20691076c805541a6a06c304e78288c35a20da90398805e435b21ea904d84317e0e421d4106668784437621cc1076c822e4012204ae862dc75041e3201b50e60813341f810b338ea0870041c021e41030083184352201e1051482cca18af08cf00f042a2e040200c102ea827541cf10c43822d803ba0bf705fb046686f4418860a8b00f04047e12e206d8830bc185c1ad2046102c08760412921d21008f836d2151700c1054581ad4189e00cd0fa682bcc18a71e4104d54313e08c6080f032742a2e18960a8b036c8118c37e202b7032742a2e151609af0e604312e14ee03c48621c030418c21be104f0879040c0205a1060082ee404420185029a83ac43b421cc107a48310c3e9a0c1f07344310e01820c430e5c82a2c1cd10c43806087d0412521f4906214311e19d201f107a642a5e040207d7051183644152e00008621c1f5c144600010f68871a41e990c3f8df880f2a0bf70c3b06158272e04021dd900aa82d8c101e0001060082f9c3c8209ca861dc0804018201d50f6a83b5402aa0b63061d8318437c209e10f20818040b4205fb0001430ee1356064f0f20803a406c50c3781008030438720c3900ec80b0409610c3386138139c184e0c2f8110832443c82060100748280414150c2b80aa82f7a184f1f1901608051c15b50c0781608301a1847000100aa8203a183f020100608175413aa0ad4860dc7aa4074101df80408077c11020aa100454305e08c600008609c173c181507db825b80bbc38d207da8607c05c40cf50c0b81208301e3882004e8601c0704023e0e8085ffc16043a42003685fdc101c0fad0bf7807b80d8a17e701c907e44226e040200c103ea82d143c6a1f41044d8144217df1d35055c42fae3c8206010df0826aa14df0d110630829ba17cf0c010f20810a41a220c6106c8807841f921d29019942f8e04420c910f20818041a221b1105008288c1b420f59000042f7e15ae0b6a85e5c1554147d0bc78e9483aa4037e0f51000042efe0caa0bbe8355c04bc0d5507678f20818043802022100c281d9a177f0f31031d82b6c0fc707e30d884033e011600cf034542f5e080e076685e7c11043602049705e7805040482) (ReplayFast.packedGroup 6 0x9010d7c807643c02001901208340c019504d382318134a00d708a90054874a4037e006b059f4340e04821c41048086be403b21e0105e5433fe04820c750603433ee0e421ea102b08018219ef0d65023d433ce192e08fb0677c07843b821bf101fb4322e19161fa08675c0804018209d50256821440caa015e8673c129c3a810cdf8147815143be20cde8671c6ec43c220c6a866fc038c11e20c2902fd4312e02060c8b84748322a183f08f105b14057e08c6015f00f88336a051f0cd50fe880a3a17d70721035a87104020200f1079882fac183e0155062542fae0e120555066a8050c1486006e860fc7cc4183e0e4105f58061218970c4b00a18335219b70ce90fea4335e362205790f2082f041af209aa8635c1c8408e20cb506354334e0d0a0ab08667c1f340cdd0ccb8260826bc11f50cc784488730401220a8906e0806fa19871e610f32432fe168204310043432ee088200410167873c414120b7f8008813840411064780578730218df02490362432ce1e2a01230f8a401ce01821d410fa0806fc00e60220846dc1c8405920a11046d83b020197085101df4048e0a5201228267c69c4099d0caf8e008380437821e41030082f04195d05538e9080d24023704410d808070402360e808267c1c84099e0acf04568322409120ee101b880fc40b0204e105c08748416c200ad0da6819240f761f2d02a941eee0f760b008303c10a41a220bf2846bc0e4c11ae099683ddc3a8411d207ba82a9c6c0406d202b5079681cb40aa505838e008380437821e41030082f043b821a9101e08324e035e1cc081dfc0efc192e0d29062b4264e16861b0c807bc25ac0b19052b849f800e4077e096b06c642fbe195603bf82a280efa1957096b0655424fe1096093f05f781fa4077e052a8599c267c166600f68151c0a8c0aa1069f863081a7c18c5052b83c6808341caa0e310546832ac0a561f3104c9414ae0e4200f102958324c030e01e10e608160c135209f10f208181c1a2200ca8295c1a340a560cb30f428328c0d4e02510ee88327c1b220c6f0203414ae0e420b01028a825c4190a09a7064383b8406e205b702c0813843b4a1e8d064c823a416c21b4d0295432ae19561c988653c77040d8706c30ea0424fe077e0ad88611c31843af21be104f0879040142060102d083004106a0bb9077c8394436b206b104c280a64030a05350758876841846093f040940efe196609eb8f428203a109700c102a2825ac1bb20bee8361c73040d860a29042d41b0e3a820f190fb881b0c03c108f380008174417e50bef822d81b0c10b60b3f8df880782162f1fd10417425ae12d60b1704c94256e08821d810d908720413821be8858bc2c5c134d096b84b58256c06960b3f05f7832ac3f290bef810087c6419661e8507848774404a203a9065181a9c0a220d9103f882c5c361a097105f780aaa12d70441079081c84124a061506ac81564182a041501928205405ca04f104b582564108205810e90823cc134a0c1304258739211e707210dd88031a12d71f310027825ac11e609fa84adc3c841602095b04f582434021a1b2d01a582cfc04020cb30f4283c243ba2025101d48328c0d4e051106c880efc0fe20b1704cc831440e420b1b06538012417de1c0d07e88191a194f071f07e882fbc3819095b839087e640b2a0b2d0fc6810b4167e04f104ad832ac35310783865987a143ba20251065181a9c077e051084adc1c8437620201065987a141e121dd1012880ea4194606a70288836440fe20b17026a82fbc371a0fd105d88256c34ca08e102c0813843a420771004583a02162f0b330203427ae08821b0104f582e543bea034b059f808040da20cb30f4283c243ba2025101d48328c0d4e051106c881fc417de0a9507e8829240e3e009b0ec442fbe135e0bee838fc3b040e3e0a4884f5c11040e421b0104f58216400b20ea5019682cfc09e20b170e96832ae12de02ef0e00838043c82060106308770435221cc10159832ca162f07210dd887e040302077101c08160409c20b810090873a4370202d3076087fe404020f21012983f4419021a750659837443ba2025101d48328c0d4e051106c8826bc0fe20bee859fc7cc419661dd10353836420c570a2903034304e16660c1284f5c0804018206d1065987a143f220f090ee88094407520ca30353836440a221f3103f881cc4077e034b04f582fbc3b821f210ed08061c0a061e41005081684193e1c010dfc806c412be06b10d7a8268409d2040106d083ea437921f05065881c640c550bef80608750439820a8f01ad83c4410b61e410d4883b443f92082905fdc180413b20bc906e680cda13d709eb04d782fea0caf1b01058086c94164a1d0106928195a17f702010d808750416021cc1011281d84151e035b07888216c3c820e290d4881fa418c200a10300807841a5a0e0106e6826a417f6040102968327c11121d35057c82fbc167e0b17065581e0c12590cab865583814025a1ed90653816041dc207830516808b416fe043a8655c32dc0b0208410770832ac12b10cb7822086c043b021e2d0e908329c39021a81072c8226411410bef839082aa4386a0495000c818d4376206ef016981b6a077f02ef0de0831bc17820c9f01e080efa13d71d4104f587304151e035b0788879041c520e2d0d8880284012a0ac505f78368213d705510ed08061c0a06060102d08327c0c5a09a10274827aa19671d410514831da195f1dc10d4880f0406e506a7868883ac416a21e4102d082f041ca209e10da881a9a00ef018101c08160417021d81009086e0400ed0b178592874041a4a0525032bc3ca40cae0130859fc6c04160206e104e282b84192a1d69059f80b8404b20b17050b432ae16fe0fd10516810ec04590ca7822086c043b021d210446872043502008b024c838840e190ca38e16869343c8200a10630877041c5206a6864fc08040a220d9103f88775217e70bf3010040cde37920cb0864dc0804193604010fac81f24066d0c9b8100837e419350bf3828882fcc1d210c9b8100810041387)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x971015782f3e10a2014304ba40abe0286017104ba80abc179e0bd382ba836a434aa0da10d88821c43c8206010e0086ac405c600508157c1c841f221e110dd882534029a02af0368836841b620d7502c487e84149e0c5105e940abe362209a10f208168404421da101578279c01fd0a57835a813041ab6059f011080f043c820bc1068887ba437820407052b401ae1e62006b044d833cc0a0f1b45018d433ce040207210ea081ba41e32031b05d687514028a1e450ed6832b41b5a05ad04d68115416aa1ead007881fec028608a50f98828aa0ff70d4506a3836a43c2a0e450e36818121ab7020106ad830c4119a0c6d0d3481fec08da086d0dd683ab419e506e78ea081ba41e2206e70f74433ce19e600c102838074c3b821f2102a88790401420601011082614030a0d6280e9c73043a820a2900e94141e13e20d23028380c420ff7020103fd82eb43a8a01450f22801b43f5a1dad0656836b40b5a09ad022a82d540e060d45069a81c9c054702a30f0a41c0e0e061f19021882d041f5a02ad065c8072c3eca072680e5c15440c0201850368822940b120fd100e5818dc05a6078703e887cc43cc208c10ef28064a0e0700c10f56825ec3e62072702a881804030a08c1066081c0a03a701d30367425ee028608a5001b819ac3a420aa102c08220410820081016981b6c027602ad0de483eb20e07002303938020e03c21dc102a8879040c02008300c281c0a0e4f00c10ea08730408b60727038c825ec09b606268393c03040e4e07c304b341fee0ff6006304cf80304080e1c010de087904178203c10fa082a040d66040702348700437821e4105e081c141c821dc101e08353a133f099f017d803dc192e095300f040bee3a820b7502e286f140ece1cc1017d81ebc3c820e41038541ebe018202210fa082b04050207af00c24267e3a82099f05ba81714378a07670e608316405f700c1017d879041c8202810560801fc3e8102fb8060808843e820ac1017d80a020ff707fb04bd8018c03c200c10ea08254c0b8a1bc502e083304118202fb8283808120ecf1dc103b3815420ff7089103fd4332e199600f683fdc170413e20063007b81714080e07fb0e004356e3a821ec10ea08356c17af1eb9075c81eb4395a0f3100aa83684362208710f20818043802022100c282f5a1ab7015506ad4008e01820c610df0879040c02022100c28008c3e81046f8237873221ab702010060875041ab61ed9017d86eb41d5a08fb05fb803043a520d3b0e60802441c2a1f410110879041e620ca6869dc03043b821f2102a88790401420601011082614030a0d3a847dc170408b600c10ea08142c39820cc100da83c441ca21e410720831841cf21e4d07988078205f70201017d82eb43a8a03ad0ed6832b41b5a05ad04d68115416aa0f31047d42fde1aa60bf70e604354e01820d530ea042fde3b821e410110839443e8201ad0788423ee01821d4106a58730411f601b5070a82fdc13e200910fa0802ec194d0bf78ea083c4435220601064882fda0c4f00c10ea08116c1e2201bf0728833043c820e4104604352e0e421d410ee087c840aa21da10f20802840c0205a1072881ac4356209a104f08352c1a8e01e1027886ab41e220d6b06d0809e4114a02ad07e8816240c4e048f076081b6c3e6207bf0f5640bee05f602970ee0876843c8205a1022d803bc02e5029780608730411f60e15007b80a5c1122009100398078205f700c10ea0806ec098e0a010e48806d41c2a060105e083244092202fa807bc032c01ed0083806082ee404420083030241f0e01821d410720806143c8206010110839440aa21f4103e183c421ab7045b06ad435ae024a1d4086a7c353c39810d638fa0803040e321b050540839e21ab71d4106ad877043e421da10f20802840b420221072886d641dd209e107888358c1acf0d6706b5807840dd20ead0077435ae052206e886b3c6d140dd10d6380d7833cc1abf06190599c6fc438510d5b8e608356c1e620b328367c1b3c03660e510f2081c141c820d4e80e9c1fec04410b33847d82ccc04420c910f208180436221a91042342cce04021d4105fb83c4403660cf10fb881ecc0c0206f50599805143c8a04788599c2ccc01ed0bf7872886a4410d21e4103008168401d21c210382839043dd20e01003481ba4368a03a905fb803dc112201d306a787ea41a86099e807bc25ac01ee1b150ec6805640a550d5b8ea083ab41ab60f110728879043dd20f31047d81ba21ab71d410fb883cc403c20d5784f0816841d620d2283ddc3a84193207ba869dc7d04360a0d3a86a9c06d41c2a01be86a7c03043e821b050560839e21a971d4100f081ab4355a0f108325c019c0c961c8886a3c08043a8a014501e68351200ef007702f54350e04020fa900e487f021a7f1b010580874940a4a0656869dc2ab41cf10d3783ac86aa406b50d3387f483a821a5f1ac10e0881c7a1a5709710e444349e352a0647817782b6a00bf005f07904334e055a1db906694216e01d21ab10f208180404420e5102a88324a0d9f0fc103678216c05321f11032342d7e16be02008157c0abc39810d23810082d143c6a051085e7c750416ea1cad05e740c9e08820ec10193821043702000902c082e041a3f1d8101f88720434a2013885e7c2f3c12010bc785e3807821a2f00a102cc4039e088200e70d8041e1e114a058903c38345a1a3702ef00274345e03960ec0846dc75040cde1da90497c02441e210c13812081304182508cb822086c0405ea08590f3a832b43d4a0c25035280b54373208cb0452876343be20cff00b887c9210c70f21039082c0402420b6104318320219870f2100908252419860c808465c1c841e620655056d8032c3e6202ef0ec680cec09e2032d046582d0408621a7505d583f44125e08da8525c6994101a058104c0879243f720a4a8689c214418650d0f86488180414021a91018d433ce19e61d408685c6fc407e50c3380a386f441866015781e08055c025d031b8ea080c6c09cd02ff80f086fc405fd0d07846686f440202) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8df80c380d4c18c21d790df0827843c8200a10300816841802083505dc83be41ca21b5903588261405320185029a83ac40cc208128671c6ec40aa50d8382a980db4004a1a51006d802cc1d020a9903b88360c09c21d09073686dc4039a0b4d0e504366e08360d76866fc35c419bd0a2b832a829ea0d9f1d4106008394436b20233000081b3c1e21052b8694802440a550da387ba8295a1b0f01e107548361a0a57052b045c4367e1b3e1f3106d1828aa0f77072103dd82c0214571f550798819541456054500378366c0cd50a2b80608145401960d71051581c2419c605fb07d08177c0fd208de84abc36a412ad08df810081c8413d60a7b034f8261c1b620da9023180d4c09a601e10f20818d4146a0c77000086fc41a22058907f4878a414020d910511802840c0207510e7c8380405f20f6d0f4880244161704010e1a822241762093105858240c161e018086cfc3cc40caa0d9f0faa8237c1ae20143062d81452161f058105874237e01960493824981452170702d305c18237a0927044107908269c0cd60143001b8748415420581044082104010202d3024982dea1b5f076d04cd436ae0b06040700d54369e0aaa006a86d1c09041b3f04c100354366e0e1209a70035c356c1ae208a900548167c04420dc906488790401420601007487ba40e720b35050086a4400d50d97835a819541aed075b80d480002029f0441039086c0435020e5900e08044437621b6d04c44035e360200250d2886a0401ae014f0e904035e08821b01000482db401ad0a678d8086a0413120a668601c3b843492058104c0876043a42034906014360e0882018101a48160413021d810d248720434a2036c86bbc25c41e620d7706c181c2412a60ac303ad4363e0a3203a482a7c79c41bca00b283adc31640b820d2903ad4040e3602018101c08160417021d21032486a040832010283adc1c841602085106a28163419e61bb103ad82ccc1832006700c080e040216058105c082d840c9200eb00818153c0905075b8390803040bbe07a1050c83aa408b20729068b8306400ce04830424801243d42075a868bc257c15761e410688814440ba202df000080f2c1a2e1e288241c02dc00ce0a5906b740f9e000a03e70091830a40905010782118120a1aff04410d80835fc1d0201c102508041c01b50d7f80c080c0c0b02002e8599c03043a8205c106948070c39821dc10f20808841ca21b5904af87d041e221c79027482cca1b070d8306bf835ec3a520201022081c843a820b01062b831843c821c01066282ee41ca2033907888269c017208cf06c78187e12a60c190607833cc3c22068b030f8100411121c8104e0807040302038102c082e041b270b61032483a8411d20102830fc11040b621c8107dc834ac02121fd50ddc875b43db2061f02264363e18b20c7e86bdc1a7c09a50d7f810087514028a007f00b8835fc03c21d2906bd8362e3a821bf10788839443c8200e901e6836a41b620fad046380ab21af70d7b0390435fe0e421be1030086ac4079a0da906d8835fa1b07085b064b8296c03c20ea90e948360c00fe0d878000808cc38d21e4101c3c1ca4070d007f8157801fa1b07072102a280efc1a8e0db106d4805c41aff02ad07d68231c1af71bb1062c835b21aef020103818171e028a1e4502b680abc02e205c70428801fe02860d4482e3c050c1a8a0c510679872240876010904b680d4c0cc20c6102e387f520e0707030065801fc195e0ca70384835dc3e6208d686bbc0cac088f029700a182a340b1a05530628872241ae601810223835ba1ae71b0107408070409421fa502c9435be0302038102c082e043a4206490435401ce0882016d0f368036c01660e81054c806040ee2058102708760438ca0e6d0db8827a43902066d02f4874243b921a6d0e50405ce08821b010e788226400210cbb8d80800bc0b02084100c0832ec3f4a01c08017c76043a42011b001780b3a052f054b024340cae040201b706638085c3b821f210da88790401420bc107b48088416220b5101958277e3aa20fa90288878c41ce21fa904ef40cae065603b7813780eda194f00f700c38331a00ff007f007b823ee0e120953039081634376202af02a981c9a00ff021703d7c7cc40f5d070b8770869240b0209810ec087484069204c283d7c269c02860cf3039341c0e0e06095382d28050a085f05d1021740c4e0876009b87708026c062502fb8f1881acc1a9f0091022941ace1aa2025102888225c0a25099f87ac836821387020104e187d6212cf058703e1c79040d4506278060831843c820c2907a48136e3d120e89023b40cde13b2033705e441b3e045203ca8671c338c0e4107038157805c40e0501938428826ba0e4f0a8d021d81a3214bf09eb028dc0b8c0a36000082a9c3b843492058104c0876040aa501338428829ea0e0707210381811c41f220cb50f0886ec402660851052f4114e0a1e06e70f2082a2418020453020f404ce01820a8d060c831441916043b069581a3402120e090f188107c1e921e4102ef834441252013302884322e07e20b8103248322a0e070c5b05468303c18a207030625c312c0d190703822086c04160203190002819840e0606a300e9c790436920d110ee8836440a2207310f188244418320b49044487204138201c102518060402160581028c829b43a320d188351c03043d120609074481fcc155507038381800041ce206a300e9875020e071d4106008790403a70a290287433ce1dc203f102c082e0416c2064900758322a0d471e410f4481824083e0aff828983a241b820fe903448177c021207e902db834aa18b70851062d4312e08760ee101f88160417020649062541d1e10a20746846bc235c132e1e41011082bfc0d450a5b86008280439221e41030082f043b820c9102488324a14af1d41027a87ae41d720b7501ba872b41baa1ea503e287c0404da035502e286f1419720f31032a8279c14ae1f31052d8033e019e02af860781a2a14b7014102608296c1ab50a57852b80abc028109e7807881c82055f) (ReplayFast.packedGroup 6 0xd130065430ee10a208f1061d4048e024601b706ddc33543fa2070f87908024e01260b9e80dbc06dc0e1e0dbb040d826ce1a8a09b302918334a1037081b04d382dbc1bdf0b1502918047216df01bb03e182e8e067602ef05d14206e3b72068504b9806ec103607c380a380f0417821bc101778086a12e7020105a2838743f810dbb8e10836ec1621081b819d80bbc10350cd3810087514075a0cd28291c27cc0a46003f0e9082a840b02088104208020412e5070f841481ac41b771e410050808841ca21f210103406de140207cb00db4048e0f5a1cad03e283cc4177f063b0d88879040442014705df41a4e18da1bd1021882d040e8e0c6b04db81a4c14bf057504ba82c5c1ae909b784db82c54123a082f008e431ae1a8a02ad07d6826cc105d069384978350e028e1e39010d424be06760d1a83a3c33543c3a0b170de641aae362208710f20818040442014703554035e3dc2013905b68035a040707c901014237e017601468143c05c419e6028685b9c1c843e3200f104b88379c16e605290031808040e421d41032a8237c199a0471065a86ec43c2207470f1a8387408da1bd501f6818741e620d2306888790412420e510277824ba0e8f0a570798805c410f6074706a18080419e60c51021d872240d26010901a98214418c20c6b0f2081b3437da09eb043941d1e01820a4507a281d1c037108df81008237c1faa046d0dea83cc402aa0d2307588168413c2017102d382c5419e6043b01a98297a11bf00c100aa8295c1e6208df0d22829141e8a07850dc281abc1ae70e690f34814d4126a1e4103008168438020c0100c8804d4028601b9042882a5a11bf02010060805c411be0d7704ea8307402860cf306c9831441a86043b0e44817341ae6035300918318401221e4106dd4237e37da014306798350c08760851046f820720d27081d02e68365a16e7072105b98333408e21bb1003183cc40d260a5703878048c0f860b6f0fe8837bc165d07c38384821440f850693800e8316407d90b6f852b82dbc0e1f070f014242dbe16de01228635c35dc043a0c6a85b7c37bc0f8708870597437be0a8a0def03e142dce16e60a1d00aa805c416de069302a2877c400c60cdf06abc11b4003a08510ea0874a41aae01e10df883c441ca21e4106888348a19bf00c1052b821441bde0d9306bb80874019a1f4d05e68337c0f8604d306948048c014f0c73003387f320d270dfb059742dbe01821d410d2282914388a0c4506a08150437aa0f4503c286e14170a0385014282dbc1bef0df700dc42dbe3be20b6f0381c39a43cd21e4106008214416b606868597c2c5439aa097506a14364e1602018101c08042c0206058105c0820641b250b7385b9839340f5a015506d142dce1be60063079882dcc15e6015505978297c0e060d290349835dc014e0dfb066a41a4e04021e350e0e8348c112e06928053c080401820d7704ea830740d2e0dba8597c080401821d4103668107437da0dd90e5c82074136a0b2f063086f8413c20d290f20818040b420e51029a876841e220e69005341c0e179a001d02b681c0a14bf05cd0ff6835da15e707ed05f683fb216e700c10ea086914148a02750e228311438ea1bd507a281e14370a0b8501c2872140fda0dfb00dc8055416e60c29073482bcc0a6a1e4103008700418020191052f437ce02e20df286fdc7f441bef0b830443437ce19e60c8686f7c6fb4136a0bed02698064c18c21d790df0827843c8200a10300816841802083505dc83be41ca21b5903588261405320185029a83ac410260d2904674350e19aa0ad906cb41f0e1b2e0c5905e64048e005a03ed045c8365a1bcf0f210580873d4121a1ded0086837b40bda09ad0dec833d4105a1f8504f6807b43dda017106f341fbe0fde1a8086f3c379c041a1df1032a8048c0b2f1ced02cb811ec3659059780aa821441af5012380028048c0b2e059b80aa8166a0b2f1b2d00aa827ac18a20d4f02cb421ce18021e890304800041d1208728091c055401950de782a283cc402aa065506f38048a0b37010702cd4379e3a820de70002819841bd61b2d06288165c05f61e1903858722402120a290229c030408a607a906a881acc122207c306738790436920d1106c882d241a861fa907a483bb40dda05df005082f040b921aed074481fca19cf1e8907448339a0f8707c30e104165e08820721020686ec403be0553025d872243c12053302cb437ae0a5203e686f3c1c8439da047b0d9683164081a1bb102068154c190e042f0676829641f72002f05a78378e143205c102ef42d3e08821b01018c80c0c01661a8100e08026415da04e10e0480bb4169d042f839087224004a1a5106bf8036c00920d6f0740412ce0eb21bf90367812cc085e1aa9074287c12005f04410033802dc030204ed02c0876041662002f0e404048e08820721065c8048c39da047b0d9683164081a0b330435c6ec43c32055300338321c0302038102c082e043b020b310e908192410d60ced07dc80c0c390204ed0017c23b40749086b83908192c10d600490017411ee0e4203190628810ec190a0371027086dc41c9204650fa8811ec01da1bb106c14048e000a0123033086cb418a207cf06efc0a5c1bbd07cf80608331c3b821e410f448182404420e8903f981f3a1bbf072102068152c0aa61e190e448019c1bb70cbb0024835ba0b2f1e1907048165a1baf1e41060081a1a1ba71e8506e7c29e4193d0dcb8f2082f8c3dd2012503cd4371e05de1c010700879040c021dc10d488730414520db283edc79040c020bc1068882804378207da8323c160c0c8d0dc3856d80bbc3802033b0f208181a18670c3301df436fe0ba204ee86ddc75041ca204f70673436ce3a820f11067881eca19270d1105a88790417820221072886d4419250db786db8324c1ca20db30714436de04420dc906d9c790401420d110d268327a0d570e01035542dee0b021e248515c055414550603839082ec412620da5030183a021b070d8302a9810ea18b71f6d0642816d21a7f1b01058080c041a7d)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f02fd835c418620db100f087dc434ea0ab700bbc1b4405be017102c483a9418a20cb905258293c02ee0b2684e9c739413a50b8385e58356a13a70aa9024a8274a1ab706b506ad436fe1caa0159071880834102504eb864a82b44134a019902754274e133208da86f3c183416360de700cc4310e0e4204f106218301c192a064f0295c12543fa2097106b48123c0ef7046101b08160413021d81009086d841d820041022081dec1e410c078f8c8161e0b0e0c068611c1ad438820d5a82c3c056c0f050c0786878309a18871f31062187c64180e0adb024a835c43fa203228621c193c13ed08db8409813ac020202c1054d80f143a8201830f9882b4c19aa05fb0de8830a411b601e10fb88116c18860f110f208124401d20bc10e488282a11b70c610df0827843c82060102d08300435620eb103288307c1b2207c9000042b4e0e4204f10fe8818fa15370a9b0ea0413ae09d606b5051f8356a09d7015505e3c1c84178e0183000c830cc0a2a04f103c18286e1ae209a705cf41e0e12de07bb03c14060e0e420bef061880c2409e21e5500c142f1e0e421f3105e380064143600cb0275821de10ee1c98850dc35c41376054504f581a7c18560c3100b88286a137707210e4c826ec10ed0bc7839082b6c028e0c330e88805841ae202210648879040c021b11063082804352209a705e3813cc15a60309027887954131a044d046d8161a0fb70147011083244078207db02734204e3e32015504094193e0d6a006a8409c1c8401e2081304b880abc034508138ea08367c078a0a9b85f582a2c1c8201850f20818041ca21be102a88078415361cc085f5c35c417d501a3835a82dca023f0201006081b3404721c39061c810e4107200390df687f641fb207d90dec82f6407b202b906ec872e402aa09cb84e581c24167601d9008f87cc415b604f30383c1e8c0dc5011f837181c8409e204c1034981b6216771f190260821440db20ad9059d8047c12a509cb84e5807640e0e1f310390803c402aa09af00d1824fc15b208130327424fe00de08a503354068e3d0a01a3053f822e437c209e10300816840a6a0eb106c8829e4127e0e69035a813cc114a080f056c41c1e0e421d41007881c1c02aa0c23056c814ac37621e11045c83b6413b609d300488193c18c21e410600824841ca2000106df83c420a5709db04d7814ac114a0b828295c3c840e421d4105808050c1ae200370e60814ac3a420aa102c08220415d200810430803ac0d4e064f0630831cc3c820ed9060080c141ca20001078883744045200b90640832ac1d421ad9078e8306a0d4f1e8504e981a9c1946084b053c80b7c151e05108655c19a40352012c858fc35c402850c2382a28308a10270c610ebc86f8413c21e410050818040b420c01041a82ee41df20e510dac81ac4130a029900c2814d41d62000100f88204a184709eb069a8308c0c9d070785b981b6213971f1901608195413960ad90383830c408620b410d6c834e4162e06d90fb28302a0e0f070701a5871040db21fd105d1c1e8c17dd09cb82a286f441395018380c1873543932098d03178113412ea0d45066a82c540582065503dd82e8c028e0221058f8200a17470ba306554060e3a8206ab0f608060a0d5707ad0e5681f1404da0901016081aac0c750207810381e5c01d208df042d42c7e04420c910f208180436221a91046d4060e03060ae3838e80874363a01010de68195411e2095680c1c05540caa02a700c18342e1e8a1af90478830aa030702010ea0829ec028a07450da287ab41a8e08f100748081c03061e41068581e5a054f0b1d06918247411e201910d2a80a9a17df006305df8040403b20b1d0f568240435f2017101df804ce3be206c281dfc1954077e0155009981b0e0e1e1c988099c1514026503bf846681c3c3932085101df8005e1ae20cf3000b835ec06390017821d8747406d7069f01a942efe01821d41016081a4c348a0a4502a086f541e8a065500dbc05c40f1606af05cdc35c41736070f00dc823c410a20c2a83c5c77c40e1e01b88349c19540d26078b079880804036e0bbf01b580f541a3a07450da2805c4002e070f03cbc351411e20acb028e86ac4014206010462806440f2d0017804d8216c1927070f03e38351201370d7100a3808843c8200e905cf8351410a20d4681b5c080406d607d500b88026c003a0d2306888237c1925009b86288348c1a220b510f2082f0404420e510da88051c06e602570ff6823c4190a0b15004d8005c34a20af081b5c08040182036b0f6a83b54019a002d00b8833ac179a08af066a823c40d8602038ebc86f8413c200a1030081684118a1ab107588364404060fc88361c0d4c0b9a0c850143835c410a201930361433ae1e420093066a833ac086f08510269433ae18c21e410754833ac0005036b868983c84134e009301b5816320f7708bf03234346e0abe0caf068d40dae3a82036b06b8800fc009e06470e9082a8405de0a8d02c0822041c0200b50430818040f761a91005c810da177f07ad0e5681f14177d01b78de8810c41682074704db831ac036e012384ba8048c1ae901b78390806dc1ae2003f0e908160417de0647038482b8c131a058d022682a341262022502c483144163d01b780db82fbe1036064705f74206e1a1e014680dbc1c24173e036b86798320e1176004f032380bbc195e0726845dc051c0abe0221064880f041176072683c5c08040d9a041d0df6837541e62078b061dc6f4416820ad9069c8048e3fa2052283c5c262c0a8a085104e54262e1e420ad90fe88024a0d270201006081a4c38720c39041c837641e62098b056c87f440a460d3905a082e7c1ae20be107bc80244014206b10d7a813640f15098b8de8823c4186e0f7904c8802840c020ee900c88262a139708f104e541c1e0e0e0be08349c1a4c024605450ef8830ec0f5a1cad03e2818ec034e0c82861dc0804187603d5010381f1e11e207c68103c03a435621e410300808841ca205510103430ee04020c3b03ea82d143c6a036a861dc30ec1a27) (ReplayFast.packedGroup 6 0xa5b0e4e832741fb208d502ca821143f1a0587039082e8c08b21a990078821440f1a0c030647813521807097102d28300c00760d8700d58235c042e035781ab8278c085a048702a94300e0e421d4100928263c01ef1d2904cf81fe41eb20ff90f20804643d1206090f0881c2c1d1205e704f181d8415910a5b822086c0414b60f9d05ca80e540f3a1df50eca836540fb20195002286e54192f1b9d074a82e740d2a0c96852dc296c3c1a0e0d0dec820b43f0a0a0d063f81c84041a04f105d18265e08b60c8f84cd8323a08b7045b04cc42e8e3a820c2703dd8372e1b960220822dc27fc1bcd0a5b83908296c023e0c7f022d87e74384a1d55053d8335411b604c1027882e8c0789045b8ea08116c00760d8704cb8235c042e01ab0f20803dc16470b23028581b9c148e0835066282ee439820e91019c813043e2201b50f688184418050d8780608266c1b0e0d9103948143c3c82022103678309c15550d87806083444148e1e4103dd81b3c1555003b8ea0829a40452003b04cf4296e048a0445019a81abc1ae20c7f0629c18bc0372067b05cf809cc09e50c03801a874e218ff085105b142f0e0e421c8d040a839540b6a1f6d064a813c41886051f82608125413ee097101894263e3a82012504c783682148f1d41018883ac4014205a1077482684148d09cb815c83764397209ca855bc0304132e1e41011081b3c06f50c0783908006401e20d2686bbc03c41aed07bb8f8c81eea131f037904c782682133f0d110d888267c1d210a7b86d5819541e6208da86d5c1c840e120dab066a81554078a00f1033581a2c03450dab826080f140b4a01a280cdc7d541a5f04c106114349e15520d9f000c4039e08821b0107ce82e54072a079d0efa876540b5a0d9502ca806543d2a1b950dce83a54173a069507988325a07cf04c103274325e192e070901f387c6409820995042886c540f76069d068d87a74190a00e707908013c1a4e1f310e0080cec15e21e4101ce83b8406e21dc102c081384398201210598873a40ec202d305848294404a61d9d064040f9e0e421a9502d9815141f6203e70501c1a7409820f21039082c04132a05a50695825c41dc2037106ce80fc434920a0302c08138411020b8104c081674024202950d9082d84133a0d150dc081924069202d30075801041a5e00610fd08320411d21e610144830241d42019b028c82624376201c101d083844033a09b081f3c14a41b5e099506c780f9c3d390daf86d7836aa1b1f0f210580816941a560971077080fc40b020b81009082cc416c21b81032480b4c01d600410760801843f421ac10474832041d420c0902048363a0b6708510d8a4041e020e05b2864bc325c3e620a7b0d8a8301c0c9e0bc702fdc169413290a7b8ea08151401960b83053d81a7c0bf60d7104ca836c403c21f7100b882a540da20ab70313c162405be0259034e8392406a604e10f4e80dc4159d0c97839081e0c3e3200f103278265412e20c9702a2829ec171f0db100b882a540da21c8902c480dc4171e0258864bc24bc137e1c89077080dc407e20581027082e0402420b3105b0817c436e21b81032480b4c01d60041076087e8400c20e050f6c8325c0c4e068f8e948233c03c2068f06308147c06710627834e83c840c4e096b8d6087a7419020c850604810241d390c97864b81a7412d602250d6886b0434da08d10ee44310e36020b01037086b8418850617822083c84353a0a9d012a87234361a0993030b8151401960a7b04f5836c41b52017106c9833cc0556084d02f580a7417860f0d06a78329e08760a4c830bc36343fa20617064b83c34194e0a4d06f5c3214050d0617830b874a41b2607210ea0837ac119e0c5900f081e5405560c7f0515c31843762029d0f20807040bd60305041a8331417720e510dac81e24109a0339078886f240cd21da9013486ee4187e1d6d001a4185e1e1a0cf3021d8189c14990517839086ec40a2d078383c18206c178f064f05e341e0e1ab6078305e3c7e54192a1a9505688269403320bc682c3c3c8416021e99074c801340d321c9d064e81654165a1f8d060d8161c353100e780a38056c10070221010d8200a183707210f8c803c40c9e04d504b88306c0d1605a50168876040f1a0581053d82c9e34ca0db106d4805c4371a1e5902c482c9c01ce0805030b4306e1836054500b8835ec06d603f105c08192403ce1b8d06d8828aa03cf072102c48079c1805036b81b58278a17871d2905e14306e0f1a1fd1060d8314c192f0d29064b8296c1b0d0c5384b58329c13c6070b06298046201af0c85006b4306e19ae0c1b0667874a4119e059b00f08316418fe0d7f82168121c02320d7f06558019a199f0441039083c540c4e096f84f187c541dc203f10d2481c2c12de013f064280c9c0b020b8104c08046436da0fd10ec086e0406921c810dc68010403820c710dd887964199e042c860dc1c843602004902388306c0c4e0b5384f183b8407e21a4902c082e0413021d21032480d2416a5062783308189c03c10c1b8e948233c18b2059b00f0810b418fe048382a98046400ce04830655c060418e704ed0db48160436420f888431c2e940bc1059b82cd87c5212df1a49009f82604069201108497c6c541b7d06a7822081c84360202f5042c801641c4a1e75073a802943f320f9903cc86e64354a049d0353824bc3e32064f0f92825bc19871d8d07d8825c43fa201110085806040ee21d1501c080d240b0204e1044082e041302012100a482d840be20f71044e811941a2a1b8103248692405a600eb002083b043f420cb9066b8330c0aff0721018c815fc3582009d047487b843912086300b980e84190a1f1d055282e9403c50cc38390832d437621e11019680a940afe1ac10d3a8330c199e067484b7c1c84160205450065829ec0d3e09eb0699c35c401e20da900f0804440cea017100c08042c0b020561019982d841a65092f8e96830cc3b1a07bb040d824bc12d506a78f9881a9c3a5a07db04b741a9e0e421d410f8c8193c3e4a05a50ec68032c14f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x999022d82dcc115f0c510345873443b020581072e876241492025902c481972132f00cb04cb4200e08821b01040180bd410b200590712879d4014a07990d52812740d4e0721018c822bc3a5a0c030294806ac18b20d9b86b880cb43762056500c081dc407020581027082e0416c205f107b8811940c9200eb0fd0823a4174a01e306808378415490c038752821443b1a0c0300b9c1c8412e205a5062881a0c02221c3100c080e040692010b02c082e041302012100a486e043492005f0020810ec02e61c888457c302c184e07bb0f928324404360ea5030080cb418a20a0103318000415ce08af0ec64200e01ce0803022083c841b360d5902ac82854042a0325000a87f941fca09a505ff8203c0a8a07d104ac823fc133609fa8407c0564101e000106008790418c2083306274366e1b36054500658203c1ae2099b00008301c18020d970f2082bec09e70c61021b4366e1b360ba30e4c8323c09e607a301df4366e36020b01018086c943a021d25029282b441c620d9b06478301a1b370721035a8169412e20d9b062c811ce0a021bb1023983aa400020c0105f3879041a2205568239c08041d5200010600878a414021e410050818041a220739070086ce41d220557020080ce41eca09150f488274408b202df01ed811cc3a710d9b86cd8235c0cad0a5b87ce87e74384a0c25046a820b41e021d55053d8236c02020709055581304078a0851066a81a4e0d6a063f034942aae0e4204f1042883352156f0dd10f4282adc1f3a1f9d0e128309411aa082d07808755414f608db008081c2415560a5b0413c6f4408620b4103a3820fa156f0441079082adc34ba0a5d0d4e80974153a02550e468209c1556078e8413c1c2414de1e4101108309c0c9e04cf80b886c320f1f0a5b02ec81e3c191e1b0d01c987e541a360c2703dd8013c02c70b410de88293404360f0d06b883e5402c60d8d03ca831441fa204cf03688209a072705a506c6821441155078f864786c340f1e1f95068d81eec009e0ccb852683c341ae20dea83c7c7c6412e20cf306c981fdc035607210e948316409670795015586ec4379201f100e0821340052029d02e8812ca0fef0f0d0628810ec39120a4d03fb804241a221e41043942ade36020b01055b83d540eaa06e10d7082b8438ba0c5d022e820540f1e0aab066541e3e0e120a6f0f2080884184e064f06d7c05c409290ccb82208332c192a0d1b06058309c0f76004f0fb6812540442021b02da835c406460d1f86428790408520d1105958364408c2064907e48160417020889068f4332e3e320f2103908296c19960daf02fbc125412e20b2b0230825a406c20581027082604024208e10db0832040bee0e5506d880b841422078e82fbc123c0bed0daf835a801ac13360daf02aa80e4c17850ccb8021835c412e2021700658125419961d69072a836bc003f0a39031c801bc091e05b5000f82dec3b010ab7879082c04156e00e70563821743d320e99002681a64193a0b2d02c381c2415560a670d4c8200e184e07bb04018013a14cf1f1906478135412e20721052d8176410a2078d02d28299c0356059b062c80c0e085a1bb102a98321c085e0a59067680c0c3cb21bc90dc683f440c05030382a7807040302030302c08201412920db48533c1c841e2a0c51065c831bc371a1bc90f2c8299c0726021706714299e0da20a6702c0806041dc205eb04f1804641a9e04d68533c11040e421d8104a4879243a42024905e3810b414ce071f823881c7c05421c810638879c43cc90a6786a7833de13c603710d24813841302099d072480d2414920cf701508299a178f07210d8086ec4082e055302a786a043912089906da4338e085a0ce304f1431be0b120fd107b086994101a058104c0879243f720c6e8563c2b1c0e120a6f0f2080884184e0bc703278274c3fa208ab06df42b1e158e0aab861882aaa158f0aab02ec82b1a16f70b7b012942b1e08820f210563835640ab20a15010a81054064a00150ff283f94127609a506138361e37a20b41010d82eea12771f1905ff824ec083701590419822ae0d3e0462849dc151412b207d104fd8266c12750bff842082ffc0e450ac7879082c04158e090d0086818341a0e019906f38265e132e020c86f3c6c0401960db106d4835c413361c0d0606826641bce075f82c481a2c3b020d8102c0826043b1204610f40809641ad20a5903af4341e184e0cbf8de88086c197d0ac78d8082c04158e1b250e808341c15a20c0b03dd822ac009d0d07839087c641a0e0e310065836c41b520d7104cd82bec106200310603831640a021bb1049882ec400261f0902c08760403e2068b020d4341e0e4201f10683814043762012b041886f2400620c8f060381694083706b504b88106c07b601ab05dfc27440ba21d290259c288c112e04b28683c085c1ae2099b062c82bea025707210498816241fa20bb10006804ac00250ac785638341c3e320d9e8683c341c191e04f3800c81454009e0d71027982e7a158f06b506cb87c64009e0ac705df4365e1b2e0bef03d18726401960ac786b882b1a156f0441039086c0405ea0859002c879d4014a1f9907cc81e640d4e0709055b81eec1b5e0bb78e9687c9401e20bb6855bc3a9415560c3106018292e18a206630e9682ede0d060bb68331c1c8437a2043105a087634175606750d3a83f4405e21c1103318162414960a74820dc6c04160203010e92814941552065701c98346c1ae2041a84c7c03c417470d9706cf42aae15560709045282d8c0f1a1b15010682b6403720e5506c6805643b1a0e31046d42aae36020b010555801741d6a0725018087154112a0255019282f641e020f850e92814940e420ba30568803c4131e0b6302aa8032c1ae2041b0e9482ada131f0e31064782aa412e205a5003b8263c1b0e08d700d58195a00ef07f907fc800c400ee09d08555c11040e421b01052d808e410b20059073a802943f320c2507cc80b540d4e0ba30e96803c410a21d8d03418300e191e1f248341c3c8412e205a503418044214b7) (ReplayFast.packedGroup 6 0x373071486a44092200a1030082f041a5a0dcd0648872441aa606570794800141c12032b01218121c0447022301d94354e0e4200c1062c834a40b82050106a981364038606eb0fa086ec413a20c9b07a0804ac07b60831001880cdc09f2075b023340dce3a82037306e482374014205a10d9a81ce401ba03390315834fc1a5205c107888354c03861f710f8882d7c128e03870e9c87b441b6d062b83158750206e701af01b98195a195f0caf02c1834fa192f0c97014d82eb4135a079305d1834d4131d0793839087c6411e21f6506a287d5409e20bee814dc3c840e42029b0f8c823c43eca02ef0e00833e41c021bc10f20802840c020bc1068886c443b821a4d0d4880f040f26091b820a80564134e04f1048d41e4e3a82079302a087e1436f2062f00db41e4e1e420b0100a387304044a07930486837b419ea099901068269c0f760d1b00d986cb439da040d0642831443ea204d10db886cc40b0204e10440876043a4203710f2e8037a0f27079300a0818ec18620bee83c9c1c84134e07bb068d8025c0366079305f7830c43eba04890f2a813c40b1a044d042381d3c13e207f904278327c04e20751041287c241ee2058102708748406e2003f064141e4e0e420515061a813c40f260b410218818d4146a058907e882d2c05e20786814dc2e8c1a6a029a864bc110436020b9501ca81e743bea05ad06ca83dd4032a0045064b4263e05360bad0036826b41e8a098f06a240a6e1e4207210203870041c021bc10f208180417821dc10d4880f0405360415007a80cd4134a059f06ad803c4012e01b303848121c018f00c702f940a6e05361f8503578015e35f201b9031782c7a17470ba3002b80cd4008a1b7900d186be217470bad02d687d5403461eac802bc11043602005705ca80e540f3a1df506ca83dd4032a0c96802bc3c840e420057020a803d439ca09a505a3803c413d60b7380ac87f440e4605f284f5c151413d60da38171870041c021e4103008318414020c16802bc015c19ea0da2802bc1c8400ae00f105b9826641745005783908066409d6001905f78172e09e205ca8605c018c1815029b82cf8014e09820d5a8605c080418160fd503ea83d7408da075d0dae82d7406ba05ed062a86f5436aa1bad0691834440622019105a8879040142060105e08088407f2099100c286d4400a600d5039080a6c163a00f1006782dca00a7059f002940a6e05360147002b8095c01aa0c310de882d04086209b68605c03043a820c0b0d2282914048a0541022283d14066a02d50422801143f0a0f8505c281abc1ae20c270e2086de4155e05450fe88314a155f01b904f582dae37a2085105b54309e35f2072100788309c03720aaf0dbc80abc16e50aaf82aa81a7c155d0c2782a28229418a50c0b810080304040e06cd011c870e418720439041c800e437da1fd906ea83f640fb21bd905ec8272e07b209ca8103c081c09ea03750e56803d43d4a07c507ba833d43e02035506058368e1b4609008605c302c184e069380a0808843c821b11031d830c437a2043105a08297a040f0201055b80f54175a1dad0656836b40b5a09ad022a82d540e8a1b45010383514131e1f190390813c40d2607090fe88308c3ea9069383498066a131f07210f5683ec417450207839081514040e098f0f564081e040e0aca855bc1c84156e0a5b04018235c042e09e70e968309c1922060102788280418be1d8c810bc039c0e4200f10390813c4042e0e55064a827ac10a60c7a810bc085c1c620ad100658340c0f7609ee810bc085c134a1c99059b86a6410a208da846bc279c042e1f948401c11041e420803052e86a7404ba0a9d012a872343aba08d70384805c406461b0c846bc235c042e1f950551816941b1a09eb0000830043c820c6104288313a11af08d70fca8302c0f76004f068d8323e19961b0c846bc7c6411ae0c8f04c94235e19e608d70551c323c361908d7835a8364c11ae0aa307864235e0e421b010294810ec18a20a4d06958235c0d46056783ca86ec40a2e01c10fd286a040132056705bf4200e1006070903538039c0b0e032300b88274a06470c0b03274200e36020b01040183d540eaa06e10d708271438ba0c5d022e82054091a0d5d019183254183601ab00214306e183601ab86b88032c035608d705e14306e08820f21039080c643ae20d690230825a40c92036102c081384170209810ec08719416620c6505b8874641c92038101f886d84191e0495060d814a403560107003287db418b2049f8eb486ec4038205d3024f83db434a21e71057681e040f6a1ce10dd280e9414e2095702ae801041ca90c1b82da81c8418a21ee106958201c18b60a63023886ec4059e1d69072a81b7c18bd0a63822083a0403821b6d053140c8e18160c2703dd8013c1a3604950648816d41ae203230fb68180406260a01062f8395210070f2105808200c10ba1e99074c801340d320c9d0fcc81654165a0c1b010bc309c10ff02210648879040c02087e860dc6a6418360c8f010b431ce03020c73005b4085e09aa0971010b8225e0b4a0212810bc084c042e0aa386eb8364414f20aa300004375e1bae0d10810bc11040e421b01078a83144042e013f00028225c0d46042d00ef8105c0aa604bb065dc34ac3c120073065d802cc00921fa506b7807020d4706df0000835441b220d110f20819840d45089783908784402321e3107048288c112e041e809fc1c843e2a09e3064283b8406e203f10d248160409c20b8104c087484133a064901a48079c027e01c1023883e44064e00610fd081064029d013f839086c04027e0049047b4085e0e420217046b8360e085a1f150dd8832141b050803879082c041006090d0086837b41c1a0f9900ca8183412ba099706058309c0f760d1b04cc808841922021b0d96873b43c820601020683144190a0d07045bc344414020d91000081d4415be015d01068134436e21b3102c08138411021d810e9080dc43cba08b684cbc0664132e01ab04cd8116c041a0de705efc214417bd09978d968265c1336))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd150dc08192434920d1304b8803ac3b1a05db0fd080b4c1d82004100658017e00be057e81f3c7c94048203e685f7c032c0d6a01a305f7433fe19fe0dc3003586c34092a09990693401ae0482006a86e1c13541b86024106d34014e0582005306978035200a700530faa834be04820d2e867fc2654048200e68029c014c19fe04d506094014e18260dc3826a8090417050c13832a8304c361a0495052b4047e083a0dd5008f4295e01960a56856dc3c8401961f19056d82eb4182a075d0fec803d4384a1f75032a8344c1b860ccd052bc325c040d0adb856d813d416ba0dad07ec8235411ea0655068982e0a15b700cb00d182b6c1ae20655052b82bd41002005304a04295e0196015506058295c030602ff006a813041aa50adb8065805540caa0c0b00318295c03060adb017fc0bfc192d0adb8065817b401aa0b9f06cf401ae0982006a86e1c3c84019600c7820a8031c13490b83879081c841602085d0f4c83a640d321c9d064e816543f1a078d027882e0c0e120dc306b880554120e1a99056d813040e4200cb026a800fc05de1d21004c870041c021bc1019d8160409c21e41030082f04085a1f090484834443b821a9101e087304012e022503b08046403a205e104d881d440e6205108483c25c4120d0dc383908032c1b86052900aa8161c098204d500fb83164085a07bb0d4c86ec40aa6059b06598032c16660c73808c810bc14b20c7282cdc032c0b36042f052c8345c00cf01190639c31cc00cd0d17806083aa408b21d2907a481ca40bbe07a1068b4370e1e2a0dc3026a805540982058686e1c1ad41b861a9902d2805540b0e0cc70039812ec01960d4f009f412ee0e4200cb021686ec40aa606ef006b87c540976073103038790418021e890304821cc083e0d37800083a24074e07610544813740bce01a903fc834da00e700cb0628804fc000a0073033081f3a00e7072100658152e085a054b014b8154c02321c890033801cc1bb50cc7806587a14198e1e410f448182404420e8901bd83144027e0661042f81f3c12cf0109021680a5c0aa61c8881bdc032c027e00c1033081fcc06f50cc7806587704198e0c51009f8198404a20967017d8046408a6070b008487222198f0721006583144027e0cb900028331c0a96042d02438046400ce055306ed8192a1b870721006587c64058201f706e187a141a3602070f8a80bbc02b600d70e00833e41c021bc1019d80dc43c8200a1030082f04085a04e1068887704349a1a9101e083dc4012e0225008c8327c03a2075102f0407de3e62020686e1c1c8401960d1b010387c5405de015b006b870041c02033b06e183b843c820601021681cc40b02042906888770414021b210e60823cc0ec201f7008c4344e0a8a0ab701608344c3f3208d504094344e1a260f9d06128214411b50ab7806582adc0f060f9d0fce87094184a08d50416875541b56010083c1c1e0c3f32085105c14204e10a20586855bc367c0aaa0ab7046a82e0a05ff00cb07ce87e74384a0c25046a820b43aaa0dab86d58236a0f07085104e9805540d4d0b8380aa8161a0307041d008f4274e13a60f5d03ae80d740bda1b55006a8055401960183058e82e0c034501838f8c8032c1706018284e9c080413a61f1901608039c11b6078300a2879141a8a1bd106a3803a435621e41030082ee404420ef9072886f840aa20147017f4236e01961f9d010e87094105a1d55046d4274e019609d307ce87e74043a1c250416875541026010084e9c055401ce09d30275876b43f2a09e705c18185a09d707210065813ac13d60bad04d682d541aed09eb84f5824ba17071f310605427ae13d60c0a8275c7ab409d509d38d8687d5413a50d9f835a8308e00c604c1061182adc1b3e1c990080807643d5a0b1d048082e0a156f02390f5283094156d0c2381608308c04721b5d065687a94184a0c330ec64308e01960c2307ce81c743f3a021d0e1281f14105a1d55054d4308e040200c100658308c38720c39021c820e4083a00390df687f641baa07d904e5c6f6413950d9f8f8c8367a156f015503274367e14ae0d5302aa836341b3d0d5380608032c1aa60f9d00ea81c743f3a021d0e12820b43aaa0a7a852bc1eb401ea0f75067a8055414ad0d5381008354c1faa006a86a9c047c00d7015500354367e0e4200cb02aa82c541caa1b15056c8335412ea01590106803c402aa0d9e8065c6c041602005d075a81c9406021b2505928740438aa0895062a8095408aa032505ec87c041e02070107c2874941a4a0525032a805541e6200cb06a94369e19fe0da68065c014c388203e686a9c2aa40e420d530065835c4156e015b017187cc415a20afb0e00833e41c0200f10294879040142060100838273a1aa707210718813c43fa20ab70f988354c05de015b06574354e15a2097106a982bec0a52010704af808841b920c910f20802840c0209cf868886934395205990500821d43522072100608750418520c590694817040a02076907888177c376207a104948273c13a203db0018876a438520f5106e78000212bf095f0e00833e41c021e4100508180436221ca902cc8280410ea1a910390803043a820c29062c834a40b82050103b483c443e821bb103d0804ac139e083104e880f6c00621da90de480f2c1b420f5102b54257e0e4200c1062c834a40b8205010fa086ec40f42012b04188257c1a221e41075481b3a12bf095f0f2080b6401f208290f74833640dd604d90467808041e42072103688251c1d520511068b8270c0e6207f104e8810040ab603db044480b4c00621bc905e480ec408d604fb05528320419a20b2102c08256a12bf1c2d03678257c1ba504fb822086b0409f60ec103a887be41082051102c081cc43b021b2102374354e195e0d530110832443c8206010f7487704352203730e604354e0e420d530f208394436b20657062c8140437620b3304e880f6c00621d4100d7834a41e2206690df88182a0caf065707948001406560243014b8088a1aa70d11016c803e410521ee90ee0833643982) (ReplayFast.packedGroup 6 0x9d106058030a074703a300ee80f0a0747020101ddc3a440392020101f380eea06bf04410390875040ea20ec9036480cbc06be05b10d6480e8c0e4203ab04e5836440a2207310f18839c413a2033f0718802ae13a602e2819fc1c84067e0f2100ee802aa065f072101978067c13960d91018b81442033f072100a382b443c2209d10f18838240a22036f85a882f0436a207dc81afc110406be036f044487fc41fe2074900cf80e0c1c62038f0100808ac13960d91028880bdc0315038381c18272c057e0d9081b7c11041e421c810ec0828240902058102708220419a208410044806041dc21d890484808240102036f071880d0c0a0208d10fc882fc41b12037f01cb8371c0de202f701c540d0e1e4207210118832041ba2034302888344416a21e4105e087a240c121b5107448077406ed035f8390832240912035f016140aee038e05108115c22243a12019f0280808ac057f0c0b017b40d7e0e42035f044487424033e0501015f80aea06bf04410390872043b020a0902c08138401121f09048480d7c0a220d110f2087004044202e3015d80d3a046f0237013f81d44063e034b0718877c40496072106288091c3a120501015f8086c0577022b015d40c7e063e030e80bdc274c05dd02f7810087004080201dd017b40c5e3c6209d10f0882b44053f029f017740c7e3be2031f018b40b1e046601e0818bc31441b220b5105e086d44062e01dc813fc3cc404fe02c6814fc700437821e4105e08770407820c9680f9c6dc409c20370813fc09fc03e5029382c082cc204ff04d10db882f440b0204e104c08760402421b21059882dc419c2037101e8809fa038f0d1105a887904178202210da88325a04ff027f02808086c04560ad100e380a4c053d01c78eb883744038e029385a882f0436a201dd0149409fe0882072100f1809c404fe0e3100bd82b4403fe0721013b8051c3bc209cb012f409fe08820f210390809fc37a2027700a3877840b221e4106008099a046f0441039087cc41e6202370280808bc18020221012782b44028e026686e3c272c1b21026781338272e16a20bc10da880772046f04410d688086c046e022b81008051c07ce1e410e008300403ba022a8107c302c040200c10e008088403ba020e86cfc318413c21e4102d0808843b420c9780a3807720f9f1bdd07884378e18160c00817dc76e40d0a0da10d88821c43c820601011082644028e0be08599c7084362209dd06d087ea40ff2006900008168437510097805082f720f7707bb04f04191e119604b90f908191c07b90cff802082284108205810f164014e00a608ca819dc26840f7701dd02d0876821a371ddd06ee4014e00a605dc8323c0284162100e7805081ac2019709dd00ee8014e162200ae8611c302c0441007b81008030411820281003d8274e38020c0b8f2080f9e3b8201dc85c1c7144028108cb85f6807721a270f31032a8344c119604f505ae836b41fb21f99046a823d4108a0b828689c232c09ea0b5d06d683f6411ea084506894232e119606a5016a805541e6203e68465c11041e4208cb0d2e86a741eba08550f6e80154153a1dad001c80dd43f3a0edd0222872343aba06dd00aa83cc40caa0c0b0f988274c361a0c2301a58014a13a706b504e9836340e4200cb027887f4401ce1f1900ad80bbc0c8e0d1b03dd870041c021bc1019d83c34149a0b410f208180417820795067f83e543b821a9101e0800fc126200970e9080894053a058100e887c240bc100e78fca82d0c01ce0f0d065c81c84360200cb03918364c16660c5903ca86ec40a2e01c1017d8378c350102fb8d8082c0401960cfb8e90802641542058102708220408c21add04848218401d61fa10030823a41cb20ea1067d8146415ba09b1070842cce0e421b01018c8032c18b2079505998218e37620517014e807040bd61b690d408748401320aa102c08138411021f09016e8118439ba0861066e803ac00821fa103d8823a410c500e78065814a419fe0a4d065c8198418a20cf306c9834ac021200e703ca80bec0f9d00e7839086c04019604538dd88145c03821fa503f78004205f702fb00488114a0fdf07ef0104433fe01960dea84e9c151413a500538029833fa119708cb01ae81f641eea07750022805540caa00e68465c03043a8200cb046586914148a024506a086f5402aa0f31032a8302c3e620c968465c232c02aa065507988367c13960dc684e9c214413a509cb810080304019606cd0e1c830e408720839020e86fb43fb20dd5057a8272a1b8f0c0b0f988371c0e3a021d03e2820041a260cd486e3c371c03460063014d4068e01961b55058a80354181601a3052bc23c41639029b814d80d5414ad029b814d82d54040d0dc785d681d7401ea1f75068980562119708cb03ae87f64384a1f75040a8371a119707210d8082c0409e208cb037086b8418ba1b5505aa80f6406aa1d5506aa805540e420f31032a8302c18861f3103848123c165602ef00ad81eec38020e010de0810c416821e41030082f0439c2016f0ee086a440782009701cc87aa409fd0b2b864a833fc0ef7097103bd82caa11970155046582bd41e620655008f4232e11960a7b003182b6a14f70a7b07988195418161f650f9882fbc07890adb832a8081c08da0f31060587cc417de0053006a82c7415b6064e8103c3cc4040d08cb8e7a817b4105a0dc780aa83cc41b8d0a7b806581c74043a07c50400829ea15b70709056d429ee14f6010086cfc09041b3d0dc7832a8081e040e1f31052b41eee3a82065503dd8081c02b60dc6814dc032c0caa00e701038344c3e620e55014d40f9e08821b01017a808e410b20059071286d741cea0cad005287a94184a0f990dcc86a94093a03e70e968232c028e03c105e086f040caa02ef060540f9e3e3203e704f381c841b86032d0dd88032c0caa0c0b035387cc40e12057e86e1c19540d4e070906e182adc3b190dc38065805cc18b20ea482bfc7e04030207710e8a80e04069205810270822041702098100908052416c205f107b88227408ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6678d8082eb43b5a1f5501398760409020d8102c08220413020461043087a0401d6003f03334129e04020721006086c040866042704ea830743f3a1c2501e28129c04e60d71023f4158e1f3a035d02d6802de084e0433821987502001f020100608003c13aa0c1d03e286c74016d04a78ea0807741bc61dc1000087904065204a6805bc75040cc20307063087904094d000f806087504001e1c450622819da001f1d4100078107437da0dd50213810ce18c209e10f20816841ca21da102ff416fe3b82060f0f2082a243512040f830482b22001f000f0054809bc060d000f83dd80c1a0b5f0b010e9082a840b02088102308218401d60ea101b4803820b5704b9039e416ee0ff20da081cdc1a1407350097804b87c8204df00c10630827843c8205a101108768404dd05ff82ff81f7204df1f4106e081f720b87012d004a4190e16c20ea08213c0804018204bf03848186c1ae204270e1c820e400721fd907ec81f6437b20bd901ec877641bb21cb901a98190a0c6700a106964190e15b207210ea0813c4197204c1033081b640da21d2907548190c1512063280a5c20140295063383ee877040c6506138714802841b32061282bdc26440b1f060101e7c154403b9061b830d80fee3a52060f8ea083c4403ba060e8213c7504084e044300a3832440c021a9101fd4110e0846044281ffc08040ff20da901ff40e6e3b7209dc82f1c6c043b020d81008781604130201810f40807040bc5056f8f5e81cf207ff0ebd013486aa4116206bc8221c110c0fba1dc10f2080ffa07870abd0d5440fee07f603c281cfc14a4073e056f079881c8401821b0101cd80f3c1332055f00cc805c40b1e066100f9815ea079f03cf02e18157c0032052f07388244404020f2100f98790438020c010f448182408020001013783a2411121f910640816ec0de2036f06c84170e0ec20a8906e08170c04020f2103908030436021d41000c816ac3e8207e902d783fa4001e1e41060087a240c120e5107448103c13c205a10758816fc08270413028840f3e3e320f21039086c043a8203cf01e1807cc3c821c01060087a240c120e510744810cc1e221a89023b82b240fd20e71005b81f7400021b690ed087e44038205a1064080604070209e1059081604170205270d9082d840c9207090df4803ac14da006081e1c0f0c0441039f81cf8158c011e011881cfc78641c12039f02a1c78c40a5f052f03ee4158e0ade056302a1803ec011f0e0900f98023a073f01bb01cf830020a871f1902a183cc404f5039f8f2087704073d027b813d8318413c21e4102d0876840b450573870481f720b470e7102c9c1f741512035a813dc08041e4209110738878c404f605930f208700418021e890728810040002026f0744822243f2201fb06408168c0882072103ee86d441782057305a88151c021e0d9100248720405c60e21024c830643c420cfe82c9c11043cd21dc103ee837041cd207e902c9815cc0a8e010f007582d840b020181008b415ce36020899072c80704069209810628869243911054382a1877043c820c0100dd814ba0a870f3102a1879040fba0e090544815cc13c2041302bb4151e0882006100878192417020381008bc3a0403820ca1008b4158e3fd205630f1881c841ae20147000c803c41e62052f02a3803043a820e5103ee814da031f00bd0fa04100e3a821d29078882a240805052f810087c8436a200a105e08231416a2052e8179c078437e202df054880bca07af02f90788873e401420e288197c030418c209e10f208168404421da10fa0802a43579043f8754808ca018700a900ee40e7e3ed207dc822fc75043bba1e8905d4879040b421dc10434812be0fba04ae819fc77743c821e888221c110c1ce20ea9019f4109e018208a9005487d0404421e410ee081f74084d044f806083ca4089e045f039082aa412221e310738827443c220721007880e7c078600c28225c27840b421da103ee4113e0e4200c1070483704151209a904e887844089e02010390807840da20709026082aa4046e0911073880d6c3c820d11022581d4406be043e81ffc75041802075903048394407d6040281f1c102c155203e302888344406220eb105a887904014205a105e083da404420e5105888278436a203ff022083c8401820f29019781f74046e03d70704837041512018f0168873443f521f410e4087cf406b60481039e83744110205010040808c4190103e383a880f8c1e5202370209809ec031e07dd0ee086d443c820bc1011082d44075e1f3107484063e08820f21039083824151209d10f0880f5c031d041381008318413c21e4102d0870043d1206090758876841d120e9103ee8104a07af06b5013d80f5c1e5203e302888344416a21e4105e08394436a203ff83ee80ffa07c71d410ecc829e407c602eb054480fbc07ed02eb817580ca4067f000101d5c300407871e4100f9c77040fb902eb859480baa07c71d4101e980f8c06521d29059483c44151202eb83ee82b24068f03470ee040f8e0002000b060086bc407c503d78390814a4046e035f01eb80ebe040200c10ea080ebc05d61e410da4810a41a221c210ee083a44039207dd07048370415121f410f9e807cc0b9200a10776838a43f520f110ee88049413ba0fc880f9c080403e60b490f6482af40cc206890ee883a241f9203bb015e86bb401420bc106cc81bb435521fa905348277207771d41000083f2437521c9102d082f0400d204910fd483c44078f1bdd04ee407ce05c61af107008180413920e8900f980ca43ba2000a8175c7a240c120e890330807ce0d1206d10084831443b9201f30e4440ebe01821cbd02888344406220b510f208028417821c0107b487a2416221b510744832f40fba0e0906e087ea43e8204bd045e802f43e7a0f3d039e86cf40a020b3d019e874f41a7a053d049e804f4075e1e3d071e818f4147a023d0e1e80b8c1c6202eb036880f1a075f0c3d021e820f4007a1fdd062883f720747020104e580e8c075e03bb028840e8e074605110488878c41ce2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e104408260439ba0aa10d2c81c4c08820721006086c0416020859071287a94184a06a507de8078c3e8204f1007587a3404420dc90648801841d421e410050818040ac20d110d888770439f20a010d488337400821f3102af83a441e421d410f128118410ae0c81032c81f74130208470d2c83c6401d602f90fd0874d40ba2058906d08000409f21a748363c03041ba206c70f52830940d4a1f410110832443c8206010d88828043522033b8000807cc04a2084683a5c0504078a094102af4205e0e420817003181d2c18a2033b043383cc418161c01060080bbc139604b706c8808043ba200010308810043e8a083f82bd877820ea71da102858168413420752819dc3cc40676063a8089c79040225074b83a5820fc02f508238ea081ab40f79074b841f8272c03ba074a840bc75043d82081683ffc1eec0efd076b8ea083c640ed508178ea08205c1e321bc503ff81dae3a82012500ee876840a0605a104d0827840ed60da083ffc2a440d750817840b81ffc1816082283bfc07840b7f1bf100f881aea0da702490368829220f3f1d4100f980be41e320cf103cf41d0e3a82022106e487904014201f30e7c87dc405f106bb8281807720e2f0c85011b40a4e052604d085c1c04941b4101138ea0808841ca201130788402fe017e03e6837dc03043a821a4505228091404ea1c75022282114008a1f8507c281e14370a0385037d80b5c17060a690754818fc36f20717010083c243ba206bb03a18028407f206b10369809e403ba0551030082644030a1de102df823020ea703a906d041bee03e206fb038b41cee04020bf9035881cea0e670733014281d4c1ae204410790832e40efe1c85016d813040d7e076f80f881bee0f7601e0835fc08040d7e0441079083004060a004b0fc881bec10820ce102c0813843b02012106a4879243a420e49064080924006e1af903b781eec0eed06fb876087fe41fa208f9027c809e40d6200a10f90807720e67052903998003e000a000e8399c1ccc1ae20f210d8083aa40df60756837fc08041a221dc102ab83a440ba20611037f81f720df7004b0600878a414021e410050818041a221dc10e7c838040617020102ab83a4408021e91017c81f720e670733075480c2c0df6017e8185c08041ba2030b07fc812140ff20a850465877040aa21e41030086fe4177209910da0877e40e221d388185c0c2c0e5606f88399c6be40e6606fb039f41cce1ba20733037c8232c06161b5107ac82f0416a20e908395c11041e4207210d8081b440e56071b019d836820e370c0b038d40c2e11961dc10f90815443b421e410050818040b421e8905ee8264413421ddd06d080ec43b7208f9036881b6c0b120fd10d7c8778404e21bbd000683774101a1de504c087ee41b1106fb837d81be411961dc10ed0879040b420c0104d08012c0f520da082dfc08040842034085c1c0cec1b4203a9016bc378c0095000f8798800fc001e02d7003687eb4170502d7816b8171402ea0b82816bc0b5c0b7e07c5040082e0a0b7f006302df810741baa030a82dfc7504170604f50f5c83ae416ea07ad01ba803d43d4a0f75067a87c0406aa05bf048086f44022600bb02b1416fe0b7e0da906d0815e417820d7901a9416fe0aea05bf0137808840d2d05bf86b881eec06a5026f8137825341c1205be8137c1c843d521e110014809bc028205550061816fe0fba1da102d08278406a500c38060837043e8200a9006182ef40f76055100f08180409ba0185073c409be08820f21039080304360203530ebc827841af2026f03dd802840b420bc103f487cf416221da102bc827740fba063b00a681d841b620d7505d8824c40aca01810e8a8160411021d810d90825243a420b61068a81a2c37d21a81007580e84100a03bd00f4876f40a650b8385c180d4a0bff00bd06de40b5e04020721061880b5c1faa07d50f1a8707408da086d02ff803c4163905ff8e94817fc028e05be816bc1c8405ae05bb02b187904044200630185837540aea011302de824020b7707210f2a86f3205af02010390803c4061202d703668375415ea0d3902b18109c3c820d79021983004178209bd0000815e40b7502d7816b8080401821d4104ea830740f8a080105c1812fc3a52045901a382a2405be0f1103fc83af40c2502d782b187904044202d70f00824040617042705c1c74a4086502d7816b8044e0c760147019d40b5e1b3e02d682b1c6c4418c2063b016bc018c084d000f806087504388a0c450dea83d141d52035306308790418020bb9002580ca410a20ce9023c4016e1d7a01bc801fc75043d8206d10e9483aa4007e005b0122806e40c5e000f016b4016e0e42005b02b1813c4001e011282b1c3514162a0975066a802da00b71b5505aa80d543aaa00b6801fc315408aa1f01078083e14016d02d7808986f54088a0f45019a80b54108a00450fc286de438a2063f079080b5c1ae2003f00ee8748415421dc102c0822043c82084100408300405a6004b07608374400b5011380898158c170604330e2880354078a1f55021340d1e0fba034702d4417fe3a8202210648879040c021dc10d48817fa0ac70563027a83dd419ea030b00a04158e0ac604f70333817b4135a082d005b413de16ba0dad046a802da02271b5d065687a94184a00b68185c199c06ea00f5031f80b5c1ae2003f04b8807743a421e810480876840b02098102d0821041b0209a1031d832e41682030b02c4835d20ccf06670089813dc0ca6040f01e287d54016d06538ed687e74016d040f821980b5c175a1c250213413de1ae201dd0ee0876843c8205a107288278409ee01e1065c8103c0ca61f55030d4194e007e1d21055087a040b02088104c08210410c20d8102f98194a081f1dad030d4194e3a820b010185823a41d4200b90788413de09ee1d408089c08041eba1e350e0e81d7401aa01130329835c40b7f05bf00ee4044e0cc2011306b8807740c1e1dc1054487904081d0667810087cc40cce04a707ea81f54168a00d502d282c74038e0d90823fc051c1395) (ReplayFast.packedGroup 6 0xe350698872021527067b0345809cc393104038100803040ae21c6907a880ca408b20a23068880c4403220b510f20802840c020bc10dfc83da412420ef905fc82c4435621b510f0a81f740daa0fa1017c837e403f206e50f8283c1407ba076885c1c08041b421b1104d0879040b421c0107588288c1b221ed1030882e0c080103cb81008030414460d1101888790401421c01060081d643d1206090dac82f741dd21aa901e581ba43f7a05df020181004017a1ddd0ecc8377211071d1100a3808841b920c9101e0879040142060105e08344439f20a010de0800040caa1d4102af8220c144601ef80f98174405f20f19028742a9e08820f21039083cc414761c410dbc80354028203c5055487c94128204d5036c87d54028e022106e48324407821e41005081804178204290688803a418c20d99050086f04154e05150278807bc0caa021b0441870d4102e0c34851dc28ec0caa0a930dbc80354028203c5055487c94128204d5036c87d5400320851000342e0e04021d4103728766405621ab10300821c4170607b28003c0304000e0fa1054180dbc1d220d9103978078438d203ab00234001e040204410390803043a8209af04ed8261c3c820d110d8887ba418c20e9106c88078406a6075100f886fc43ba202df03748011c000e07dd0092878a414021f3d00788290c014206010e7c8380405f20f6d0e9a87a4400ea0da10200827741b6208890e1a818d439021bb1049882ec40b1207f502b28240c03020a9e8549c0804115205550549808040cee00630265829dc150f0a870539c750414e60dd50de282f1414a7059f01108372407821e41005082f041a221ee906308770439f21bc1018380c2a14e70201053980804018201e10183807c437e200010600878a43c8200a102148344438421dc10e7c83a441b2207dd017c828fc066602df003a870e43bb203c707e4419de0e4200c10ea086914148a1c450622835041e8a084507c282e14070a1af90078819da134705d1017c419de1972067704d18078403e206d105298012c146f0c010f14828043c8200a10300834443dd21dc10e7c838040617030b0374428ee147600190d7c824043c020b1d0f5680764020202410205428ee0e420a3b010081954146e0fd503ea82d1401aa089e851bc28dc12ea1cd5056c833541a8a040b028a428de0e420fb1051b832b41b5a04550519428de146e00630517813d43d4a07c50f808050400de059f0240808841102015300878790410c20d750d88803ac0c761bc900a5815d2145f0a2f061287c94081708a90205428be00de0a2f04548289c081702010ea08102c0b3e022106e48324407821e4100508180417820d110f748770439f20a010de08364406ce02630f42818440ba2040102ab81ba40fba0f19017c4281e36020b0107aa81d54048a06e10d7086d5416aa081501ec80d543aaa0d550503823bc0caa015507988202e10160a13072a8287c0d9601470e88808841b920c9101e0879040142060105e08344401d21b110f74873e414021bc107488220c0abe085101b181e7c000108ef87988195411de0e5500aa8224c141e0c95042881dfa1127049502aa801ea11df01550509823bc0929021f852881d8403e508a785808225418aa025504534096e16021c55044a83154114f0455045383ca2089f0f31022740f8e361a05a50fca4113e36020b01018086c94164a1d01044a874941a4a0525079482b44155202370642804c4089e03e28487c03043e7a09dc84a7c16dc0875097f8242836820a770d5106c8806440c021ab101b14258e01d21c21063080d8c078e096281fdc75041e3203fa803dc16fc03c20c610df0827843c82060102d080884030a1da10e608075e03ae007a84bbc11041e420925030a835640ab20a15010a87054182a0415019282054002a1fe507f281f940f7601e10368825dc0a7608a500ac836c4034a07210493824dc12fd097784bb805640146094f03e84028e0e4207b102388028a129f0ce1027083924129e090e849bc1c8436021d71049380b94126e025b03908087c02b20893048f424de126e090b0428820ea129f06d104738253a1077072100ac820ec3762089384498028e0e42004906848028a1217072104858739412860c610df0827841b3e05ee84a1c1c8403c2076b04a180564112600490238822ca1287094301f38252a126f07090485824da0eff0d9f03bf40b1e13c202c68051c028c05ca09270f98817cc108205810e9081adc125609a5047181c8c0be61f310493c0774044d092b8107824aa11c700370e90802640b0204e104208699435d205f30f988239401ca1e6506d280594034a1db900ee8238a014708b30e728028c02d60e6504938205c134a00370e9081604108208d280b5c077402d500a383918234e0be61f310477c13041215091780ee8245a1217020100ee8242a11cf01dd0475422ce11660e6506288239c11de09a504698205a11cf08e7040b8028a116708b304218065c0be61f3102d2820ee107609a480cbc21040b021d2100458065c134908b38391817cc3e6205a504d28234c107709cb041d80772012f01dd004b83772032f01dd0ee08790404021c01060080bbc13960196840bc11040e4200c10d80814a4114a081706b88710402c21d110453822cc10b20e250052830943e4a1f41062880884078201cf02c5422ce08820f2103908030411660d5902ac803d4384a1f75044987d0409e207230792808841b920c9104ac87904014206010f988157c1a221b110f74873e414021a91074881e7c067508b38390813c40cf608b301698073c10f60c51054880a44000d087b810081104018201cf043d831443a0a1f3103a580f1412821c810fa0816c404420dc901e08228c3c8200a105e08344436221ee90e7c86f041d22040100588001c0f3f05d103cf4229e36020b01039280c04364a0b250e8080c943e020f010380874941a4a05250554808dc114d01cf80608224c1e6201cf0798832e41e4206c704458160410821e250f848118410ae0c810284802040cb2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e41030086c4418c20a010d4880784111e0f1107a88034e15be00008589c0804018206cd06ec872e41626015507348034c1a6a1e85053942c4e02aa01dc81e3c1334078d0bdb85ed8233402cd043f8e94810fa02cf09af03ee42f6e1416009e84b1c080401821c39021c8776402aa0b63056f8000418020be70f208258a013f015503ee430be0ea604e7061781d4e3e3202c100a3825da16cf02c105b34034e00020155056f425fe040201c9023e837720b9f05cf024d4022e0302048105508022c0985039b81cd876e438420b110f20802841802051d01bc8000412fe0050824dc090416cf1c4104174282e3b8205510ed0879040c0205a1060086ac413c20a0b00f04082e196200d883f1c19541e62063b04bb81f8a092f04410d808125c04160141012082d9c0f121e7106f2800a4129a054d024d8034c12ea1df103a98027a16cf07210d8082c040382018103b8874540702058102708220417021d8102a4825243a420b61047086d341a2a1b81032482d9c0e420f250024834240f6202d304ba805540aaa0d3505ed86c041602016700a682c4c36020b0102b0820141d421a810079829ac069a04b905438014a0417020b04ba877c4130607538740817ac038202830138825343ce20de506ba8153401b60db1031d8053406f200a1058882772059702010390878443762094d00a68364414461d510f48810020227006303ff420be3e3209778ea081dbc0e1209770726813d406ea00f506ea87a941eea0cf50f8080d54378a0bc504178044c0595097784bb8018c0ea608e7034d424de0f760426834dc249c051601f10100803043a8201dd0ee087c840aa21b510285879040142060105e083314177202210462821f413220b51019c8288c1b2206ad0f6883f243e8a002103de81a6c0e81008787388272c1445042780028109a107f0685041f41d4e3f22075306188176437a20b4102188021a12470721068481ec4124609368043c249c010e0bbb05d5820ac1e420b010eb882eac0ce60441079086c040f560721031181c8436020b0103f3809ac0e4205d7012a83e540f2a0fd104988275c0036046104b48160409c21e49072481f7c03ba08eb0786831440d8a0cb9012441d4e03ba0251075481d4a12ef020104bb803020edf0201006081dbc12ef1c39061c815ec0e81076f839081dbc12ee0c3102788018c105e0b0284bbc25dc0fa608a501ef420be3a821bc505e2825d437a2011283e9c1f4c032a082e83e9c11040fa602f5041741f4e0fa601db02ca820ba0fa71b0107aa820be105e1cf5067a81ffa105f082f01aa835540ffd082f841787a940d4a07fe8417c20bc09ea08f503ff425de01ea1f7504bb82c0a03b7082f07ba81dd40ffd082f81ef8018c0ffe02010ea080dd43e021bc505e28044c1682043106ba815d4105e014100ed873041fa207d300a08137c3c820e4106118075a09bf022100eb8081401420ee9046581ba20227063b008986c4207bf006303ff80f7a16070d9f00f0875040ed60b03026f41dbe3d0a05c500ba8367c14fd0b93806087504348a0a450122809d4388a0c450e3a835040a82044507a280cd405aa0845002287e141f0a07850dc282e14070a0b8b05c9805ec0ede070905ab812ac114a0ba700dc42d5e0956028b05ab41dbe0ede0837061882ecc0c5d0837841b86f441682043100dc823e4120a028b0fc881eec0f4d0837841b8012c075207bf037b42ece10a20ba7014541dbe0ede0bb283dfc1efc03b90b9385c982d6c18621bd105a0810c4037208f9048282ebc0ede08a503b181eec03c207370025830043c8206f3051b42d6e16b601b9036b818bc114a03cf0f208318403c20733037981bea079f1c0101e781804132201850ef086d04103e1b7903d181cca16b70b5b047880b5c174f020101e782e9a0e6701b9039982e5a171707210d7c82bbc03720fb105c58244c02860b77027180b9c170d07738e348078205cf00370e9082a843d0205810440826041082008106c080b9a16ef072104b8800dc36f21d21004c82a843d02058102708220413020841025a802041b0202d305bb832d43c22050503b98101c05cf08a50173804ec0e66042a85bbc2ddc11f200330203822940e66023a8577c151410a20b5b056f80a2e1bc60000851bc28dc000108c3822083c841ab20215046141d4e0f7e07528581c75041e220e510d48879040c021dc106488325a15bf1d41056f830c434d21bd106d4836c4160603850145815541a6a0aef0543c22a4150d0aef83dd829fa051700c1042886fc403c21be10145818041bb21cb9029a839a40f7509038d8083ad40e4a0255048142c0e16060aef035a815541a6a0af70583835c4018207eb015b81e141d5209168583c08040fd6028b015b80784048a0445019a801143f0a0f850d7c823e4120a1dd1078483aa40b120d91014283444062201910f20802840c021c01058886ac4030a1e15008a86b5408020ad504448779408420b0701ee81be20fd70201006087504358a1dd906ec872e40fd60a7f0543831843af208c10f20802841ca20985078880fec3609065b84e58196a1207032502274174e0e421b01058083d540dc21ae10e2e87234102a0c950eb480b8410160d690dd8824c4176205d307b68240a0b7f00c103ee83e8403b90adf81008030415be1ac5015c8376439720ae702df4285e1d02018103b88160409c205490470801f4142d05bf8428826bc15ae0d3502df8318437c209e106bc879040c0205a105e0870b40a6a0eb102bc80d6c15660071028882a3c15d50ab38ea08368419e207dc82dfc26ac03c21e4102df879a41cd10a9381008051c04421e4106888195414460d910f1a87744157f0201055f8220e11060a9305598000418021e29050087904014206010688803a43b821cf907008001e0caa0a2306c88001c0902010f00a98220410a2086100758052c12660da906d880fd2000f068b0100811040182085101a9807843a3a03330df883fa43a5207dd018e83e8405f20c5106428177c3d2207e90200816dc1112) (ReplayFast.packedGroup 6 0x102df81d841fd20d110f14828040bbe00a1030081fa4366a07390e7c82cd41c021b3902f1816dc05f20e45017180ce41d2207310f4881004006a08890302872041c0a0cb702c08060403821e71010c81df4159e1b7c8145c0a2c0cb601dc8465c08040a5209370465812e4067e1dc1023e8790405ed03078ea0813d43d720eb905ba80dd4395a0dd50f5281f143e02026d01aa81714378a0bc5065c83cc40caa09e7018387cc4019e0141026082f5c11520a528183c0c1c0282097105e78050c02e20975044d8125c17a5089b839083e443c221bb1044d82534029a030b007f81b441b420db106ba816243f420a4f062880d3409720052807fc0304121e05df007f83e840f421e41029083444395200a1067c80b2a11371c2105888790401421c01018880b2e05c602ca8185c6c4406f209a10f20802840b420b110ed080774121e00fe8183c1ad409820bd702cf822a404420dc901e08790401420bc1068887ba418c21dc10e7c86f04060e04070185406fe1e6201bf044d8141c040207210ea081ba41e32031b05d687514028a1e450ed6832b41b5a05ad04d68115416aa1ead007881fec028608a50f98828ea17af0bd706188233418da05d90d34803bc04020d6705d687514028a03ad0f22876b4195a0dad02d6826b408aa0b5503a282514368a00c504bd835141a6a01dd0151425ee0a8a097b0f8c810c416820fad0156832e403ba01ca84bdc03043d5a097b0f98807743b821f2102a88768436a21e410050818040b420bc10e1680c14118a06b103168061413c20b5101408230403c20d91074882df406fa00230ebe803041b220e910140823041f921dd50f2683714019609d906be8170a0047002300ee8020a1acf0d6700ee81d9a1acf01dd0ee0879043802040685ebc75043d821d4105eb80554040200c10ea08359c3db204c702be82d14383a1bad07568025c17ee00c10e94834ec39820e15005f4025e012e076b028580772012f0bbd004b4131e040204c705d687514075a1dad0656836b40b5a09ad022a82d541e6201dd06a54131e0ffe1d4105488131c036a06ba86b3c08041ace0fe903b582eb43a8a014501d6879143b5a0cad06d6816b4135a045505aa81d140b1e01dd0ee087c840aa21e41005081804060a0bb90358821f43562099106b1835ac08f207210060875040da206ad04be809e41a8e02ad0278822941fa2058904f9823043bca0dc506c4877843b121ead02c081b6c024202d284f9c7cc413e605af031b8181405a6017d036d81e1c0f7a1ead07d6879f41cf905af82d7800dc3eca1eac86b1c74a41ac5058f82c7806121ac700c106b1807720ed70f3103b54358e3b821f210f20802840442098506b141dae0ed600ef80ee86d4417820b5106914359e3a8201dd0ee087c843b421e4100508168418020bb901108394436b20bdd0774827841e220d670100803bc028a1e450677811e43a821f7106af403be01de0201006082d14383a0ddd05de87d043e2205d68077c06ec01de01e082ebc33bc1abd008b80908020403be058104408022c02d1026b819486aa20fcf1a950177825da0c47058f0d584183e3512060e83b9c1dcc000107ab84bf8155a0ce7067d030886aa2073702010290832a411621f04824bc750416ea1cad024b82402007f0005001f42f9e05de082e8337c368409f209bd0000808cc355102fb8ea081a1405f6066f0fd4876a4078e0f1082e7c09040b9d00e386568309405aa0f31032a82cfe02f60976817dc1f34020a02fa80abc2144185d0cef867787502185f01470de8830bc02ad032f846686f44020209010d7c807643c02001901208340c0d3501bf8454802a43a52012700df80cbc167d015f8120831d416cd0cef83dd8077419dd028f8147815143be2017100af805540e4200e3061886f441b620da9008087874379a08c70633c6ec418cd00e38071823c417b60ad7856b8000e000600010f20878a417ce0d11016c803a418c200a107488194406a61a4d0eea801d4073606d4866dc06d40fb902f38179831843af21e41005082ee417ba0ddd0d3e810fc00060cda81f5c7504045203ea8415c75c405420fb907608210419c205810270879241c920d0d01248759414910bab878a8140c3e29033f80ee8025c067e1dc08343c378c0d0d069b8428802aa0a070529049b40ffe3a8202330788806d43e2203fe8145c021c051500ab805581eec07f60c568055c02ac0a8a050284c1c318437c209e10f20818040b420c01029a87684162505038281829ae3d0a0ade83b9c71a417e505cf84e98173a0e2f1b01058086c94164a1d01069281c5a0a071d41063b83c6403ba1f210ed086d440a0600a102d082f04118a09e105a881dcc17e50717879481c5c026102c78ee0876843c8205a101634253e03e21aa8803dc130400f50aa786b882a9a025f0e010648804ba000f0e0903ee877043c821e89030480d6c1d120329053e82b22146f1c010110804be028e012e8257c750418c209e10f20816841ca21da102574044e0e1201128097c04bc12ed07d78f2a803c404f9048b87fc80002152f1e690ee0839a403b90c63879082c0418c6090d0086820b43f0a1e190079836c4381a067f054b828fc13321d290d968162418a201710fd08122c04b1067f81e98750414021c91030082f041c020491017183c440d220bda8631c03043a820c670d2281e14370a0b8501c281be417260c630600828043c82060106888380405c6067f03eb829bc146d0c6386318001c3c821e690734834d4188d00078e0080b8c188f0353023182b7c146d0c67863381ffa152f0de300ee877040aa21b510f208180417821c010d5882d44152d00ab80558249a18cf00c10633803043a820a3f0623830043c520a010f20802840c020d1100748708418c21dc10e7c8380403c202e305ed83a4414de07d707d087dc4135205df051b80b7c05f207e90f9e83fa400ea03c70e1a871f418fa017100038253a188f0c4701e9c750418c601e10df883c4407a61c690069403ce3a820c2b0171870041c02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dd07be87ea43aa20761077680eec07b600a10738830341b3207f900d4809aa0d670201028987a140f520d5103598244409b60ce70f2086d241a220d9105a483ea407b904db8e1082c443c8200a10f908164a026f00c1038c83e840b7e0137026d4150e08820721020686ec403be055301cf872243c12053302a14321e0a52000e823dc1c8439da047b0d968117c081a1bb106434117e018204b9022f874a41d52056f005e8177c0b7e01370367415be01820d1b02b7879041ed21e89036787ea43bba05df06ee87cf435fa05ab05e082bf20adf0201006086d241a221c21007e877040a220ddd02df81fc43bba05df05a486bb43e7a056f05e081bb43f510c8782068154c190e042f0676829641f72002f0f0c82d3c14320aba861fc30fc07350503822081c84197205030e76811ec365a08cb06f18274c081a048b04354140e000a09d3028180a2c0cc21b2d06288377c05ef020100608378c03ba1dc10f908790401421e8903048088416220ee9043e83a2405ee07f3023e875441f521f41041181e6c07b905438f0c838240a850c2f8617802aa14770155051d4061e030e03530589c318437c21e410300830040a6a0b128037c113c0b8d028f86b880a3a1477065500794303e1eea030681ebc0f5c3a81003f801f87cc4181e1f5507988195414760545003782b0c0cd50a3b8060814540d360d71051d81c2418ce0bdb07d08177c0fd21f3d04ed808040e420a6b007981a7c130e0db106d48118c06a604d300f0879040c6a0a35063b8000437e20d1102c483fa43c520a0106c88288c0142060103a8873e41c0202f907b6801d43d2203c70585400fe1e620655001f87d5409260d7100a18145414d6085106338064c10a200f3034f836c41b5201e1031a828d4066605bf02c480a0c138e0fe902ef806040fd20b0e8249c1a6c0925010b83b68102a0c87055500df4303e0482003f8260806fa1587070904d3806fe17ae0d710454802a40b3e022106e4832443c8200a10300803a43dd20739059a82804352201be84a9c1ad40caa05c68307c6c0416021d21044682d8435020ea1001281cb41bca0ff503864171e12e20f3102e3814a40c1e070904a982b0c007d0d1b86c88344406221e4100508346a007f04410580832e410a20d45001f81a34181e0cf303218042c02060e8100e08128c0b1a011b02508036c0a9e1d21004c82a8434a20aed02c0813841102044a8251c12e411960441022f83064094604c30e4087484356a0fb90db68160417021d89038a81b4a0217044103908009402160d2b0474806841f721fa10e40819241c42002a8321c1c843c221bb1060c816340972045f04654042e08820b010012834ac1f721c810710807040302010b02c0820640c8504a38d808270411da01c102518040c14da010a805bc0014016d044b82308702405fa1cfd04308019401d60061067e8146409fa03a48211c108c08950d1b8f4482f741a35045f8e94803043a820c3f02ef802f408be1e410f44839443bba0f1106ee81a4417ba00af03ee430fe3a8205bf0ee0879041ca21b590788813a4187d0abb8e9480e6e3a82045f0f2086fe41ed20921072886d640ed20f11034886fc409d2039b0334870a208bf02010ea086d241a2200fd0ee083aa40fba0333034883c4408be0abb016f838a40f5606ff02e88028416920d9901e14122e040201dd0ee087c8436a208eb0f208028417820f69049087a2417ba0b5103b48777412fe04010f4880f840a220f05053c8122a119708cb04934183e0c1e007f06bd874a40402044103908750416020c5706308790438020cc505dc8394406720f1104d3802e4119e04af030f401fe04021d4500a281d1400fe01710463807843a520d8b039087844376208fd06b6812e401821d4101a986fc408be0f110728879040e0a00fd02ff83772118f07210060875e437c200a1030080fe416221ab101e6869a41b520db107d680ab4118e1bb106b6812e407ba1f3d04e64183e0c4607bb00f083aa43a52060f0323801fc058e01dc8323c08040e4200c102a2802ac0e8a0d470d34836c41b520171015683eb4118e1bb106b6807740c8e04b90f9080cfc01420dc501fc827320b8f020103d78171a088f00c10494839120f5f05e3034d81ebc13a607ff03848111c3e62028a8223c111c13bf020106f180774124e1dc10f9086d443c8200a105e083da416220b5104ef80bde05ee03b683d7c1ebc0ffe08fa83d7c249c0f5d05e382f18254a166700c10ee082ccc0b7e1f3d02ef4001e3a821e3103598144c1e3200068219c104c04a2043280fdc144c3d0a01fa8289c142c189501fb806083c2409f21dd100fd87904180201b10f44839440a260e890013811dc3e7a1f7d02c980cdc01ce1f2080fdc080401821b490688820a403e6051106c883e84122201fb05a483ea40bbe1a910fbe82fea0a371fa904874319e18ce072082f1c0abc02e205e30ee08768436a21e4102d082f0438020c010f448182413c20b5107448146c19e6072705358305a0a370527028d82a3418a20cf30330834ac0212086f042f4146e14d6051a82f1c178c34d20c8b0ea082a34142e0cf3021d81a34024a0c4a850bc1c840f5204f902c68263437620bb102c48231c142d0c8b8428803ca0bc7072102f183e443c221bb106458214418c50c4b837382a240fb90c8b8546830641916043b02b981a320bc705e305468303c18a20c4b022086c04160203190002819840a7e1e8502c98074a0a7f053f0000839c415fe02010ea086d2408520d110e108143c17e60511051183c643aa205bf03ee8001c169205df03b083064157a090f07be87ea407b60eed0226802840ff20d990d54414fe3a820c01050086ea43c82060102d0810a41a221c2102878324400d20f1902df81f74000e05df03b0830643f52090f02c6814fc0116073100f54178e14d605e28209c318413c21e4102d0830041d62000107388104a15ff1e410f44818240fba0afe82f1c0804088208510079836a40d3e01e104d580d4c08c60167063b86fc43c82) (ReplayFast.packedGroup 6 0xb1b023d8066213ef07210278827dc16ce0c950545814aa16cf0b670687425de0d6a1c4105eb42d9e02b6017a8687c343c0ea509f78f98827dc3e320b6704bb812541ae21fd10405427de151609f68569c08040b1e0a1b0f6a83b54020202c105f580f140d561f3105698335417b61bd1060f82b5a14370a1b035a828fc17ad0a1b80aa8269e0e4209a7035580064185e051502788286c02f7017b03b741aae0e4206c3061880c2409e21e5503554269e0e421f3104d3800641376069b0089821da13770d7104dd8151414d6069f0615830c402e2088284d3c25dc028e0c2f0e88805841ae2022106488139c3c8206010d8882804134e0aa70549830c4111e012700f94163e3e32015502c742a2e0d6a01be82c7c1c8401e2058f04b880abc0dc5058f801f80f1417d70beb02c782a2a0dc706b506f942cee040200c10366808e438720c39001c86fb43fb20fd903ec86f6417b203d906ec872e402aa096384b181c24167601d9037187cc412ee0aa7038341b8e0dc6072102788130414be06d884b1c258c03b2057b0f9881c8401e2015504d7829fc127e0ad90589826ac3c820a9705398077214ff1e85053f86f840c02053503ff839a40d6a0aa7045282b7c15b1057b8390803c40af60155054382b64135e01dd058f42a1e135e0d350543807720af70df3036c4258e3e3202c1032a8258c15b2057b0618810c416821ad9069c82c5c0db21f65024d415ee0af6034b0e2081b643fa20d9f83d181b0a12c705450de88258a0d5706ab0e6a87264131a062f0226825d41a8a0cd5058a80b040caa0d9f045f8157c03c207ff0e888051c04420c91017d879040c0201f303a1810a41a220a010d4880acc11e506ab8ea081aac3d820ae2817dc088419221e41030087084362208750d4880bea15c70ae300aa81954054e0d0b007987ab41a8f0a0b06a341b0e00c60b9b008080764163a1ead048086be402e20133809981c3e0caa070f00aa81b0c0a8a0c8a8055c1bc43b320d1a8387c23340e1e1c990428802ac002d0b9b80608750405820a5f0d22829140a821bd507a2819540f17017103c582e4c17350a5f832a8297c18760f31010081d1c0fc602bb01ea805c401360623064940aee040202bb01008024c3daa0ed50016805c419d60bcd040b8335411e2020301a981734190a028706b88064c03b9009380ab83c84134e00930291422fe117e0b3e82afc157c17cd05238291822ea0fc707ad0e5681f140fc507478de8810c41682074704db831ac0246098b0291c35c417cd098b84c5830de0ffe081a84c5c1c24173e08bb867982f9c11750c3b810081b34083a1bed06ea83cc41876098b02a28214412c5065f8ea083c640452065e852fc080401820a5f0e1c810e41baa0f31061b82b643fa20523069c876e4173e0d710065430de37a208f1061b816441ef209910f20802840c020e51058881544078e05ab06d981f7212c708f104b1415ee0af60be0852fc297c1a8605450ef8814ec0f5a1cad03e2818ec034e0a36829dc08040a7603d503e38282e01d21ab10f208180404420c9782a88325a0a770201029d80aee0faa0b450f1a80aea0a77053b00abc055c0d35053b810087b541daa085104788307c0a760a0b00018027a1a870d4306dd81f2c0b4e018704d9825cc134e0def00dd81f0c13a602ef0107425ce3b72068504b9806ec107e07c280c3c7084030e0b10841fc274c05de083e82d3c20a40d6201878f208028404421f21064b41f2e140207cb06f14350e0f5a1cad03e283cc40fc7063b0d88879040442014703f14297e18da1bd1021882d040e8e0c6b04db8297c1a860be784e982f9a1be707210f8c803c412e2047b06f98018c0caa020100c383f5408da1bd50798805541a460eb102d08278402e205a7058a833cc0876035306254061e01820155018383cc4030e1a45052283d140f0a1b8505c9835ca030f02010060805c4030e05c704ea812b4043a1ed5076a803343e9a01430281821440326028f00ee4061e37da014306798140c0876085100c3820721be7072106f98333408e21bb10f088018c0caa0f3100608750409de030705c58165c110e02f30fe88260c0a850887838482144110d04ef810087504168a1e35070e811b437aa03ed030e814441a2203110f208028412420e510588813bc0f9e05dc8179c03043a820307017982e2e348a0a45013a87114188a1c7507a281e14370a0b8501c280a14171606f90007839a409720a97037e814d43c8200a1030087a24130a0bdd00c8877741bba07ab06de40bce0b2e09830443c221c0a8509838100803040a8a09830179827540b8d0df386f98287402aa017106fb837ec0a8a1df100318355c040200c101838214413060d9302e382754095a021d0f6a83b54019a1f4d05e680a3c05e604d301fd8165c014d0dfb86fd8150a1bef00c10ea086914388a0c4506a08150437aa0f4503c286e14050a0df70ef882bbc0e050543858a8735412ea050286f9c37cc1c9a07ad00aa8303a1be70df3003183cc40a860af300aa82ccc1896000f03d742cce103a000f04da41ebe179a001d02b681eba189705cd0ff68171a0a871c85014281fb402aa000e84c1c6fb4136a0bed04c18134a0a070cd5056c8254a05e7020100608254c0baa0c1d0256808743daa0ed505e68335417da02f282cbc00b407da08b904a9411ee1e420b010e7a824343bda010d06f6817b4135a1bd9067a820b43f0a09ed00f687bb402e2047b0106877c40caa059700028140c0a86044380aa8110a0a8707210d968055414d6041306288150c0a4e1e190f088312a0a4f0e0903ee8149c08b200068625c3db40e161c890084821cc3c821c210ee08312c37ba07dd02df81d840bbe090f07be80f6c181a0da905994140e02aa069a823dc15141e620155032a811ec0a05044382118110a08f7072100608750408f6000503308321c365a0c5102a18001c3c321e11038587224021206b3078c86f7404a2013702ef87cf407761e410f448182406b60e89043740eee08521c210ee08277407ba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b01058080c043a4a0525055481c5c010e055f06b88113a1b9700f105b1c254c007d035781ab81c24114a0b6303c686c54041a0ad900dc839541b1a01590ec6838c415a503578d8082c0406ae005d075a81c9406021b250e8087154112a0255019282f641e020f850e92814940e420dcb0568803c413460b6302aa81a6c08b20aa906b88113c0a521d2904758108c031e0b830119800ec07960501002d83a441b221bb1001881cc40ba2075104e88115c0d1603da84d1c38c400f60aa904b88169400ee09a3052380a2c11ce071681abc11040e421b010139808e410b20059073a802943f320c2507cc80b5402ee0dcb0e96803c410a21d8d0341803de00f61f248139c09cc393a0c9d07ec823540b2a08450fc6807cc0e420dcb022c86a6401e2085103c6803dc00f604d4807bc25c40b4a00f7001d8291c11ce028b049380d5a01ef07210ea080494134600f68139c11043602027307ce82e54072a079d0efa876541b2a07d900ca80114372a09bf8dce83a54173a069504df409ce04e61e0d070686f64105a1f850506831fc0e42020d02788372c133f09ff003dc102c00f509ff84ff826621b971d4103a9822fc1b9509ff84ff82c6a04e70721013982cec18fe099f0fce870943aaa066b066a82b4c098204f106cf80f12133f1d4104cf800ec148e03e701458239c3c8207ff05914291e3a82040b052383a443da21c6907388184407ae050b028781b9c3c820835066282ee40d9e0035019c8336e19b61d3881ebc08043a8208eb02ab816fc080207dd01eb833e41bfa01b5005081684366a0739006e800d40f6d0a478100803043a820d11018883ac4148e1e410050816840a5208bf021f823ac0846018f0e0081d6403620e51036782fe40d62077904d083c440bbe065f0f9e802f43efa0d1b0ecc810043eb2067301054267e040200c10ea083c64024a09a30e9481ab4133e0be303fc83d64090a0a8507fc879040ea607d70511870041ed201b1066282ee41df204c5018883ac416a21fa9065880ce4014205a105e081cec0bfa0bf905888278436a209fd00f0807740fba05bf0085835c4088e05df017c874e43e7a00bd0487807f408021efd03a88174c0e4603e302f18056413f605f281f1c363407c602aa82f1c2d9c0bc608830099409ce048a0445019a82e4c1ae20c7f033dc18bc0372067b05cf809cc154d051f839087234102a0e5502da87db4192a04f104fb8147a07970d11018883ac43c8200a102d0808841dd209e103a981ba407960529005b4268e3a820f1900928267c1b421e41077c826840b420eb10ed083a440b7e07dd07388268a07af1d410788839443c820d1107488174407ae07dc84b1c37643972096283ebc1f5c0e41005b875e8016c0c661e41060081d6437f203050728819bc0ba203ff03ee418ce04021d410688803a41d2205570158817440c2205bf03ee83bf407ae040100da833e40c6601bc85b3c1c84003200f1010f40fce0e42031d07328171e01e205c68119c23ac0846018f0e948236439b207790f208028404661d7901e54063e0182021b025c816fc031e0d1a845fc7c64117d0b838ea08267c17061e41011480fca00b71d410d88821c413421e41030081684060a0e510d58876841e2202b1077e81f74036a005a8335c02ac0caa0f310569402ae0e4207090055833540aaa03c50078819ac0d1606e28055c1304078a05a503714363e3eaa0a038260825da043f0aa9001f800620fcf04410d8083e74172a039503ce877d43b2a05ad06ca81654032a1e950dca86e741d2a0b9d034a83cc4137d05b3826082a2a137f09bf0384816cc3e3204c104ca822fc0d3a055f0f4e832140fce0d7100a38056c1c6a02210770879040b020d11059883a440e62021e83f3c274c0fcd05b3839086a540b66054507d88280c0a52016b04ca8363c001e1e9c80b5c042c02d503cb8100803043a821c01072881b3c1e2203eb02ef80f2c017a0611005581002084704230213403ce3e7a0bc884dfc26fc3e6200f30d8a82d9c151609a702fd403ce3a820545061781a6c179600f3053581a7c17b60d7104ca8176434d20db106d4807843ee20171054a81b440806062684dfc1c8402f61f19007882a2c132a097104df8151401e60b8e84dfc30dc137e1c89077080fc40b020b81009082cc416c21b81032480b4c01d600410760801841c0a1ed9034781a741e42043304b5427de36020b01037086b8413ed081b822083c84353a0a9d012a87234361a0993040d8151401e6069f06d8836a402e20d93067980aac109a05eb014e819fc1e1a052706534206e1b1a1fd103ff8206c3a520d93039087504190e08cf022f807840f2a02ab0257828aa10370f0d0679810ec08660a4c80bdc05ec103609a785458269a02f70bd700bd8269e3f2a0c950d4a82b44134a019904d3407ce1e420b010f4c83a64009a06990e4e832740b2a0b2d0fc68335c16ce1a988273c051c02b6022106488139c04361e410300807cc08520d11063082804352202b303b94335e0e421f19007882a2c09aa0971066b81a2c0b4a02d10ec081e340b0200f305934335e19ae054500b8835ec06d603f105c08192403ce1b8d06d8828ea0cff1d29033f4335e0f1a1fd103ff8335c0906096f0e948321c119e044300f08117c095e0d7e84b7c11040e420f150219825ba090707210d808012408e2048305a9810ce0cc2043300f04120e3a520c8704678117c088601e10216812bc09050443822187c52186f1b150295405de088207210d8080bd410b200590712879d41cea00a50fcc83e640f321b990d528127402ee0c370f8c82a2c3e4a0cc3039082c040a8a069b007981a7c14d60d32861bc30dc3a5901778f98805dc3a5a07db03b7405de0e421d410f8c82a2c3e4a05a50ec681a6c01e6069f05ed829ac1ae20c3102ec869a41b620da900f087dc434ea040300bb411ee39ca047a85e5c2f2c17ad047b85548125408f50bd7835a82f5a0a570e5500ac838c4041a058e850dc325415a209a500cc8286a08f70999056942c6e0c1a) (ReplayFast.packedGroup 6 0xa0b05654292e0e420a4b0555801bc0876087f04f3874b40ea60c910300813c4140200d30ec6421fe0fce0721007881c8409e2087f072a8325414d608530097421fe10fe0e31056881a6c1a0608bf012d421fe10fe09a50e4c82cdc353208510569410ee13ce087f0fca401be08820f21003782974353a08550f6e80ff404ba0a9d012a872343aba043b0384805c410161b0c821dc10ec10fe1f9502ab816941b1a0a6b0000830043c820c6100b3810dc1e19016786288059c06a60a4c80b3c321410a2016700f081d84361206d1033880a4c02b9043b821d87e54093608bf04178157c191d043b8f8c810ec00f60992821dc33cc08760557803d86c32087702010ea081ad41b26081b021d8155c1e19043b839086c0408760c510526834ac044e05668037c01bc0e12017703f3807cc10160171023d4202e09360a8a8037c6c041602006f07aa81d540dc21ae104e28717418ba045d040a812341aba080b064a8201c11ce0a068403c201c11cf0d71034d8239c0516051e8403c11041e420721018c875c41ad2046104b48192406c20581027082e0413021d810e3282cc418ca0b710e8c83924070203f10db0801ec092a08070294823ac11ce0423003287db4031e049e8403c16d40e420c510f70834ac100e0c5b0531811c4376202cf0eb4839540dbe00d28405c126c0ea608bf04178157c092a0c9102da835c410161f6d030080c4c140200d3072a401be1e420b010037821743d320e99002681a64193a1f9902ca82cb419ae087f83a9821fa19af1a99066b801ec09aa0971044b8084c04021d4104938155e11d60dd70748836440aae0a790000878a4140200a1030081ce41c021b39020080ce41eca0915022c8336c05bd0927822081c8436020f1506288249c027e000502b98089c085a01df020b8154c073e0cba8113c1b7c044e000106a8836441a221e4102c9415ce0e421bb10f08810b40232022702b94249e0e42092701458360a00df0f210580801bc121a010d06f6838341f320195030682574133e049b03a9822fc0abe099901108324404361b2d0e76879040c02040d062883214197e08b684cfc0664133e08e70205827fc041a0b1b05ef4267e365a099f02058266413fe0df304574267e0d36099e8037c11043602006f017a8216400b20e250f3a802940f321aa5024e805dc0e4203190331874b401ee05290475805ac11ce042300c78366a01ef0ea504288763401ee01728331c126c0ea608bf0f928324404360ea5030080cb418a20a0103318000415ce08170ec6401be0fce006f0f8c8126c0ea608bf04178139c04360d71012d8214417760aa7054981b0a17770bbb073280b9410660b41040b401be08820f210037835640ab20a15010a80c94002a1fe504d282ffc15be054503e8825640146040b04fd42b7e01820159034d82b7c1ae2040b00008739418020a010f208180418c20c91021b80fcc18a2083304ab80d4c02ce0a3b00f0805943bfa0fa106d880ccc3e8208c307f481fa43b1205810307401be00de0545034d82b7c1ae2040b000082d9c180209530f208240c09e5006f803782d8c3932007b055381e8c0e1d006f8d8082c0406021b250e80874940a4a0ad10718801bc00f60b668037c1c840d6a05a504b8801bc0a5208eb04738108c031e04728037c01bc051607168555c3e743f3a1c25061282354105a0f010eaa819ac15a60101038482aac098203c50428833540c7f06b5031f8297a14970dd10f428292c1f3a1f9d0e128309411aa082d0780875540cd60ad3008081c2406ae027304134292e08820f2105258697414ba1a9d012e82a7404aa1c8d053780d5c0fed0a6f8384829bc3c82022103a982a2c099d07f78139817640fee007b0d8680e4c3f2a055f03a9822fc105e016283fbc01ec361a07f70fca8157c117e082f066541fde3e32097106798364c0fee052904758239c0e4204230e948063c09650a4b8d8082c0414960f5503aa81b8435c20ae10e2e8317408ba081506d780d5c0ffd0daf8384829bc3c82022103a982a2c1b5d07ff822081ffc192a055f024d81d4c117e082f0fb6812540442021b02da835c410160d1e83ffc7c641e420721013981ffc0bee06b500df8102c02d6055500438147a0fff0a0706b8825c4124e069b024a81ffc3ad20e5500b58007a14970f2105808292c0fce0abf042e87a641d32004d034c83274165a01f3038480d5c3a82023f0d4c8157c0ea608bf04178744404420dc9010d87904014206070e7c807ba047f1f19003d8135412e2072101398176410a2078d02d2808fc0a5208eb04738108c0886018f0181408fe1e2a0c51065c831bc371a1bc90f2c808fc0da20bc702c0806041dc205eb04f1804640a4e04d685e3c11040e421d8104a4879243a42024905e3810b4044e071f067b8179e0a4e07dd03b08179a047f0721011f8104c19c50abf855f81c2414de1e41011081d4c134e0a8b023d87f441156052a855fc2afc06af0c3101ab42afe06ae05d9022083c84157e0d5902ac82854042a04150192800543fca0fe5020d826940ea60d86820dc7c6417fe041b02a2825640fa209fb02058248a157f0f21058082afc121a010d0306832fc03320b1b04cfc267c04190b1b8d8081a6c1b620da906b88102c381a0c0d04cc82c6c0ebd0cbf83a9832fa157f1b01058082afc364a1d01064382b44093608bf0453820ba190f07210f8c8321c1c62069b06d8836a41ae2040b0481820c400620b670294823ac0846018f028086ec412620bb1000987c240b021d8100f881a2c089d0c878390807c4190e05010dd8804ac10621bc90018801ec16ce05a50227c1ad412e2044f01ed8239c177d0c8781138249c1ae2040b04818321c031d0abf855f80cbc3e32003e8197c0cbc00f60aa7800c81454105e0d71055382e7a157f06b504a987c64105e0abf05cd4254e12a606c303d1872640d360abf86b882afa14970441039086c0405ea0859002c879d4014a1f9907cc81e6402ee07090525822fc02d60bb68525c3a9406ae0c31007b8292a089f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bb102a98110c175609d306f1824dc0d36048b06394110e0d3604230221810bc14b200670e94830fa03f7000f00fd822fc353101fb8f8c8117c1195015b878a8056c09aa01550260807ca02b706b500ad86a640b4a01550505807cc03f6054b037781c840d360cb90628804fc18de041303308144c371a05270dee80464026e070b0f088177c391201090439879041a2202d9041487704138600f30de48179a0ddf0721034d810b43762055303778035c3e2a039f03988181c3c820c010f448182410e6052f069b4152e0d360c51009f8001413a6054b033080bda0a970721034d8152a03f7069b0f42807ec3c821c0107b487a240c120221074481fcc18a2013f03308217c05ee096683f9c11040e42069b0628804fc000a07f3021686ec40aa606ef0e4480e7c3c120731029980e9c023107f383d4803040cc207f300038136c0a361f4080fdc1a6c3b8201dd0628804fc19720c6f033086e3404a201fa80adc7c640582015a814fc0a7c1415058f8f988282a02b70a0b00ad82cfa02af0545052580b0402ae1f99046a8163a02af015707ce8309410a20ad28525c1a6c1496017b07ce87e74384a0c25046a820b43aaa00ab0080405ee02f61f99042882f2a0b1f085100f94292e007e055505258235417950d47834d83e743f3a1c25061282354105a1d550055c02ac15a5017b8428811ec02aa017685e5c055403e500f3806087df401e506ab820e82cea08f7047b07ae81d7406ba05ed0daa8035402aa069b035582c74179606e28355c7c640d360bcb0355411ee08f61f19016081f9c15a6017b06a286f441a8d0ad3834d87e74043a1c2504168755415a5047b834d811ec1f3a1f9d010e87094105a1d5502c78040208f7015503f3811ec14361dad0fca8279c1796081a850dc1c840d360a1b06d182eb4135a0b5502e34368e1b460c3685e5c7cc40ea50da386d181d4a14371ead050d411ee361a1f55023d400fe0d6a0c2f803181304185e0a4b001f87264020201d90f5682c7412020bca8525c08e43d4a0c250525430be05820977011c86d74195a1ea50612830bc3b190977834d825dc1f3a071d0fce80874384a07c504168755417d509778100803040d3609770e1c830e4083a00390df687f641baa07d904b1c6f6412c5003f8f8c800fa149701550545400fe060e07bb02aa83634007d07bb806081a6c0f760f9d00ea81c743f3a021d0e12820b43aaa066a8183c1eb401ea0f75067a80554060d07bb810081eec1faa01be83ddc2cec037f015500df400fe0e42069b02aa82c541caa1b15056c8335412ea01590106803c402aa003e834dc6c041602005d075a81c9406021b2505928740438aa0895062a8095408aa032505ec87c041e02070107c2874941a4a1d0d02928195402aa0f31034d81eea0c87015f032141a6e17ae1c4102d941eee155200c10ea081eec0a8a069b06b88292c02b60a6b017186bc40de209030e00833e41c02000b029487904014206010211803f43b820d9905008272435221ddd01f5816fc0bbe00bd06ee874a40ffa0f1101e986fc437fa1aa883ddc1c841c6204f10fe88292c3e62029f0568825c40f76090302948108c026202010ea08253c38020cf9070087904014206010da4803f41b320a0104e486a443bba097f05a481fc4157a0ea90e94800041e22007707a886aa2129f094f01008344406221e41005081d643d120bdd0eee825fc080207f1055e8375c087e00770d544253e0182094f03ee816fc0bbe1f3d0fbe82d7c3c8202d9041483aa413860f210390832e408be0abb028082744090e055b01ed804ac05a60031041886f24179203b10368813ec1902082b059082ff412b6046b02c08334415490b5f8ea083004106a0cc505dc83be416be0339022f82aec13a20487017c80f6c3ee201b5001883aa40eb61d3884a7c08043b821f210f2080284180207590f4482f743bba097f020081fc4157a0511053c8000400ee094e83ddc274c0f760201039080f9c3c820c0103ac87a240e2e052902138272c03ba08cb0eee87c843b42050100508168437620bdd04d0804ac1062048b04e880f6c00621bc904bf810040fe21d6d0288819bc14f20077000041c5e0e2e0f2900028277c046e029701af80e8a137f09bf020382eb4135a091b05a3834d41b95091b839087c6411e21f6506a287d5409e206c28203c3c840e420407047887d9405de0e010de081804178203c1048d87504192e05410fc286de40c5e078a8203c2d1c1a6a040684dfc110436020b9501ca81e743bea05ad06ca83dd4032a004504df4372e080e0bad0036826b41e8a0dcb06a24101e080e1c010de08790417821dc101e08167c066a069282cfc167c3f0a0b93002b42d1e168e05cb019a8011436f206e30d7c42d1e175a05ad0faa81b8c3d5905cb822086c040b960b9501ca81e743bea0d9507ba80654137d05cb879081c840b960415007a87394134a0b47007882dcc1b47054505358368a0b9705cb067a8303a0b97072102e5803c41be6099905b14172e0e420199050d800640d8605ca83a9c018c0ea5059f82cf82f5e09820bd683a9c08040ea60fd503ea83d740eba1b5d05ae80d740bda0c550dea86d541a460d1105a887904178202210da881a4c01aa0721023f82c7401e200cf06f941a4e0b3e01dc83a9c03043a8207530d2282914048a0541022283d14066a02d50422801143f0a0f850dc282e14070a0b9306b881a4c38821b7905b5815143fa2067a85b5c06e414d60b6a8349c6be40e4200f10349806e40d3e1b790157837ca0d3f0555034f8311a0d2705450452819ea0ea7020100608282c0d9a02390e1c830e400721bed0fec837541fb207d90dec82f6412c703d904b14282e141604f501ba872b401ea1ea503e283dd419ea1f0101aa81d4c181f0c0f048041d4e0936075303494282e04020a4b01ea82eb43b5a0cad06d6816b4135a045505aa8282c1a8a0dcb0f8c81c8409e2063f038487f4412ee1f54831fc18fc1b1d0dcb839087ab41f620b628505c1c840a8a0a0b06e587ab21417) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x79500038274c05ed0453839086c040d3604528003c1c843602069b000380a743c2201c1009b86da40bbe001103f481fba1bd7069b06f5411ee0a8a047a82e7c173c02bd014780a380d740fb20f7503ba8011402aa065503f34051e01821d41034d8051c348a0a4501228350437aa01550798819540ea61f3104df4051e028e0155032a83cc4007e09630071411ee10a2047a84b1c08040182069b0366870e41872041d0df687f641baa0af504b14038e0ea61f31007181c74043a07c504008055c19a900e3807181b8c00c604068371c1a6c36aa0b15006a81d4c0dc60a568203c101c06aa03068203c101c16aa0a0a8071c2eb40eba00f50fba8055c02b1014780a381d743fb21c250fba8205401c50147839086c04160204f100a381b8435c20c5d0daa82d5407b203550eaa8355402aa0f31032a81d4c13ee1f3103848123c053e0c9500af81dea028f015500a382bd41e620655059d4051e028e066b003182e7a0cd7066b0798819540ea61f650f9881b0c07890b9f832a8282c08da0f3103a987cc40d8605cf006a82c74173e0a8a8505c3cc4141501478e7a817b4105a00e380aa83cc401c5066b834d81c74043a07c50400819aa173f070905cf419ae0cd60100801fc0904007d00e3832a8282e14161f31018340a7e0caa029e8203c1a6c0caa07e705058055c3e620e550203416ce08821b01017a808e410b20059071286d741cea0cad005287a94184a0f990dcc86a94093a05b30e968038c028e03c105e086f040caa02ef03a9416ce3e3205b3035a8279c0e420683019686ec40d36065503a9805dc3e620709007541a0e0caa0177038481a0c14961d8c8341c15140d36068300b9837441d4a000f022f81a1a01d71f8100c081dc43a2a038101a48160409c2088105c0826040242014905b0817c41ee2089d023283454370206490d248055c12e200eb0ec68176c3f4202d30760801040d36005e82d9c7c94048205b28361c1a6c0d6a06e303614057e02be097700df86c34092a0999010f406fe048201be84bbc135412ee024103214173e058205cf0501803520b9f05cf0faa8280e04820a0280afc2654048207e682e7c173c02be04d5024d4173e09360977826a809041795049b832a8126c361a049501834126e0936097703b68173a1677041d06ea82cea060f069b018342e7e1e42069b0f8c82e7c175a0c1503ae87f6401ea1c250fba8195402ae00c7066680c1e137e0a0a85cfc2e7c09ea0b5d06d683f6411aa08f5032a8055c17950b9f834d81b8c173e0d71032a80c1c15ea080105eb82502060f069b00aa81d4c060e06ab06a380354098207ba85cfc1a6c02aa065503a98018c060e06ab05cf8351e1a8e09be85cfc1a6c0bda00d505cf800fa037f04c100df4031e1e42069b006342f2e1e4207210580821743d320e99002681a64393a0c9d02ca87e341ffa078d027882f2c0e12015b06b880554120e0b3f0d4c4056e0e42069b00ad814a402aa01f30260813540b1e01fb0216822fc3532) (ReplayFast.packedGroup 3 0xabc3cc40caa015700a3813d416ba0dad07ec87e6411aa08f5042282f2a02af0147027a82d741b5a0fd9047a8211402ad014780a381a9405aa01550798816ca028f044107908051c34ba1a9d07ae821543dba0055054e876b4007203750fce83b74088a1c8d0eae81b7402aa0f31032a81d4c3e62047b0d86830bc069605ce823dc1ad408f60d8d0390813c43fa2029f0fca82d0c1bd60f0d0211832e40e421b01034d81c8c1b260de3022f81e543762051700e0833ec35020a190db482aec05390cfb8d8082c040d360cfa86f1c1c8436020319034d8378c119609d303ca8122c10c50deb834d814a41bd60a4d065c8198418a20cf306c9834ac08a6)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x200000000200000000000000001000101022402209000020000000008020000, 0x200000000200000000000000001000101021402209000020000000008020000, 0x4000000]
private def outputSlots : List Nat := [1673, 171, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 109, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h109, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 108, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h108, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 13)) (b13 : f 13 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [26] := by
    by_contra hno
    have : (pos 13).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 26).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 26/2=13 by decide, show 26%2=0 by decide] at ek; simp [b13] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 13) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b13 : CertH5.Sinz.extAssign p w 13 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, true, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b13


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)

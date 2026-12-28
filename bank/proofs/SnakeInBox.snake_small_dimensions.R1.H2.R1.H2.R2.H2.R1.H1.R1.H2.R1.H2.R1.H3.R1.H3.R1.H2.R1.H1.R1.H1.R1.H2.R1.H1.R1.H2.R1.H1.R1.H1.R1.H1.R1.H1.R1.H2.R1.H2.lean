import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(26,false,false),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(26,false,false),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118208171532423)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 31337759285257) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 1433647) (leaf 61027123585067))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333810761)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672078421) (leaf 64327403610133)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)) (.fork (leaf 134705007239381) (.fork (leaf 134704738771141) (leaf 119311307415701)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 48934106488855))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 6778806339) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 130307497500845) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 62129856946257) (.fork (leaf 70926084202601) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 70926084186217) (leaf 62129722695729))) (.fork (leaf 70926084186193) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4260111)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4342047) (.fork (leaf 4325665) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4522391) (.fork (leaf 4571543) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4587991) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))) (.fork (leaf 109411004637315) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 103915996881045)) (.fork (leaf 106115288703145) (.fork (leaf 17248559289) (leaf 55531042021381)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 48933166964805))) (.fork (leaf 130305886822541) (.fork (leaf 121510330671253) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 142057860602721072089448598)) (.fork (leaf 123709622493385) (.fork (leaf 141302345441489) (leaf 128108474425541)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 131407143526599) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 62129722695761) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4506027))) (.fork (leaf 4473287) (.fork (leaf 4506059) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 136349643374616)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 136351119769646))) (.fork (leaf 136351522422836) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 5 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1abc0abd015e872f032f4097b045e005e87cf41e780e7b86cf02cf4067a1d3c0d3d029ec1278027a1e3d071e031ef0d1e051e808f43878187a043d820f000f43fba0fdc07ddc37b817ba03dd0eee06eec0bb813ba01dd0f6e076ef81b706b7415ba02dc1cdd066ec09b811ba00dd0fae07aee075c1b5d05ae80d7075760d5c055d04ae80570797783970197434ba0a5c025d0e2ec18b808ba085d002e0fcee0f9c079d0dce82e700e761d9c0d9d02ce826700677e1e9c0e9d034e86a702a74053b0e4e064e812741138013b87c703c740e3a1b1c0b1d80c7074741a3a051c091de011c1e1d070e818706874143b010e0e0e830740838103b800707fb41fda07ec1bed82fb00fb43bda0dec05edf04f600f687bb41dd80dda1aed82bb00bb439da0cec04edc11d801da1f6d07b603b6c36d816da036d0eb606b6f02b604b6805b43cd81cda066d869b029b404da1c6c0c6dc08d810da006d0fd607d6c0f58375a0bad01d60ed6fe0dac05ad04d6806b07ab41d5b03560d5682ab40558395b832b012b4115a00ac1f2d0796c0e58365a0b2d01960e96f06960296824b402583c5a0e2d818b068b4145a022c1c2dc1858085a082d00160fe6c1f980f9a1bcd05e601e6f8773037340b9a09cc01cd0f66c1d980d9a1acd05660166e1ccc0ccd02668233003361f4c0f4d03a686d302d3780d3075341a9a054c094d00a6c3c981c9a064d0d260526e024c1c4d0626811302136004c1f8d07c681e306e37e0b8c038d0ec6836301634131b00c60f4683a340d18351b82a300a34391a0c8c048d8223002343e1a0f0c070de1b0c0b0d01868743034340a1b04860086878341c180c1b868302834041a1c0c0c0d810302034001a1ff40ff5f03fa0dfa82fd407e83bea0df5817d027d403ea1ef40ef5c0de835ea0af5017a0e7ac19e809ea08f5007a0fbaf07ba03ba86dd416e806ea1d75835d015d412ea01741e75c1ce80cea1a75053a013ac38e818ea0475043a003aff0fda07da81ed43768176a03b5876d036d40b6a09b401b5c3d681d6a06b50d5a055a80ad61cb40cb5025a822d002d787cd03cd40e6a1b340b35019ac3a681a6a0535049a009ae1e340e35031a868d028d602341c35061a810d020d7c00683faa0fd503ea0dea82f5603d41dd506ea81750275700ea0f6a83b540da835ab056a016a8735419a809abc11a801aa1f5507aa03aa86d560b5403550eaa83550155704aa00aa879541ca80cab0d2a052a8095438a818abf022a042a801543f281f2a079586e502e54072a1d940d95c0b28132a01950f4a074ac0d28352a0a95014a0e4af064a024a8225401283e2a0f1581c506c54162a03141d15c1a280a2a0915008a0f0ac1c280c2a1a15050a010af870503054082a081400150ff2c1fc80fca1be505f201f2e1de40de502f28279007961ee40ee5037286b902b9780b90739419ca04e408e50072c3ec81eca07650db205b2e03641d6506b281590259601641e650732819906997f053201328719418c808ca0865801907e941f4a07a41ba5c1748074a1da506d202d2c1348034a1ea507520352f0d52055280a943948194a04a58229002943e4a0f240725c3648164a03250e920692c0a48124a01250f120712f818906894144a02241c250612c0848104a00250fe207e2e07c41bc505e280f1077160dc405c504e2807107b1783b101b14358a0ac402c50e62c1988098a08c500620fa2e0f4407450da282d100d161d440d4502a2825100517e1e440e450322869102914048b0e220622811141088008b87e103e140f0a1b840b8580e1076141b0a05840985e01841e85074281a106a14150b01420e42832140908110b802107c141e0a07041b0582c100c143a0a0d040505f04820082878141c080c0a1a05828100814380a0c040405c1008000a1ff907fc03fcc37f017f203f90efc06fcf02fc04fc807e43df01df206f986be02be405f21cf80cf9c09f011f200f90fbc07bcc0ef036f20b7901bc0ebcff835e015e412f201781e79073cc0cf034f20a79013c0e3ce0c780479043c801e07ee41f7303dc0ddc82ee407703b73c1b700b7209b900dc0f5c83ae606b81ab9055c80ae072e7065c025c822e401703e73079c039c86ce416700673e1d380d39029c824e004e43c73071c031c868e414700473870e030e408720838003987f603f640fb21bd80bd9e03d81dd906ec81760276403b30f6c076c81b6435b015b380b60736419b204d808d9803607d641eb207581b59f82d600d643ab20d58055904acc02b03cb20e59032c0d2ce0a5802590e2c831601166085800590fcc83e601e6786e602e6407321d980d9902ccc133003321e99074c034ce1a980a99014c87260326604980899004c87c603c67c0e3036320b19018c0e8c8346605180919008c878603867030c0d0c8286404303833060c020c8206400303fd3c1fd00fd21be905f401f4877a60de805e904f4807a07ba70774037486ba415d005d30e740674813a411d001d3f87da03da40ed21b680b6901b4c3ad01ad2056904b400b4e1e680e690334869a029a404d30e340634811a410d000d3c3f501f5207a90dd405d480ea61da80da902d4826a006a70f54075481aa43550155301540e54832a409501153e00a81f29079481ca06ca4165301940e94834a40a501253804a078a41c5206281a29828a008a438520c280429e082800290fe483f201f24379305e401e4877241b900b938272007243d920ec806c986b202b2405921cc80cc9f81320232401921f480f4903a4c3690169203490ea406a4e0548094900a487920392606481a490524809207127831201124109200481f8907c4c0f1037120b8901c40ec4e0d88058904c4806207a260e8806890d4482a200a27c3910191204890444004487c260f0807090d8482c200c270e84068481424121002130f0407048182434101413c041038120c0902040404800261ff00ff103f886fc02fc701f80ef8837c40be013e300f80f7883bc40de035e3fc15e005e21cf106780278823c600f01f7107b881dc06dc705b801b8875c41ae00ae20971805c079c41ce206701a71e0a7002710e38831c011c410e300380fd883ec40f60376382ec00ec43b620db005b1826c006c43d620eb006b1f0d58055880ac43960196204b1822c002c43e620f300731c3660166203310e980698c0a60126201310f180718f03180d18828c4046038620c31810c020c400621fd00fd1c0fa037a20bd101e80ee8c1ba00ba209d100e80f68fc1da00da21ad105680168873460cd004d10468803407d4707a803a886d4416a006a30ea806a88154412a002a3c3ca01ca206510d280528809461c500c5102288214001470fc807c881e443720172301c80ec8836440b201323e01901e91074881a406a44152301480e488324409201123802407c441e2207101b1182c400c443a220d100511e091001110f0883840184434230508010887044182008238204000443fc20fe007e186f802f8407c21de00de1fc0bc013c201e10f70077081b861ae00ae1017087380338702700470803843ec01ec303b00db082d8406c03ac3c1ac00ac2096100b00f308398606601a610530809807187063002308218400c03f4307d003d086e8417400743e1da00da102d08268006843d430750035086a8415400543872803284094208a000a187c803c840e421b200b21e03201d21069081480248402430f1007108188434401443808807084184204200821800807f041f8207c01bc1f82f000f043b820dc005c104e0c03803d820ec103600d60e0ac002c10e6083300130608c000c10fa083d001d0786d002d0406821d400d4102a0c128002821e4107200320e1a400a41012087100310604400841002087e003e07c0f0037020b8101c00ec0836060580098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc591b804a52619b6167910a4c302c14553e4986008292418761efb1d24c25042f2208289924c5e742e6522498414826942f292c49848587baa68930c490569878944401284985e288782609323890400481261002083d0569824ac3d3616bd13908770c471326710b7c4f626107a0ad30f618270c3ec539898fc6831343be931898ecc82ce2431321d104be4fa262b3a08289744c8e442dc536898b5c887441986097c9544c5cec19cd328985ce8b54245130c01054b87a5c14760d3b0bdd824ec2c6220898428825027e131fdd153085cca6e13174304be49c262fba3b098bae820a2561308290b9982fec117615969684c28ec152d350985698336c496139098b3c87d8c4482162a9084cb8242dc53e098ad987f4a5c1322b10f2d4d82618e617329304c312419ca0cdb04ed8302c2e1617ab04a58e02248132bb10b184e02615921e65048a4c026125209149004c2e2c64613ff1848a8342c18d537f184008c1842d013bf18f1d82aea57e30c3b049d828ec1a7617670f4b8d3024be33f310fe94e7c62c1608da94f8c582c3f3531f1847e859e243e31fff041b82d342e6d36f18b268308c75e308f51ec885b8a65e3160b0b7548bc6149a3e311ec8823d269e309a3067c493c615a61ea31390899843fa520f186058596a7ee30c0b17b8c312c6c6137719b18876224ee31e590f104edc6180233e1069d824ec128208510b1885eec18f60a3b0b9d82a5c19ce3de09738c302c171536719270821ea4ce30ca1067c4e9c6107a16bd13908220c19f13c718672825943d461f630b2d8356c18160d0b0625831ac6c62091493d8c329415913bb18526855d257630a3b0bdd4cec668221fba91d8c31943fb13db1855287f4a5b63091506358342c1ab63e3094d8c20a4128215fb069d824ea5d630c49052585b2c15921eb1062c4cac62c163cb09158c582c69613cb18f2d8f8c259631f5d05ee4d2c62c5608789258c788c3fa538b1863482452516309b11858c5a0419e20ac89f98c302c19b52f318b4085bc44e6316b105644ecc62c160ada9598c56243b1209b10564833c43b6216809298c2a9419c939318528820a25263160b048d4c4c61216095b1f18c268c149a0ae29b18c312419ca09e90f7482b22646309b10ec4488c610021e6105b085a0268631ea30fe9490c618920ce505698312c19b60ac90fe9827a4194a09650ac48cf46122a1f8b0485821aa5ba3084b068582daa4ba309410fd0877e253a30c0b040585a0243a30c3d0b5c8260c2e7136d1864e87ca24da30d350fba4eb4618020c3d0b6985e8c2c42170d0bfe87ecc2af20b229468c30f4106a0d590b86827f42d7137518b5e8302c3d353b5184b287f4a56a30ad50b5e4cd46181615aa91a8c582c14353d5185e5834e25aa30c7b184885cec3b3a2951867387f7262a30ba10fc4485461a7615fb04144b9461a760cfa9b28c5684146126518b6987bec17f60a3b045d82b1c2ece15970bca87f742fba1d9d12084814614920ce91c0885e543b3a09c70fee822ec15cd23918fba8f64612b6090b06b54d64612820cd118c84e6462d7a0c230b714c6462dc20a3090c8c242c12b53e919c20820a25d230a490b69857ec2d8e08e70f4b8cf84105217dd067487d742f2a2891843985cca61230a490b6985eec18f60a3b0b9d87bec152e0ce7041485ccc3eba17dc9a88c7dd41a72176b0b8585f2a62230d3b043d484462eca17329f08cb7841a7633e09b08c3004187a1e5506aa8577c173a1fdd1b3082c3268231e3b0b934904619e617329c08c29242da61f5d067485ccc2f2a0a97051d82b1a77c30d3b04734af863eba173299f0c239c3d2e3de1960087f725bc30c3d04f387c5c12fa1f530b418334a43c30c01061e822642eae0a770be785cbc3d1e1f0506088e6042e7224e1869d8221a71c30c4906728245418d20a889fb0c3124165217290ad949d8610021ea10b508351266c30ce5063287b142e892d618b7082f84128125618bcc87bf272c308d505064a58619ca0ad315a08dc842dc52e6195a087f4a6cc326a10b93499862b36090b0b6d4a986152e0a3b0bb348986180217671aa0828ec13c21fe115504a1863e6617329830c20f415a6080b19d08cc826f43083d05698312c6c4233a1860587b0c1386348096d0c30f413fa1dfd06694e68612ca0cf894d0cad04654131a184008d00418913ea18ffa877d25d431df50ec64da863eb20d389350c78ec3ecd3aa18f1d8791a55430c3b04a04ca86107a0ad31c508270c4e4237410fe94e28619ca083d05698238c15c61ec31b90c27cc3fa52721841e82b4c138627c09990c3394107a0ad304058782c16160c0b048585c2c2cb616db05cd8c0826c430ce5041e82b4c1896164b04a58302c1216170b0b2d8566c13b6302195a087f4c13e63741057189f06154616bc9de0c31243ffe165f056448f06173a08289ee0c29242fd20c190414497063df615fb051d834ec162e09e71760c930419a536c186248c30415a53ac18fbd833ec14760d3b054b8239c69832c010bee49306187a08c305a1825f261830bd305644830618920ad3046487f4a6e830ce504f98208c2dc52b41867287bcc3d460ae29ea0c25c412812d418605827aa6a830c3d0bb38239c14760d3b061d85b9c19f6088704be8212416862f81055c489062c161e5a9e20c302c2cb6344184918238a488317510b404e10614761efa9420c5af4608316811020c2e6c2e160b0a97c0c3004187a163904c18250467030c210b5c48e061846080c9ec0c2aa43fb92d818ba182ae26b030941040487e2273031e9716008c60610f615fb04738ba062c620a31052485f743fba08e90f54820a279030c0b05754b20614760c3a9a40c596c11c524818672822942d8a09149840c79c4128120818672825943d461ef89b80c33943c460aa50b3c4ac0618020a49061e8796412b2097d0b738279c3bce0a3b069d822ec2f7615fb0f9d828c45403082906688250244030ce50f0287ee2580330010b694d0062d020ac90f058242c2c9530018ef985fcc2e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3de58524830ec12760a3b069d82b1c67c221e584d485e527dcb36e50bca4bb963ff615a89b72cab94121126e58b15889042dc52ae5852485b4c135217a51672ce0a43bb934e58b6882ba249cb0a49043d857ec6b5130e58b68820a241cb0ad3069a855d43cd60d6b06058242c19b6095b0fe985a8c15c53565854b87a5c2b2e0a3b069d822ec2f76093b05fd8999618020a490518858c415a216d11d244b19618020a310b1882e842f8209409832c33943d4639a09fd2c59442c612fa5863d8aa243fb927a5860087e24109217f1184048e962e66099d0eee4b6964cc216bc9ad2c20f410160b0b060585c2c3cd6165b05cd855d42dc60cfd0b5e4aa962da616c7047385e5410e60bdc9a52c30e4157124a5869a88492714b0a3904be4a29610a21f0d19d8858c27e4b169316f04bc9614922e91069d833ec3f12176905b48f4962fba17950573822ec138d39258f6385cec18f531258bb485f72424b15751898835aa5c4b0c3d057a87a0c2be93a258524830ec12760a3b069d87dec2ece15fb04248e7e43fb930258fc8858c2404b084917288cf825f8b1fc10b9c4df1614920c3b049d828ec1a7617bb0afd858c418a2082892e2c29242da6093b15f8834ec16ba15fb0f4b8cf84649208289562c20042ec22ff89162cc3646db13cc592608bf22598b1f7b067d85bec14760d3b045d85b9c152e08e7064b89ae24e8b0923053c4ed16104e0a270b13828ec1a76173b0b7382a5c11ce0897135c4c516125615ab0fad833e4168a0d450f51857c42f253245867282bc414ca0d449622c300414920c3d041487bec2bf60a3b069d829ec2c8e093b04a0822642d3225e905228324c16e135858f11821e24b0b0801040585a043db21ef11bbc4fa1612162e858b6d8f3a26d0b0a2f05618ea1618020c3d044c83264145e0cb9060e892162e0e08870643828ec1a76173b054b8239c67c2089714fc4ac1613460ce29982c20f4120617d89e82c20042d0217d905058582c1395290584058782c16160c0b048585c2c2cb616db05cd8f3a47321220584e18238a780b0c3d0f9d8c7e411761f4306a18779c12f92005865185af27ff3160b0ed54bfe612c216809bfcc2a94122927f9840085a0419c233f984058302c15153df9841e82b4c2bc60be305a24e7e61552082894fccbf242fb931f9861d824ec57e20a3b069d82c5c3d2e2fc919f04cbe610020ce50f7882bc42d0231a10405827a45d7130f98b058242c3b560cab1dbc4dde63e5615ab1dbcc22141a892b79841482d74649123798f6c85a027af30ce505698202c3c160c0b048585eac2cb6164b0b6d8d8c479d238b89d3cc56ac44f20c0b0bd5489e618920ce50569876ac1756160b04858292c15b60b2b1b188f3a4122a0ca5055282b243fa60d5110404b6e6161616809adcc2c1418dd25b9905c82002737309f10f7882c7a637309e910dcc7a6c75b22eb98605880226d731ea10b4049ae6187a0c1d0fee85f745f923cb986a187d0c12f934b98b0e879c4109138b9848a87d8c154a3430905cc202c40921680979cc2004107a08d91b5085af463121680919ccf0e45ce22a38969cc200415a61fff04f882c242d0216d50bba826b46c7317cd0416832cc2d392a398ac4876242de23e689e1cc312419ca083d05698312c19b60bdb05648d8c479d216f10f32856243f16090b04358256c122a0aa50fe9879743d460d730fb18264c5db30a230b5e4db66107a0c431a0c4eb6618921e9b0acd8302c12160b8b0b258a96249b30b9b0b5e4e366446228d990208f66261b3170b05cd4836615a61e9b0acd8302c1216165b0b6d8ad04496229609eacc20f415a61ec304e18338a72b31db10b6a8a5a262b31795056387b1c1476173b1f24831ec2c612a5985648c9666c6216f10ac44f16642d21588962cc59a43b5934598400823d43eea27990b6a822d460813f99867e8340c2d7937998b6a85a024f33083d047a87dd415aa1f350b5e4f666107a0a43042185af24b330c490f4d8566c17360c0b048585c2c1716164b058582b246c6222310b7885a225933174b04b44d26613461fae924cc5c4c18e5389986008bc64128224c10f2c85ae25e330c01061e8226419321738958cc7d5471d208f51e8ccf3a47e621e6a9a8cc83c4189525198b99825f43d2e0d3b04f34846615ba1ddc9f0cc5b4c1876093b051d834ec3b2e1e971b04488662b3a1edd160cc23343cd934198b2185af248330c0b0b058336c3cb63ce90b714ffa61a761e9697f4c7a3c14e2084912f48ea8411f533e98b0e83074189d3de984958336c41021fd292f4c3004187a08990b4c8311243d30a490b69820a411d21f5d0fe885ccc3b3a1e509174c33542d013ce9867282b4c3de637209274c302c17b538e98b268248c3eaa3af09074c597412d13f69851d85c1a5ed324b10fb14dda615a617bb0b838eea256d32d6905244cda6136216f105644f5a63c0a0ce496b4c20a413f61e3b0edd87b4252d308f516e88762242d30d0b04254f9a613e21db118d04d9a6183a30a89334c200418920a4d1f188de8460c2095b1b1882b244462090b0fc5835ac3b121f750b5889ea62e6a16809dd4c28c42c620ab90b5c825442d2234c89ad4c20a42da20a309cd4c29243f761f670518823a417b92ea984d887a226d530c49066d8276c1816170b06a58252c1592363104d887ca271530add05ee4a2a614a20b0c9854ce60415ea0d3b05134bca6158e1ec704e3828ec2e7608bb0f7d831ec15ce2e809a94c29242d9216d10518831ec6122173b1e644b8a62da61efb05fd828ec11760ac70bb38565c2f2a17dd0ad28e0a616ba17329414c248c2dc530298526834d453920ae297e4c5b4c19a608d305d98af262ee6173299e4c7ca4159123c986058242c19b6095b0fe98788c2dc529c98b2d8302c3ed609eb17504bb262da60a310574831ec3eba173b0b998f3263d8e15a50bca4d3263d32175910408dc043fa530c98672829442bbe1e050491859343eaa16e304ad8242c1ad62d49869a855d26a93084917288e6027293) (ReplayFast.packedGroup 6 0x15750b4687c84141a0b410b404c6f618920ce505328319415921eb91d5ec764414f12abd862485ea411a122bd98c08f2f65ca21f88965ec328c2d463b3c925ec200415c6165b06058202c13d616810690876324e7b096905644ecf67c7a1fd2959ec20f411ea3f990fba4f4f62d7a08a30fe94d4f61816090b0f4d8336c12b63bdc909ec328c15c53e3d841e8336c2db60c0b04858596c2b363990911ec2924187a17a30fae823a45d2a09b9138a4c0f62d7a08a305714ff7618020a7b0b838ce043ee13bdd85718af76107a0ad30b518328c3fa637410b5e4977615b216bc9ceec292461ba08290f7d82fec147608bb0bb38565c3fba3cdd0bee48b762d560b849e6ec8c742da52cdd861e8ed742da524dd852482c5c66ba3e90986ec300412760cfb0fc4821242fe23d409daec5f8c3fc61f5299aec29243e2e0c97069d822ec11ce16fb0bee85da43f11215d86008ba441a761e7b067d8221c13ce08490fb8830846f392c5d8fa98234c2bfa16929c2ecee742c5d285d8400820f418aa2b9d04ef4be766fda1fd29bcec93042d71279d9ec082122773b0d3515cec33943eaa391d0aba827cc1ad6219117f64e6762da608330bce8e2a2433b1f531f4ec34ec3e2d2e9d8524830f410fa0c7d05a787fcc2c3a3181069d824ec19f61f8904248b194523a17bb063d828ec2e761efb06738c4941051231d84ce82cb42e6617730fa9494762c3a21e09c8ec34d46039291d8524822a445a9211d8b698d5944222206c9b0ec29242da617bb063d828ec2e761efb054b87b1c452a08289c0ec5e841281281d852e87f4a603b36ed107248076147617bb16324bfb641ca37ed8b1185b8a4fdb0a491aa487e2419522c651ef6c5b4c18f630910b9d821cc52a129ed84008268c494a30290b6a891026ddb3d190aba49bb618761efb15004abb618020c3d0bdd821ec14760d3b061d85b9c110e0ab90b5c8596414b2097d0b1c8250276db36710b184adb644621f550eba48db641e20cda9eb6cdd442cb52d6d8400831242cf20879068887ae262db0a4915d68769449ca0d3b049d888542f761fbb1848828ec3c7617ed0f7d8299c1052085d1658481b6482a179518ac87b1c15a2173b196a4aeb67b5a23f50bf68bf327b5b09a51272834ec1276088704f387c5c6d5a30910bf68c2b26d5b0a3105688e262755b0c491b18876242b1209b1056485bc47aaa0b7f0abf8f3a2615b0c010524830f42da617bb0fdd828ec3c761efb060385a1c170e09270b938299c105209b905fa85b443eba1ff90efc8bb2417ba158305b987e8410ba097d04a082144106a08930b86827f42ea52fcd860082924187a16d313a6826a42d520ca905ee858c42ee608f30bdd87eec10f60a3b0f1d834ec1876168705c385b9c157616170f8b826e43ff20ad104a0893042ea616930ffe8200c3c41274d927287e941a760d4705a3824ec14761e3b0f7d87eec4cc9294d861e85b4c2f4608331c468be341a2a087305ee82b742da239a90518878ec2f761e87051d826e4170e1fe7138a4be36482a0add16c682f72771b176716408e0d2671b096719468f6363c76163a96c6c30046faa179d0ece87bec147616bb0bdd85c1c158e0a310b188bed42f29328d8f338259c14761e3b0bdd827ec4cc9388d85d2890546f8a3835110a85eec14761efb0f338df547151330d9cc08bca45e6a0d3b049d8221c2d4e1da704f38c832421b1fdd1e6285f725c1b0a490b6985ccc2eca300d0bca4c836149216d3175a8b9d42e6617650bca8e7d4601b23f50fb38339c3c76173b05a3831ec3f4a16a90b1848fd614921fdd0bee826a43eba3eb49cfac300414920c3d0b698d4a4134a0829184887bec13f62e290b18828ec3c760ccd0b5d8319c2ece17870fee85f7411e62375042e8945419320a9905fc48dd618020c3d0f4e879442b0217c1041087f04115a0a9310c44b9d6180216d313da8bc64706a1fdd04398df542f3a17950f7d828ec2d7617bb0518858c45f6b15f917e2879424f6b0a490ece87f742ece0ce7051d85cec3df60c7b0518858c42da2393090dac5a4c3ea53eb59c9a820a25d6b3cb5178c8e0d4442a1fdd0bdd8e1046fa93cb58b6985ccc2eca17950ed28c2445e322214905ac34ec110e2f18979ac2a5c2b2e0a3b045d85eec2ece0bfb17404f4d62dc60ae30611880124a6b15f104624e4d63df61fa5051d8351a426b2e5505db4f8d610020c49058885c442df13a358b838bc62546b1e23053c821e417323f6105c84d0d62ca20a510fd24e0d62ece0ce7051d85cec3df60c7b13324df56149216d30bce821cc482a082891eac5e945b293dd58b5187f4a5bab087b1272829442c6139d58f8e856ca53ab0c0b10ea4c7562cb2097c90eac2a2c2cb63e3106704db5610020c49049882cc42b0932d5863d828c245ab0aa917d2858c259ab09510f7c4d3567bd20ad2926ac20f415a624f10f7c834ac2c16099b056d85af413261fd295aac20f43d3617990b5e4f55618920ce505d48e2c24aab25150fdd8b5443c760b9d05288bb925cab08010624824c41a621e88952ac7d34105932558511831e244ab08850ba24f15617960b38962ac5f743fba175d15bc4e1563c0a0ae2942acee54100130558b6982a5c3f2e201497cac97142eba2bf093cac27043b113b958b5887ca416821d8891cac24542e4a0ce496cac5e7418e5359586248312c2b56324505644c656158e2c811f4acb58418012e958b6985b1c3d2e2fe50bca4aa562c16162b1ac248a562e661f650bca4b25614920ac704e3828ec11761efb057389c227e2b3e9105634bc56105237158ed489ec24e2b1ff90efc8560c3b45331585248994410520b6510288f4924a2b3e1506004e4562f560914948ac31ac1a160d5a908ac248c42113e158518858c415a22088930ac83c415c53a15861e8221c13ce3688910ac3004146230251a0ac2b441281241585b285b442f2a392505184805615e617329ff2c582c2f152fe585d285cca6fcb0c010ff08278412812be58b2d85b8a67cb1e9711f2cc92467c1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3b045d8585c192e21b49d95c33ec3c2e1f1704248abcc3ea52d2b852485b4c47963bcb041487bec13f60bfb051d878ec11761f7b0bb38285c162e157b0acb821243f121f530fc2824242f6616930b9982cb416ba1ddc9de5c2924195234f3042448f2e2f2a20b50b634b72e149216d306b485da45d9617b304398c90c3ea52ecb8bd189d2c1a761e7b067d87c5c10921f530fc287dc4165a1ddd0bb3828ec170e1fe7182a877e41745274b8b6985e8c3f0e0c170f4b8215c3bf2173305d182bca72970c01061e85b4c12760cfb0f0b87c5c73460941042487d4c3d7a17b315594b12e149216c7047385e5419d21ddc9825c5b4c2d8e1e97114a4be2e187a2b8b0fa987af42d252b8b85248e68c4e660d3b042482aa444e5258b8672835945e15298b8b6985ccc152e2ef30b4b4ba2e14920b170f8b8325c14760d3b045d830ec3df61e67047385bec10921f8905548fc2e686621189785c25741ae5370b8b098e7524e170c01042487e24686622b31a8582e842ff1350b860087e841211390b8571835cc621724e90b2d4842e149208490fc287d4c162e0a3b061d87bec4f4a08289e05c300414921ff10404820a43df615fb051d834ec3ef6093b1a5c8250277e70a490fc487dec14761efb055382e9c105208cd0bae835b263e7175d06b6858b43bb92ef3851d878ec2ece0967108c4abce2ce216929979c7e2463860d6c9e79c9e9414e208289a79c2bec49e7173b06438bc6251e71733054b828ec74693f7384d28bfa25ee70d5904a04ddce18020a490610831c442a23a1491b9c7fc473f21ddc96b9c34ec12762c6492b9c300414921fa10bf8820a415520ca91139834ec110e09e71939c9304157122738b6985b1c11ce1e970bca890443bb928738bdd8abb440e70a3b0b73893025f670c01061e8e94c11a61f530afe82d0c498226330b738250414760a1715594c6ce10021761047a85704167136b384248d0cc3f113ab385a18234a556709710f3885a4a45670c010524820a412120c710abd8f634128130b392608234a41670ba10bf8820a46e6708a90be849cce187a1f7b0b7d828ec117616e7064b8868a6a6716d30ff885d743f121ddd0b7d82ecc11760c970fa9498ce187a0c3b0f9d828ec11760b170ef38868a68670c010524820245ca52833867982b72606728610fe9480ce149216d3042487e2412e20c71041482da42ed217950eee8d74e10e6085c92e9c30f418761f3b051d822ec162e1de71e5c8234a4da71d930ac98de4a55a70b4d1cc04cb4e129a3fa49169c7c5c73460d4304694d34e19ca0c650f7c4e34e149217650bca832a410521ff10b688237415d13b53860082924152e1e970acb828ec1a7608bb0fbd824ec17f608490fc48b94e12821ff10638820a274a70c01058b8225c192e0a3b0b9d822ec187616e7064385bec1282379d0610821226f27083d056985af475261e9b0b39898527b270ce50ef8829946ef12593862483394114a24810b098791414ca15850fd882b227527083d0b5e85e4c73e2099a9e49c21243f1216711249c7fc4105138938400831243ffe0931069882cc42e621f49043b8303c2c1e0d0f0447858043c920d491d91857dc183a17c50ff9820f44d460ae30b2d8256c1816090b0ad5827ac3c360a9b0f4d87d6c19b61f8b0b5e8280c5ac625e305db8ce0c5bc62bc291f1c2d347bc70d3b18c04b78e19ca1ec50ebb4978e169a29e29cf1ce70c19c929e39e028bb8c2f5a38e30ffb4bb8e126a0ab50ffb83004768a2cc5057a87e2410920a211271c2024128138e39da28b3146ec61f890b3682b0c13e9376385248e68c598a0d3b04248cf8415522e9096b1c20f415a61fff0f4985c0c3e06246305a68ae8c5f461fd306ae87ccc2f1a095105188d524523a30909231c2edc67063a4305a68ae8c10a62fa38ed68317473463be10bee4ae8e2da60a731cd1834ec3d2e33e119248ba4273470c3d04f387c5c4347097d0469857f43ea536a3851d85b9a4d4720a30b718b28c107a20051a3e82b4a5947083d065185af43d360c0b060d8848a4147083d0b2d8bc8e18161e9b100249c8e10c209409d91c20f43fe626230b5e87a6c2b360c0b04858596c2db6317d0b714848e15a616b3045987f326c4716a31e814988e140617c51e2185b8c2cb61e5b04ad8302c2c16090b0fb5827ac3c360cdb04c5858ac1ad60ca31f614af0e2e8a1d7699e1c324c1ae21f5304248325c117616fa9ce1c33142dca1f4498e1c2e9c43870a3b0fbd4fb0e187a364305fb877d417220d4d17a18c6041a76088704f387c5c12fa28c3861e8de744982080306694bd0e15a609ed0ffb87cd455061fd30ec682544146217bb043d828ec1a7637010b738221c3d32379c9b21c2cd43eaa15749d21c33943d8a0d449921c7c5c77c21ddc9e21c2b4c45060ca305718596c3cb60c0b0b05856ac19b60a1b064d85d6c4b061fd299c1c33942dca09e5109a4b60e190e173b044b4960e19ca1d770b328564c2e8a16c504898248c3ffe169d0fe64aa0e3e6a09930bd648a0e15a616b304598328c15c633030f2d4a20e1816165b109e4820e166a15749f81c29cc3fa52f038b718ebc412b608e1048585a2a6607160b050d87f327a0716230fe94b40e2db61fd29a81c2004107a307d173e82b8c11ea1f750b2d85cd4181616810f4d87b542d7922038400855d4118224bc9a01c299415912403840082cd41946307d0571855d42cb608c10605892f43ed63ea099fec336c2db60c0b0485879ac2cb6159b14fecacf415c531fd86248339464aa16790f5c82f9415ca0ca50f5182b2412ba0d73069a87d4418a6096904a28d35241fb1ead0fa64fdf610161e0b06058242c2cb62e850b714cdf63cd60d6b183e8302c12161e9b066d8256c57b9317d857182b4c3c463dd4973ec202c64fa1e0a933ec801411c53a7d859a85af254fb1ed513d44c9f61816090b0b2d85b6c7779347d8acd891f6121616db1eea4a1f6166a1f74983ec79ac1ad60c0b04858336c12b63bbd9e7482b8a577b080106118235411c6) (ReplayFast.packedGroup 6 0xac89a1bcbdcc12f92437861e8796412b23d16981bc292449ba2e91069d824ec19f608490fc48e77445ae3ceb12eb89e9442b925d7852485b4c10521efb04fd828ec3c76176704b385f7414da1773056e48b5e2f2a2f251f8a4b35e14920b69126bca15c105138d7867287bcc2bca1e151e748885c19b6089d0ec88302c1a961f2891abc268c68813d5786248596c3cb60c0b0b058312c169633c890abc328c166a178c972bc5b8c15c6162311cd4e95e692e1794952bc25e42f293257859085c8411893c5786a68ba44457a354916a88b5ca50af201d0f7d4c15e14920b4d15698d524457a0d3b049d833ec58ca27ed0bdd8bc947d2135978b698217459c9399786008292410521efb04fd828ec3c760a7b0abd87dc43d020908914bc319c2ece2096964bc588c2b653497941985b4a492f0b790fd24e25e16ca223d0bca8825e3bba3f179ae985b4a5e2f261504f54dc5e47360ae2938bc2b4c3fa60cdb14418f8f2462f3ff106ad4f45e5c8e097c968bc29242d923ee6928bc2924195209a90b548ff9a422f0c3d04fe85ff42d71361785cc85a024c2f0b8d0ec6834d41ab932178fbc82392442f0c49056987f4c15b609db0b0585c2c3e96094b139e4ff9e109208fb067d878ec1a761ffb04738ab942b513de78b2e834d4131935e7852485b4c135217a515e48777243cf17130b994fb9e14923e0706548e36a4dcf1fbf1d73c25342c612ae785698248c2dc6165b0f2d8302c2c160cdb0eed8dc2c3fa520e78b8d8d4f43e352f67962e830f26ecf0c0106a685f44146a1e810f6848d9e15a62c5b0ec982e4c767925678b9987ccc58b529678fb985cca62cf3b9b05694859e2c0a0b6e9f33c2a5c76a60a3b040487dec3f112a67851c8b60264cf29f10f2d4899e1002083d05698315414aa169f051f834fc7baa098c9fd3c3004162e0c97051d822ec187616fb1ac048e9e18020c3b055382e9c128208cd040482db2634f16e704f38779c14760d3b045d87dec2bf61f3b1b5948a9e118a3ff9056d4b29e107a0ad30ad58336c17b608c50fe982c0c1ae52f2796e38c91a6e4f2905041e49c9e180209411d298881a664f1f6d042f48c9e18762ef30b1d4b49e3eda157e9a93c20042dc63f7d04ad8ab142d02090b04cc8f1526c4f308705298eaca744f0c71042485bec11760c9710134b09e1802080905d08931c7a8e179d15634809e18e208490fbd82bec1476173b0b738321c66b523c785898a62a7b8f0a5d1c854b71e44c20b431723877742e760b67056e4871e18761f3b051d822ec2e0e0b171c034ab1e2da62b3b0b99859c4152e21c304244931e2da60a71042487dec11f60a3b0f1d8211c152e1e47064285ccc2e2616449ea3c5f442f760c7b051d85cec3cce0ce7108c4851e3cba16a306b94b91e18020b3b0643825042c720ab89923c30f412fa29db0b7387b9c13ce1de70bce828ec3c760d3b045d87dec2ece09670afd87cec10923f0b0fc44b61e66a216aa9ac3c30f43d7a308714ed8344c2f3a3687174587d4a6d0f3cbb16d0831cc7c321d9705cb828ec3c761efb048b823ec657608489843c29242da6083315c587dcc2ee617950b638271c1a7608bb067d82b9c4a0f0849055487772520f0d3b1883c221c13ce3bba9f03ca01c5c0f17951b03c2b1c2d8e3a07851d834ec2dce27ba9103c30ec3e760a3b045d85c1c700f1de719ad4a01e18020a491c6d831c414e20aa90b38822a453f616e70ef3828ec117617bb0fbd87cec71f529fb8b698fcec106623bb18bd8c3ea6df70c01058b87c5c192e0a3b069d822ec1876087b0b7d8e3ee128231510be84c3ee498208d3058b8225c192e0a3b0b9d822ec1876097b0f7d8321c2df61f891a198d42c1571317b86008794c78f60941061d858ec14761e3b0fbd855ec5d353c7b93dd834ec10f62fbb0fc482bec2df6173b045d8ed6a5f7739db06004deee57760ad293ddc221c77771f1719ad4aeee3c16247d173e48eee187a097d06898ef6c79762da106398f8643b2e0b97051d878ec3df60917047d8caee3f12343304a94f2ee18020b17064b828ec11760c3b048b85bec69b53f3b909d8acea5e7708d3044b85cec190e0ab8959dc30f42da6173314ed82a5c3d2e1ebd051d834ec142e3f24909dc3004187a16d30fb98ef6c3d7a3b2b069d821ec2fa22fdb0fc482e8412820c3b051d8285c162e21b497edc5bec72b608bb064b4ef6e180239a31399898cc1a761f8904a0821ec73b70ba10be84a76e180216d30b9982a5c2d2e1e97051d878ec1a761f7b068b824ec734634db8fc48938c12a538db84248a36e3ef60afb0b7d828ec2e7608bb0b738ed6e190e0c9719adc30f4498228c3046982ae41706097c9cadc5b4c3ee630b298adca7f42dc5215b8b718283465e21e5a9b2dc2f541281265b843d8761c2d8e17d10ebc827e42f292c5b862482b4c47360ae30b2d8302c18960cdb05ed82b244b161fd29dcdc2b8c721625f10b2d48e6e597a0ad29ecdc330c6e112d9b8b6987dec18ce1767058b821243bba2eab0fa94ba6e12121f889b4dc302c45b9269b861e85b4c4936167d06198b37449ba335d17454926e18020a49061e8d46c2d922e911792834ec1a2a3ceb067d832642b0217bd16e587e226a3716d31d128edac79d637ab177585e5458361f7b067d8eb0414760d3b067982a5c47c92c1b8524830f42da60849053882aa42ce21fdd19f085d9c1a760a3b0ebd8785c3e2e39a30f7d82e1c3e8e08d317c582a0c4e16083304724bbae149216c704e3834ec11760cfb057389e7279d70c0118358ba4449ba0d3b0f3d833ec72960849108587a0473ba1f709db5c300414920c3d0b6982e043b7a2fab1835820a45d2224dd0f7d82fec1a761f53051d822ec3af60cfb0bd985d9c2b2e1f890b9985f7416ba09089835c2924195209a910124beae4d5637ab852485b4c10522e91126e87bec4ca20d3b0fa9828ec19f60c670bb3821243fba2eab85d982cb410b926ab9fb988aac2f3a20b519f048aae14923b2b069d889cc1552159d0424823ec2df6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b04df8c604108e1e47056a83534190a0c7f06228308c3d321efcaec0cf02c77e56d8186249dc0419c975818624833942da61fff0f19824cc3bfe177f3b8087d3c3fe62cdd3f40c2c5c192e0a3b045d830ec3df616fb1b5951a063ffe5901254087fcc3cbd4a81867285b4c3ffe1ff305f987dfc12fe17331f3382a5c3d2e099704a7828ec1a76173b1b18884fc2e0e09e7048a9f4046f3a24c1121b85fbaee033631109f82454fa02088513d89ac0612ba2f0b05788564c12d20b5117d75f40618920ce50f9282b2412ba2f0b05788cfbc2b26207eac80c29242da641013d00824941a4a2e06a080c29242da61fff048e834743efe1ddd0bb38e81c11cd7a01931f8dafcb802213f151f8263c66be2ac51c5b8313ab8030801060082924107a20ff197f8593c131e2e1f10e3820a43b52175d05b28cdbc2da20ae904788302412820d410b408c7fc48de26d30b5e87764673d39ff943987e442fa131ff840082b4c110a329f1bbc89d843ce60ca10bc64cbfe19ca3631127f8245259ff266f05b28ba5249ff0c490524833945c3e2f14907fc312418520ac904ae8bc2c3d2615931369855f442fe36310578881fc12d2377905a885f6242ff16d304c7891bc2b1e347f0b738279c14760d3b058b87a5c4a3d347f861e825f449820a39179d4c1fe2e760c86903fc200419ca363105788245412d20b510b408bebc10b215b10b4282a2416c208c10f5a87bf4131a0c230efa4dafe18920a49067282b4c3ffe094f1b1882454427e393f0f398564c4da62e1f1a9f820a418520ac90578825a416a217d912378dde25a7f28730be84d4fe1892371506724e4fe18920ce512c589ec2427f083d169b8b8fe1a72335f12ee498fe1a122d171a1f4a8fe107a26d30b5e8962c15b2339e9a1fcaf7c7fbe26d317ef8962c150a329e9fefc55f465bd2fdf841e89b4c2d7a258b1caf4af7e2da61fff04bf8c69c7cce28db126085ccc3f1208091b6f8e94c1a260cd29b6fc30f4634e391f0f29825f265bf2d5f0f498292478ae2b5f146d8927c3f1216e70f73828ec3c762d9b04b38ed7e2ed20adc95afcc69c493d335f8400834e4631231b696afcea7c4b16246f194f4e57e10020a0319cf877642d020d4114ed8b17c51b62727042487e242fe2319e962fc30f4634e3fa704be8344c5d81305f841e8de7c2d7a09d919cf4de7e107a0a3d15aa8c7c41709339f840082314190616a105f84d67e189620ef06058308c57c9319f8524820a4732e25c1059688f1a4d3f1d931d4fc5a8c7b8d2a9f92c58ca7e10020885173782d1415420bf0924fc3004187a24c104be8234c112e3a530b9d87a045c8d3b1f8b6987bec17f60a3b045d82c5c2b2e251f90f387d4a723f31a704048930474a608d29f0fc34ec4cdd2e1f8f7d857ec4c3f0a3b069d8a7ba543f08010624820f418aa0a55057b85a8c15c6165b06058312c13d60ac904ae826324fdf08011d778312257df3eef04244cfbe107a1e9b0b5e8564c594d35ef84428b9ba4bdf1fcb0b158b5b253df1707058b887be13ce335a9f77cf3cc14912eef85248c3742ce208289d77c2c443e221e370b51829745e2e0b8c9a77c20f412ba2f0b0fa885c0c2f1920ef841e8312c2c960c0b04858596c2b36303c99b7c5b4c180e0a07051d878ec158e17670b4b85e5451221ddc9f37c5b44131d2e6f8672859942e89266f852485b4c2bf608e70f4b820a464921ddc9a37c28ec162d246f86728288c2f3217251084481be19ca1e051dd74bebe3d9615ab0bec83512775f2daf1ed787fcc475f332f12d74f6be4c1e0ce496d7c7fcc665e39ae92d7c7c14712539af975789abc455e3ce910578e24a5d5f15f705a68c7da4d5f1f05168b8f15c3eaa0bf69157c20f419b616db06058242c3cd6159b1d3e855d2415f083d0682859dc41b216bd13908c1f44105332f841e828f42afa09391ffb8d13c529e374f11278a33c176e0d4d0f8282fdc18463e3d046a85b8c2cb61e5b04ad8302c2c16090b0f65856ac14361f8b06b58ce0c2aea0d350ffb8a41c2da60cc70b638239c3d2e17cd041687c743c26171d1060825dc3bba0a730bae875dc2e663a430ad285f64642e17949467c342415aa2f4f06118bc0a5e9f0d4d05fb4dd3e14c221f704ad8242c3f160d6b1d0782edc3c2215f7056a823d2529f0ce5060a8f3a472ee0cdb06848302c15161e6b1e278893e169a15f69e27c2b5411c208f49a27ce23c5f1e0d3b04438279c3e2e3f8f8f828cd6a5f1f15fb047387a5c67c217dd0b8e8d7dc17ee0c2304ea85f3418362419050d4c63e18020c3d049d8221c144e09e704be8b8942e8609f50eda85e0c12821621065c4e23e18020a611387857dc102215e11e02825024e1f210f1bf2824ec57e20d3b0afd87a5c67c235f7056a82fdc776e36f09087c3394176e3a0f11078983e182a39769d07c33942d12081504c44883e17161f8b04258302c12160d0b0f4d8256c16d6315a9ffbc213477ee16110526857da77ef0a4d0afb8b7dc1a763df785138e9da5bef1f0515694d7de14922fb70b694e7de3e0a2d171e2b4c7de3c2224f690fbc2b8c2dc63741061182fdc3c9a15f719fe85a8c41813cf7841485fc4128134f78eda8250249ef0a4916628ed1474ee08490fc4834ec2bf608e719f085f741552176904144f5de136a15b504be87f541281397786728785479d20cdb1738884d25cef17dd05ce8ec224cef0d3b1d3bc279c3e2e28b6993bc29242da616e704f3828ec1a7617670afd87a5c67c217dd17dbc2e743b3a2be104144eede79d20cdb0fe28302c183617cd041685c7410263e1094dbc788c14f131b7866c85a02436f0ad30be9822dc121e3d891a8c8d8c2556f0c011e0288ade3dc217e104a04b2de64622a389a5bc5a042db216bc9c5bc2d34661928b7861e8f4dc45a60cd304fa857d43b061ffd04be4acde17620c0b05c587a227a6f3cb9061e4b4de1002166106b085a02726f37bb0b118fdf2626f080105cd886e42e16166106b08b6e2746f097d068985cca646f0c490ecf857dc106e) (ReplayFast.packedGroup 6 0x91505328247a89e30ad30b698c41c1a761e971eb485ccc3e661fd321b08336abee316d323688c41c10ca0d3b0f4b8f5a42e661f3311cd9f9c296e30ad304e98574c3ba60a730f699b6c4b762084d32b8887c48ae1657185a687b7a8ae30b4d06a6830bc2bee08bf0b6f85a8ccda254713f38df24419ca16d31b038871c620e0d3b0f4b8f5a42e660ae3162d8356c3d260d0b063582454e1c21f530b8985c9413dd54718fc18d81c438e3107069d899bc18ba4071191b8f5a49f61407185258582c2fb647b106b953ec612ba47b106b990d8417b547b18f499c38411a55bb1bc30834ec1276726129d8c3004187a1e5504aa8d9a43dbd6db18600830f4ada21f950f2a825541aaa0b5505eb85bdc3f9e17810ade9dac4109a164d1b08829442bbd76b1867285b4c2f465b31366898b44523a2f35043285ccc2f3a1fdd0fb3878ec15da1ffb0b9382f9c172e15a91454831442bbe1723278887d543c0a23d5124c8204c3dde0bb10b9282454a62230c920488f662b6630c490672835342bbe16a32788968c410863d9904cd8566c2c16090b046d85f6c2c960ac906b2825744b166491058b87c5c14760d3b04bd82e9c3cce266f056e832b494620c52ad18d7b447ad24c30a518c282416da1e9320f0835cc446217db0b058282a98630c49056982b8c5cfa2c5b1acf8596c3cb6095b06ad888c43ce60ac906058582c12160d0b0ec585d2c3d961fcb0f95856ac2cd61f6b04f587a6c10b61f5b05ed858ac3f361f8b05e5831acc3a272510fa88d3bc12d2178d062982ab46a0561d18f5c8787c46ce6e20af68c339415a61ee504b98b16aada37cd13368c21948da316d31b0385e542f4a1733054b8987c3d2d62d1b2689b3442f297cd1a0688a41cf0c16cd1852485b4c2f4a09a91f84593462da60ac704e3828ec11760a97057385ccc2f3a1fdca068c21348ea20b170f8b828ec1a760c3b0b639c3828ea3080106249a9442e021f01058887c441a9a0a370b5197944c9220c5d1f0f98382aaa3083d0b2d8796c1816160b04f587a6c2dd61d8d059a905462d7a0c231cb057946c1c20d3b133783174171a09eb06058596c12461762b528d614415ee40e0b928c312419ca0ad30b028ad046f422c5b0b2d82b243ce60c0b057887d44593158518400831242da609391b03983841a760cc706b387a5c2f2e266f0b99831742f4a17953ac88220412620d31059885cc42c020d010b519924415da206ebac8d72442d461ecf067299244f9220add06569864418166090b0c8c20041892083d04058312c3eb60bdb111882b241ae60c530b8182bb472b21f750b4082dac19e23c58be48d324419c95c91847287de4ae214c91850a8d8c46a320ae2b248c7e0c7b3208d304cd87a4c2c1617db06b95424672b21680b048c596c70a9409185cd8eb642e166f118585888c29e230ce5050a9ec42ae230add065685a8caa217b119b188592c6b3e090b0acd8f662a62317ab0fd58302c2c1617eb050d8a9529a230c01062896382aa230801041e9e8441a320b190f8c8d654181616ab0b2d9d84419a623d50fc187f0c2ec57611840985c4c159e0bb10ec25e84619ca4c11050a8d8c41896164b06058242c2cb6159b1ecc82b8a9823083d27f0888c410160a0b05858302c2c16170b0b2d85f6c17360d731ecc8564c5db21762a7f0c339483c21e930469878143f062e7d05718596c3cb6095b06ad8302c2c16090b06858312c2e961ecb0fe5859ac3ed609eb05ed87e6c3f160c6b0f5c883fa83c30d7337708b9c417b56ee18400831241ae617db0fed820ec2c16090b0b858282c149608ab05d58232c15920af104b48231415122e6f0650822142b621680ac70c996c2fa20a591a0a5c386162e20732ab058386110e21eea070c33943bae1e05062483534543e09df0b5187e0c6c0e21c72ab08234c3d267d6106059b58286c30c0b3eb0c596cbac3092306715b58618960bdb12c582b22aac30c01061e85b4c162e0897051d85cec3e8e16e7054b8321c2e660ab90b5c85e942f2a08e53330c30e414723436bd30c20b4b4c31d891ff28286a94c30af10ac45c9862da62f29179a85ccc2f3a17a50fee85e542ece3835051d87d1c11c9786199f285b4ab0c30c49067285a8ca5421e8f0f629b284ad4237bb134f82b8c2cb61e5b04ad8356c1816160b04858342c1896174b0f65859ac3ed609eb0f4d82f6c3f361f8b05e5831ac15923631109f8245412ba2f0b05788564c12d20b510fa885f64fa023778ab50c2934145e084d0626878bc173a0a5117d28eb9aa5430d091fb985b3ce14268a13650c7e0cc14217db0b058266c7b320a2f05a68ea12d1436721188582b8ae143084d2850ca4746a9160a18fc19dc843d260d73062e882d44cdd77218469893cc112d6721862482b8c2cb61e5b06058582c18961f9b05648bc2c3d2626d3134d82d341a9a0a2f0f178235418461e1312b05a486149217a30afd87e1c182e08290ed182d9417f16e2186008312419ca0c3d0fff9b5043caa0b550acf87f7c187e093f0f9f87604177a0a6f05ef87fccee02080106248213cad820d3b0f3d833ec3b4e1f890424823c43fe241c105429570418520ac904ae8cfbc3c26291d05a6835343dbe15df046a8308c3dfa08590b4082d442e6a178caae0c29242da608290fb882fec117615970b99947061626099d0b965070614922a9f0f7787a4c14e23b1f041455b06149216d30bd1857ec130e08e7060b87a5c3b46173332608aa7c3dde1e930ad28d4cc498e0828b260c3124c18209b9123789b4c4b160ac906149e902c1830a49167f82e9418ba175d18b3820a44da6179d19f08ab4c18a20d4d0f6f8996c2bbe08d50f4c9f50618461e130f7e5b5062da61fff3ac091a041a660b3304ff875fcdb020b4f0ff98312419ca7c41312082b243e4a091505148ba741a9a2745063f5e906149215fb0fc3820a416ca16d10ffc589065e16246f13695f10614921fef154f87a4c4da633c32ec085b24134a0a711745821243ea608d30fbd823ec19f608130561828ec3c76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a39841e823d42aea2ac51b938340c5cf962399eb4820f45cae165b0f2d8302c2c1609eb0f4d85bace0324150ac1cc300414920c110b0e949a45c3e3607146d8871c5a2e1f89069d820a42cce08e70bf89c362b7b317ed1260959a297b3083d0569879ac1ad6307d06058242c3d360cdb04ad85b8c184616231e9e5e7662e6a69d8acecc7d545a9169d9859a8a10293b3172311ea5c766187a1efb0afd828ec1a76170704f3893046f3a0ab90b2c8e2928db30d3b049d8221c13ce094112608d292a5b32d17124987e2285b30c0105249b9642eca17950ed2820a42da2223d057485f4473fe097912e85c36640660940a86cc200418920ce50fff85c043e020911068882c442e221f1106648315c1aae1ed705eb834dc2e6e0cb704db82d243c0a7258a6acc93049cd17559852485944186216d105fa820a43b4a0b9d0ad487f743e1a0b0d0691834b42c696e59852485b4c2e662e9505d282d949a220828ad2cc2d742eca165305795c96619ca083d0f0c95264973216f30f7985f9479d20cdb056d85b6c2f8a0c0b0b058242c145615eb0b4d8566c3e0a679906a692064146e47190b5e59e663ffe4ae9041b8985c10c60a78a5ccdba642eda4399060e820da8733083d0569827b43c6e27ef069a980643fa6301d066d85b6c15aa499986058242c2cb6159b100282b8afd331725062c57a6650e63fa4b74cc5f14d5314e998ad5876ac1816160b0b2d8266c15b63bdcb54cc7fcc3e0a3107069d8e604c3d20a2327f457266187a318f06618300c2be9549985309f864f6323e95049d834ec3d2e2c010be28fa543e7608bb0ef38930463f20d4d30f4828dc8e330c2327f45ec66107a16f31e748336c15b616db0be28302c2c16090b0575857ac2b363e950b0887cec106e08bb0ef38930463f20d4d240c90544146d7e198bb69486479d20cdb0b6d8307413da0c0b0485820dc3c6e1e6b0acd89e62a433441905698307413da0837056a8ebc467fa082313f787f4a8833083d060e827b4e7d16819b00c87f4a903321f1380cc328c166a1d8cb00cc3394154a29b70f1189b92dfd32eef042453fa61a9a21f1051b8e58411aa0aeb10ad9afa618160cdb1e745cfa6106e1e372af482b8c194616bd0f4d8302c3cd626d0aaf4c20f42cb6095b06058242c3d360d6b0b5e87cd43ee961e9841e8353443e20a3723748588c2dc6165b1791955428dd3239b2aa88dc5ab5d30d3b049d923a295d30c1d3974caadc768a267718c050ba6107a4ce9068182c0c6a214ce9841e82b8c60fa095b0fba8242c11063d50b474cd7dc2fb948e9860082b843bc20940b074c7dd411ea1d890ac4827049ed316a10b405dda618920ce5041e82b4c2d7a08a30581834e43b960bcb06058242c19b6086b0fe983094144a0914aab4c5b8c15c60a2313905e5a610021e9b05cd8302c2e161dcb0f3582c2c1a721f7518d98dae29cd308d33b34d69a419a556698469909a419a54669849182032f4d316711e7b569a6187a16d30b298794c746d5269849d8df94620d4269861e85b4c3e260b1304be8294c2e65546998fc991a67d2a6c08a234c20041892083d375483464163217190f8c8255c3f6e09af059e858bc159e0923043c828ac2c561e2b18838302c2c16090b069d8312c3c361f5b1aca87eac135608e70f4b82b243f261e8504c28777455ca3d550f6683174125e0ced05d65baa610020c4925949c4a419020931069882cc42e62090f0f87858041a02097705fb8248cc1523d990f4d8c41c18160d3b0b2d8239c3d2e0ce31af38268cba9160a98b71881bc3cb60ced0b0587fdc3d56165305ae8db543bba081310ce8239a96530801062487c041a221711045b87adc146e0923053c828ac2c560c0b0b0587a6c3cb63d990b715c4a61002083d3a148315414aa16551883834ec10f608e70f4b85f443bba2ae504a8831743bbe158d06768587c3bd615f104858346c3b597429841e82b4cc79241c90af18778c620e0d3b047387a5c3bba2ae5062e82dfc19da0d350ad68786c12360c0b0b0582e2c14160a4b11188c9646d8163c98624820f415a609c30ae18f564620e165b069d8302c11ce1e970625827ac55ca0ac91ef3855fa83930c49067293324d5923d991bd08d8c4159226090f3288c5c53416ac98624833943d36159b06058242c2f56164b1b188e022999316d310e38c41c1a76087b04c387e1c11ce1e970be8826e43bba35e715728254411e65d4925a4879bc12de3937069a8248c19da7048a5a4c300415a20bf904a085d641a826648aea4c2b4c3f063d99046987a6c2b360b17044b8302c12160a3b0b9d828ac105616db0b738321c3d721fd31bce87a646b096649841e97124177e30290676834d4194640910b5e8d69414467048ae24c2004124639370b71888c42d02165b1cdc85cd41816088b04d05c12644622e88a824c33942da67ff10419930243b3e1ebf0617857dc106e16df0adf87814d812084d06a6822fcba1254891c9b8b81c10020c490672820f4164a09a504f78248c2dc6165b0f2d8356c1816160b06858312c3f9609eb0f4d858ac18d636310564824543cca1e69053487ae45ada246f05cc85af42d020ca30b5a85e32a9130c01052487e0c6c0e17950b548871c620e0d3b05dd821ec11ce1e970be88d79c11a60b17044b828ec2e7616e706438de74157217a104a087b441ab2347eae84c3004149216d30432834542eca1f730b378268c94121f83046982c5c3e2e0897051d834ec2e7615bb043d889cc190e1ea90be887b442f420ab8a504c33944e2e7c9105718356c1a160c6b1bfc5b026520e3980a604c2d34a811740995828b5b2a8130a491da28e9dc1a7616c706b38239c67c217dd04d482d7474ad7ff1add88213419ca083d056985b4c43e20b4d06a68767c3d7e0c2f0afb822fc2dbe15bf2fb887e0c89e20ca30f319ebc42d7a1f7d05be8d81c438e31073870834ec19a61e970b9987ccc2e261fd304f78336c2e4a0bb11b4d5ebc619ca0ad30f4d8566c1816090b0bd58592c2db632371b1887f4c4a62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6f216c85d941372179505529e904185209a504d485aa42c3e16ef0b62911a2d82b1e5b0f918338ae82b16d3047387a5c474944159cc0834ecb02b0a27280a5a056456e0c00a40ac762466d21588a80ad7264742960158529825f2802b0ae31b1185b8abfcb0a9d0ad95bf962c461f1d04065df962bc2081104a059f9618160a5aa3f2c31645ad97be58ed2820a2b7cb0ad30b718a87c7a0573e5bc308ba42a7cb17670473828ec1a761efb067d9f6129bcb2d37069c98794167165e5966e88f8c3e2d79e585a68ba72b3cb083d0491856644cf971e585a692ba2a3cb0b4d397458796100215890ec482a843d821680a772c200419ca083d36728215418aa169f047a879ac18160cdb1e748781415a67f6517445b396beca15cf30725d39666a20b8aaa72c7bec2bf60bfb051d834ec11760b1704f38565cb7b160e586728781456317f659b118c1f2becb1fff2cb28583c2cbe6b64abb2c5e8c152e3565051d8229c2e996b65867287814c80973658faa919a2a6cb0bcd11a8825aa86cb1e8d0b469f7e2bacb1f1d0609856ca9acb083d059a8f5b45cad6565867285f9452923ce8acb2c312415a60939261282094184a0a250b128789413ae1777047b82f3c3d3e0d5f046f85d243ba61e190f828f5a4b94a0ce5041e85f14a34a0c111f4a82e3c18761f3b051d822ec2e0e1de70faa8930411ea1e6b04b5835ac1816160b048587a6c2c56095b39d28305415c636f110025ce9619ca083d3ad285af419460ae30f0a8e564824975a5861e855f41846097d04718d26414721f390f4c821e2a34b0ce53a52914e43cd60d6b05b58302c12160d0b04058256c10962829060a878542b1208011cac85a043de20c1eae52c29842f8a54a53a52dd514171d54a58672888c43cc20b6104058282c16160c0b0b0585c2c3cd6165b0ac5834ac3b5608db05cd8a0a4182a5d250fbc90c942aea3a7106118d26411c54325846a89c8468815d25841e82344b24a08d50b5e8328cccf21ff50471564962aea0b351e82834d42f260b45060f504961002083d0fff914e43cd60b6b06058342c101609eb054d87a6c109616810b5e8562413e208a106ae8855ad84b53051f4a5309610020c490672927143c620931069882cc42e620a57043b87ddc2dee0c0f06878223c2c020d0132e2834247b5e1e190f8287814421e4bd905308e24c11aa15750ff985f14475e09ed069a87fdacb8b0bb70b0c82f143e0a0c113aa252716870a0ce53b228585479d25139066d82b6c2db6223106058582c12161e6b05758596c2bd6159b0400820f4577a16bd059a8328c2aea08e3066a87fd4f70a0d21380c563162fda6c08b462c29242da61e330ff98587459ba0b170b8b87c5c192e0a3b0f1d834ec11760c3b0f7d859ec14ce16c7047385bec406608491b7d8fbbc11521f70baa2c7fcc2c3a52691b038b87c438e41853c025251618020a49042082244192216b70edb87fcc2c3a6484bb22c200419ca083d056995e143eaa1e05049192f642dc615750b2d8796c3e420c0b0b059ee141896174b0fe587a6c3eb60cdb05ed858ac16821f411b8087f4c166a31fd0b5e53e1618026661061e55e1619ca22310f02944e2f70b080104708cfe42d014b858bd1877e43ff20a390ed150e167ad27904bec2c7fb4dfd15d85968485eeadb0b1f55047a879ac16d60c0b06858202c1896084b338252616149216d30492834942f294185852485b4c123a0d1d059b85cbc3fbe0cff0b7f877742ece08e7051d834ec18763e95188350a162b1268850ec45721618020a490fc48212440667a68b242c5f4462223106bc42c297413260d72b442c200418921eb10ad88c2c2c10b0c11146d85e22fe0b0a6f04c7830449e0b526910e38b87c88096705a682856228e0b08293d82c2d9444795b058b2982d743cd94b058f9185a8c87f15305849d8ffa4cff1430584008312413e22f30b682c9cc42d014d058400831243b1209b11cac8c2c2f20b0801041e944e4b40a3ce9066d85b6c1816090b0f358566c11ea1f75046a833542d7a0cb50b40568161002083d25ec823d43eea08d5066a85a04196a16bd0f4d8302c2cb62828b202ccdf48a7144059b039e0161a761667047390012900b080106118e58415821efca002c3004149237e5219c8b45c3f1220331e7b59fe618761f3b051d822ec162e1de72dec5cfe6162e1de726ac58fe69e726678a1fcd696460657df98672820f41a9a64f9060a8585479d20cdb056d85b6c1816160b0485879ac15d6165b0af58782c2b3670190b5e9abe4de72733915de85fdc9d716af98400831243c620931069882cc42e621601068082fdc72ee1fc536bc593e68f720801062483394caf21e310498834c4166217310b008340417ee7d7906059f4e411aa5b790f0292f62b6f308f50aba829841a6a1ff70be2827b440dd7d7986728596cacf16d798608881bc2bda59d90ffb595e6107a0ad3233c9f4e41816165b1eb485b8c15c60ca30b5185af42b36090b0b6d892c2acf31e05172b599e6ce72083ca33cc3394b0f264790611823543c0a080119be93ce46de27539379c855d4168217351781591e62fee3d6919be9bae2b0f30801067282b143fca337d279c9bce4e6720b410b4085cd42aea08d50bfb9f6e28f73623905fb85fdc7ad2337d375c82b14bb726f393edcd60e4149d5db9841e82b4cfa720c0b0b2d82b8c7c620ca30b5185af42b36090b041585b6c3d726818bf5cd3ce4558a7338b75cd5ae49d730a4f05e2960e2ad730c49041e82b4cde727d39060582e2c2f56165b0b7182b8c194616a30b5e8566c1736090b0b858592c2db60b0b1b1887f4c44621d890ac487acc7aaa09b105645bce6ae724f399bdd8208c7ef9573991189cce2ce730a0b05858582c2e1615eb05cd934e2e6730801047a8a9f43ee943398b0e8a36afa73083d04f587a6c9a7370190b5e5d4e6f4722ac5046a904e28a730801041e823d43eea08d5066a9e762a2733f7d0b119b8e28273083d21749e5a42d796e3985698782c6e4e2e7d04858228c5a05) (ReplayFast.packedGroup 6 0x233905c585e2c3f160ca50f488302c2c16090b066d82d2c10d61f29048a8327476a1662d8672820f415a609e504f48d8c478720a4b04a58302c2c16170b0b2d85f6c13b609a30fb18288c3c4616bd3c4287f4a905b16bd3816c7a6c2b360c0b048582e2c2c963770b7e6c292418620a51041487d7416ca4b84bde6c200419ca59cd0bf28785479d20cdb060582e2c14561e6b0ec487b04198209c1047a82d8c2cf159cda2668d8c41896164b04a58302c1216170b0b2d8566c13b646ccbb66c5f14830956cd993b89304a8d146cd85268af74f9215acd8fcf9ab362c9a4ee4a566c29243fba3b710bb38339c1476173b0f7d831ece99b0a310b1883344726144cd840082934441e337d13ca823d2e19b4e4d2ca691d32c19b0a49061d824ec14760d3b0593857ec1a4e6c4d041451d368a9a09b1040083124149a220f19be856243eea4f8d059a8c6842d023503043485a34c7f1454d8ec482934441d594d867287ba413d2363118d08312c18161e6b27c6579362efe09ed166e5393619ca5c4d04f48d8c41896164b06058242c17161e6b060d8226c3c161feb3a2657136149a3958b626c2e7417ea28a8ba26c2b4c3ffe1db10b6a826245a721f4d1b1c5213613660a2cb826c34eca09b093b04438279c6f3a24c127c282ae29f1b0a4d0b9a87dd2af1b55b51f4a59e3610020a790560821e2b71b080b0f058302c12160b8b0b259cfd2871b0ce532c685934db0a59650f0a82854436d658d843f878bc2cfe728d1eb487fccd11a1efb0afd828ec1a7617bb049d8fa541462095105268cdf4ad721f750b4682cd46a05728d84008312419ca1e151e748336c2db609db06058242c2e160b8b0f058252c5661688db3868f5a417c27d0d0524828c42c6217910414876a42da226690f3759c3618020ce52086834ec127609410490878147d2a690d3e86c5eec18f60a3b0b9d82a5c19ce4c0d2286c29242da609ed162a5a4364cca1e6f052688bc42daa37f0a086c33941376087b0edc87814941a39810b18827b43ca20bbf061491032941b17c51f4a87cec11761de71260951a413da4c0d85df9e03419ca09e92206d0244b019780d90dc96036149a337d13cc52036149a0d3519be87dd2c01b43050ac450036149a50d8bffac5fd42c9a50d92cb253fd62c220b9ebbfac5844145d57f5862687efacfeb0c012dfa830f2f7eb0c4d051b56fd619322848b5fac32fc189e73f59b188b2daa7eb0a490b69857ec11ce3dc1048e8347413b975f5b8fa8e0d44a2a62f51ef65e7d618020c3d0afa8f5dc13e971f5928a89554523a2d50a0fac35a456d17ef585288214454016ef585618f78c1802093b04438289c157209f50afa831846cb572f58b0c82f143f1162f585ce87f7285eb1ec311025f3d63d2e6b74ae7ac3004187a08270b138789c1476173b045d830ec2dce0afb0543825043f121fa11ecd82ae2beeb54752ada8b004152e1e97051d834ec104e09e720da5add6580252b4a5bac3184157173758b6985f3c2e5e0baf14795f5d62dc6497505695b5d6108e0c470523828ec1a76173b0fbd857ec16762beea4badd9d4496171758bfc85c541809617595ee8b9f282eb0d3b0513979d615860cf4b73ac7f74173a24dcbb3ac20f415c616e304518bb62f4eb0a490b69820cc3b3a3b5f0eee549d6187a16d30f8982c4c4a315c758524857ec11ce2e770fee551d63c9a3277295a956d41a760a2720da521d62da60cd3046982c4c57914075852485b4c16ba175d0b99820a4162623d4b3dac30ec12761f3b1319828ec1a7608bb058b87a5c3bce7668bedac5b4c17e615f30b99536d615da08ed065f556d612762bf1069d857ec3d2e35f719f0526d63b8a2beeb8dac30f4e56a3d9b20dac3004187a15f504fa8775417aa56b59a7b825f2cd6b1d930436835cc1a36090b0fed52ad6c46a09deb95addf94180152b58afd8239c3d2e68e919f0572d6e16a0a61245a8d8c418960c0b0f35858442dbe0aed0eba522d618221f8eb85ad24d43f061f05331a8d8c418960a4b0f258302c2c160d0b051582bac2cb6158b0af5830ac12464669067185c7413462abd16b6856343d320c5d0eee8239c1a7608870b5c524d619ca4635331a8d8c413d20c4b04a58302c2e16165b04ed96f92cc6b7fd50fc7518d6189235b904918856c2dc60a29211a8596ac46b1f05381a508d618160c4b04f582b2413461f510ec6550d615a60aeb0b758302c2c160cdb0f2d8b982e06b79d50fc7830442c3a7fd5860082924a4d243391b038b87c1a761f890424821ec2cce08e71019882cc4e4d63d585a69428460ad7dd58569827ac2bd60c0b0b058596c15b64014a2eac5c743bb979d5b8f285b7cb9aa3ce9066d82b6c13b60c0b0b0585c2c3cd60aeb0af58252c15da0c490aba8298c12c60a0d040685ca41592098d0b3487632b9ab0c49056982bb4aeaa0a610eba879ac12d60c0b0b058312c13d60cdb0b758286cdfca7d950fe982b2412ba2266abaad1a54ceab7b552e2a8777af6ab09ed1883834ec11ce0c4905699b9543fa616a33eb08302c189609eb11338763418ba095d04a887774159264850b8e9f6542d22161b162483032dcab0cdb056d8302c2c161e6b0575857ac2aea73650b8e8777418ba098d0ac687e8ca2295c55862482b4c573a6e95060582bac1836165b36ca87e8cfb2a7b950fe98297444ce15eb0ef58582c12160a4b068d82b242de21dacbdcac312415b609db0b0585c2c2bd6094b1ef382b22fb2b09b1044e85f32db2b0c4905698203419c6089d0b5187f4c15b609db0b0585c2c1236094b20cac2b242de2165d0ed65ba5615a609eb066d87f4c14ba2266a34ac312419ca0ad30f6987ccc2c46471504f68777cdfca1f1d057585bac3dd60c0b0b058242c18961e1b0fd5825ac2c361d7505e685f34156608890b84826c4122a1dad0f3482b228e2b16d318838d81c5c3e21c7069d821ec2c0e09870fc38305c3d2e17333f0a8338c2cb61e5b06058582c13d616eb0ec694456141a09510b4899212fc2b0a49067287c8c1346))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f838624820f415a60c630f5985ee42df21fd31832859a41ae61f030fec5ce0efefa63fd267e8200418920ce5065f822fc12720c4d2f019f80c850617e51e748336c15b609db06058582c2e160b8b0fa5857ac123608db04a59740c4ff25a8385a085d043d1216f10564822746d51428384008312419ca65ed3eea8596c3cb6095b06058582c12160c4b0ba58786c3eb616eb050d85d6c3f165d0313fc82d042e8208c10f4485bc41592089d1eab85834a6070a2d0b5287c9418460912ae81c200418920ce50590834843e421e8904d882b242cba09690fd685e341aca0ca30fc95f80e2be25602af01c33943c2a36311a8c997b2ac07080106249100c79d265ed0b2d8256c1816090b062587e2c3d121db104d882ec44ff20ac90b908f64a8807080106248336c15b616db04ed8302c2c16090b0b8582e2c3b560cab04a587a243b6209b105d889fe4159208850b908c912a7fb164d2cb258ff699fa09bf0edf828bc2f8a0c01297e87a04a07a0c010bd083344d3fb0a492f4c93bf414761efb0b73820a481fa0a511db653bf62f761e070b83858c42e720ab905288230c16862b0105ac54bf618022289281e97a64c27a433d04a0533f64462080b0f0582c2c1816090b0b858596c2db60b9b307e543f62f4240fcb07ec2934c2e940fd8be28c9cafefb0c01052485b4c123a0d1d0b97833fc2dfe0abf05ee85d9c11ce0ce7051d834ec2e767ff50be2830ec2dce0887063d85efc64e6797d8518858c42f422088a4bec3004149216d3283e9d6f4123a0d1d058e8283c2e5e1fdf055f879fc17ba728d2dc6912f4b97a17670fb389e6414761e3b0b26830ec2e4e17bf34de82484116a09410bba821442eaa0b0ca83ec300419ee17cf0acf82e7c18be5acd2dc69ca343e0a69bd049085f14930a0ac70f63828ec2e760c3b063d825047d2a08510b185d6f6a37a09bf0ebf912f4b97a0a4d13cc5a6f6100259cd0b405c6f6147617c6a8ded18743e0a5abd2b5e8203c1a5e177f05ef9acf2ad7b42bd040059af62da61d9d0fd983432b57b1dbf0f6f82004ce7a1df7040790af6b71a58bd0b40572f63cd60b6b06058342c1896084b39fa512f619ca31b92048562f6149a337d27c6522f6187a1ebd05c182d642f0a1752bf9ec222c19166f3d86058582c17160a4b39fa59cf6d67a0a2f21c69ca34a6796b3db94699b74871a533d8bfa9c332c67b613d04a050cf610a216310bdd87eec10f60a3b0f1d834ec124e16e70b9382f9c110e0bf530ee8de72c27b0a49061e830ec2c76093b0f9d828ec3c760d3b045d85eec2e0e0d47056382c5c3b762dd50ef3858c43da2549d12608de7414a21f690f9982ae42f2a1fa50bc292eb45601503d8600830f414625e990bdd87eec10f60a3b0f1d834ec187609270b7382d1c2e4e0be7044382fd44982379d055c987741282163904be82564422e0c030b868343414a21d9d0fd28d872c3bb0c010bd18214451a21621058685c343b3a0b22b36ec200418020cbf22f696e342f8a16810490827c4cbda08bf382e9887417ea7e5d0b378268c3ec61fc329ae825047d2a085105188a2942f761fbb043d87674173a0a3b0f1d834ec6c3a16e70b9382f9c110e3ad11bce54d7614920ce5061d824ec14760d3b0bdd857ec18620a5104148788c3b522431060582e2c2b1209e91d6c998b2fcbb0a4929ce8fa5417c20c3b0b1d824ec14761e3b069d85eec2ff615c7059385d9c2af60a070bc38205c2bf609873aac830c413720a5137e6820a416ca73acb82ec2924e33a16d129ce8fa5413a20be1061d824ec14760d3b0bdd8571c164e15fb069388f04d0d9539d8b6988a24bd322dd519c68ee341a76294d049d8221c13ce1733108e8e2642eca2fccb8cec30042cde09a30fb187f0cc63a22890f1195274128208510b1885eec3f76087b051d878ec1a7609270b7385c9c110e0bf51bce858842e19549d852482b4c2da60c3b0b1d824ec14761e3b069d85eec158e1dbb0b1887b442d221da9047487da473522aa50bca85c742e660b251b548fc0ac63b0c3d1f4a8274417c20c3b0b1d824ec3e760a3b0f1d834ec117617070ae382c9c1a0e0d270ef382fd44982170d0b1a8300c3d7a661d8f1c87ce28c3b0d413de6947b4197e08bf3946917b4cbd9621d84938349c14760d3b0bdd824ec7d2a0a30aa0ec7c142f8a546912608279c3bce0d3b045d8e6043e763e94a00ec785479d20cdb0b6d8302c12160b8b0ee58782c9bc97bed856185f1411a56bed8eca8b004bb0a0c30a9f6c318413e963ed8b73825f287db16d3049985844cbc96ded862587e2c1796363126f2597b6189a2e56a2f6c596c12b60c0b04858312c3f1673f4a8f6c29242da61ff32a76824741a3a0b37050785cbc3fbe0cff0b7f82afc17ba0c1d0bb38239c14760d3b061d85b9c144e68153a76cf4dc836954ed860082924a6da0841062082244192217c90b5b876dc186e6f6d0f82830c2dedb17bb043d831ec14760d3b0b9d85b9c152e1f17067385f144d71536da2d682e7c137e1dbf0517877dc3dbe1f0536d685fb413da0cbf0ed89ca34e05a17c531d68fa542dc20c3b0b1d824ec14761e3b069d85eec2ff615c7059385d9c2af60a070bc38205c2bf60987069387a5cbf5a0bdd35d69d5641372686d04e89bf32d0db0c3d061885b44c19a0bf52036c58d417fa1f0cafd6c29242da61d9d05ce85b742e6608290fb29ceb4d75b4d2d0b3752eb617061752b9d6c5b443c120ae8b1d6c30049a5a166f236c8b752db5b7cf52ada834ec7d2a17c51883516b6187a16d3060e96cb4dd5a0c7d059985c3c3e0a16110be29bbd2dd5b0c010524932b414821dc9054787c142c2217c505618c41c768a15f5069d821ec67c2090d1d73532b6149216d32856824941a4a17cf056f87c149fea70ad8be28b81aa15b5f2d0b0885f143e0a65e4af96d56d464ee572d23965dcb616d20828ab96ddfd42f8a3684a396da0547a6e5f74ad96c3004187a1e5504aa827dc2b3e093f0f9f905d4f9e96d2d85288d8429a5b0ce50569998b43b12) (ReplayFast.packedGroup 6 0x1e7f04f696dcaf6e77d332db9c7c14ed996b73a33982094179e1e9f06af8237cf2e6557305c787fccf626578caab9c342491d26c532ada5e5ce92e61d953d398b00292e7417305c79b14c178a39f6a0b9c3004f62655b53e7a8c9dc1a7608870f8296cca8ce71ff32e395e9ce14920a970acb88a24147608bb0bdd82fece9997c738fd0878e2b8e70a490b69974cc14c27d333039824941a4a17cf0acf85d7c15be78d2a839d4ecc107960738600830f48d661e5506aa85bdc127e1f3f36969f3d45aa20d3b0526833ec3e2e43b2a9d9cab14fd725cb2a1d9c29243e0a0a310b1885944ad662231042782f14e5ea354906b4820a43df62651051d8975c1a8e0b270fa999af43f0a1fa4ab59cdeec3c463f7ca359c20f4a9660d0f0f828293466fa17c5174e888c4f9676f392e59c2c2c5cfa170b065189362a96770b305d79f3d41a7608870f8285f145e3170b3b79987c14c1673181069d87c5c2f8a2cdcb799d56d4f9ea3277069d8221c3e0a0c012d99d2b34eaa60b9d04288b544128250fd05185f4cef6264792ae99da4cc10ee1f770b7b8343c111e59333d8999e4ab2671f0536d65a4cec9a60d09296985874bc6640330f579714abc670a49049f87cfcda5a7cf516a887f14149a337d2406834ec3eea0bdf067d82cd4592a1f0506089cbd4b3a61631179a87fc414de1651041489ed4662a2e0d068a8b8a280670a4d19be920343eea0b352ce987c14b7a61fc53de9c30445d395bd386088bcd463027253069d85f743fba093b0f8b87674aba61fc5166e5574e2da675f50b9982d7412dd59d3841e8268c60c23503399c8b69479d141d3841e8293466fa7eb90fba9e5a474f956d3a4748dacacda70b170f8b828ec1a760c3b0473923a4dce952d3852485b4c124a0d250be78567c2ebe0adf2a69c5874f1a564d3b8699cd4c2f1d78d38f8285f142f2a319538565c34e9ca640d33d899514a81a7083d29a98f3a419b616db06058242c3cd61e0b0acd829343eea73391d3e5cd4ef79a5e52a9a9c7c14caa56353841e82b4c144616791e3882bf47c1175538b188ca249599655385268cdf43eea0b351a8185a343d1a56b905a787d3c3d1e6dacaf29c20048ca6083ca729c2004107a084f3de69194e149a337d2c5e9bce4d3b21f74b929c5d9c19ce0a3b0b9d831ec89455c5385d799fd2d8a7161d05c75314ea1b2164d051b5514e901a09ed0b275114e14a216310bdd87eec14761e3b04938771c2e4e0bf5061e82e7414a2406d145455e4e2c3a1656b3c9c5874176d47938530900342c3a09ed05a78213c3e9e1e4f0f4782edc2f6e178f05c791c4c2c9e17f52e4987c143b720a4d19be834d42aea17550b6a95a4c558a09611a938900c6b495693840083004f70a17c5281e824841a42433d04a08c0a4c19a09a31f375724e19ca083d04f98f3a415b616db0f6d8582c12160d0b0af58566c19d61df50f8285f14a07a0a4d1c8e82544e0322b50b389c7d9410514713a9fe8293af6270c49056983424f5c608250612828942c4a1e250b6b85ddc11ee15cf05e785a7c3d3e0a5f04af8357c3ebe08df0ecf827b410be0a4d069a9d04c14c2223104058782c3e0a7ff50be28302c1216179f0f35823aca07a15750efa8254415aa6678ba09d428c3eea179f0f35825ac1ad60c0b0b058242c1016092b0ad587dac2c56095b0efa87c14ddc61faf0be29cf8c2eb20c1f25f1c57c41a8973e3b0f18fa5418761f3b051d822ec2f7617070ef3893043e721e991a24821e42d220a23061882544fa7161e3a81e97a642da2433d34fe5bb8e10020ce504d18f8c460921e1528485eb8e1002083d3f3182a0412320b190b8c8255c3f6e0c770ee787f3c165e0caf0557826bc2b5e48e306175a38e42920878a471c293419ca0ad304f6824bc70ba0d350f8285f142fea6563053087dd43cd60d6b05b58c1f41816090b068585a8c18960cdb04358212c3fa60aa51d565958ea07a5e9904a89f70c119e09a3057c8c0a41a563b311e745f98e107a0ad32e3185cf43d8609c3045b8243c3d7e09ed0abf8293411c652638b2d917b41816080b11185718ea8c61eb7286c9d18e149a0836aa31c20f415a660a3045e87b8c13c615e30ef187c3c191e1daf066f85cfc15fe17ff0adf827b416fe5aa305308798416c2223104058282c3e0a17c506058582c3cd60c1b048d829341a6a17ad0aba856b42de217090faa8317463421fcd053f830a42e3a5e99281e82f74867a1767051d9228ab54708012dc69b28c2d0209f1045a85eb43c366f3d048d5b28e3b6216d504169e9847ee20c1aa251c28c42c6258a384288294491470c01137682922a14717f535665828e10020c490bf6827b4bc460c810f18824c41a620b310b98821dc3eee16f706078343c111e16010f24857dc7b5e1ff7329182934421d6523853087c14149a0d3519be855d415aa3b22a891c76c4b4c241238ed885b542f995e238400820f4dc861f95042a8315414aa16550f7b820bc133e17df0b1f82cfc3c020b010f1e85b7c3bbe44231b189208c18954423a81195f0c79d20cdb2411c302c3cd63bb0a811c31242eea1e6b05b58302c1a160c4b042592052af870a610fb087c142f8a7e4304ef97a64fb860c6f2ae18a75419b57dc386008d594867a503d056898cf2ab870c49067282b4cd98672c30572825943fa61e23256196b0c15920c4b060587a2c1456165b05c887d8c11f20a78ad61c26c4193a17cca561ccac4143572c3867290b0c194a2db0a161c3124159229d506255b30e18920ce50569859242de21e6525a1824542f561fab04358302c2c16090b0f0d8262c2d96162b0fc5876b417221e890f2e82ec472921fd2a5a1c339415a60aa50fe987a8c3cba1dad335a8786c1a360b1b06058242c1a161e6b0b2d82cac3fb615cb0aba9fe0c3ec57e438bfa85934aea96e43a4be829843e0a0c013821833dc2f9e159f0baf82b7c173e7ff50be287e7c930a0ac70b6387b1c14760d3b0b9d830ec2dce0887063d9e5f481f97043a0219ce0c99fa1edea021d33f43bed)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b045d85c1c1a8e0b27068b8349c3bce40fd0b5c82fd41706097d04a98845c12b208330fd28d0d41352088caf6dc30041282085130ad834ec2bf646db852485e8c10f60d270f9385f9c2fa20bf50b68820a4135217a50654822341646211706ac87c1c77e21e20b46dc3004149221c7170f8a36c5a2e1f89041485fc41ad20941042899212ceb7639b2d2d87a4c10021fff05268cdf4a0e656b3252d82fb416a6097f069a855d415aa16d53dc285c84fcb60b6f16ea834eca2b7093b30adc221c13ce461abf2dc20f4134620d914f685af479d20c83056d8582c18b55a5baf4c9b16c94b721c718838a36c10921f89069d821ec58c96c5b860082924a336081d0b18828c410a20a512451828ec14f61f7b0f0385c1c162e4efd0bd08250412761f3b069d822ec2bf61de7041494c2c1ad21f7105c458e6e3ffe53ab240682dbc12fe2dd505f68a41aab371fff04a7933f4a235799b841e82134c236223119be9f2caa3370c3d0b6985eec3f76087b051d878ec1a7616e705a385c9c17ce1617044387c5c4982379d0ba985e14100617b31a1a95c6a99370a61368d5d26e187a16d304698334c2f661733378d9805291370a970acb828ec11760ac705fd9786c2f296f1b861e87af41006661cab8dc5e8c2d260b230496878b419196b1b8bdd831ec1476173b054b87b1cfa377db50bca5746e803a0ce4b68dc7ffc1822591b04a75546e149a337d3bf55146e19ca1fff388d5646e19ca1fff288d9c46e3d8a171ea88dc29348235611b84269046e66fa6f393bf55786e1492081905f4820a2ec37087b0afd87a5cdcb1461b855c93e142d715a1b8f9987f4ad4371e193cf5821341a9a50d92cb294dac2bbe167f05fb878bc3f3e0c7f0bdf85e7c2c6e1ff30be28339497d61e0519be9bfaccbd55feba8399802adfd76f3938459dfae1002083d0fba823d4bca60b3504e0920b297d70ce50ff28305466fa1f052c1c91c4ce1161f75059a90d946a0565eb852787c14b07179eba1b594dac98a653fd0aef859fc17ee1e2f0fcf831fc2f7e179f0b1b85f14f9d566eb8524858745a2e22bd1aa48e604606e0d3b05b4824ec49ad7ceb8f8287fcce1d658c536048587413da47131eb49788c19ca1ec5068f5c3ae19ca0a6106088fa548e260c3b049d90e3414760d3b0ff285d9c2bf61e97228692034177d736b849085a02a6d70c5729fe85fda86d70c010524833942fea4e0b056287f94182a400d3335829042c821f31045885c3c151e1f05067287fccacd617b73b35c7b1416ed566b8b0e98212ccd70a4921d5820942bae1f770be78567c2ebe0adf0f649a1ac14c21ff31f4a830ec14760ac724c282c14a756086eb435c30043fe61f0524c282b1c2d8e1ec7051d834ec2e760c3b0add85b9c110e0c7b128a828c43da217a1193954eae149a337d20d550eae187a16d33d55821f418fa0d330b5b8343c1abe7eab0f828ba74149a337d2b59888c4fa9541ab943e9674afd570a610ff98fa5412760d3b2406875fc13da5c74bd55c30f42da64f2b053e859f43c661db704478237c3fe65f2b0fa787c14e1560a611f4a830ec14760b17240697932e15740ab04f69a22c2efd40ab966e8fa7463015f2b8b0e99b4c59b94f2b8ff98292419ca16d32e15824741a3a0b37060785cbc14be1fdf04e482f742ece08e70673828ec1a76173b061d856ec2dce0cfb0443831ecac561e4f04e282fbc49821f051f4a890dc2d71562ba47487c1414622515052687b441ade33213c858a7b4e5ea15ed0f3f570ae180275cb06849e0ac18821f05060892512f05743cb0b0e9f3d4ab6a0d3b067d87c5cc79608010600830f43caa0d550b7b87a7cda5a0c1116a88293466fa56b321d99b72ac79748e91cfb50f2e18020c3d064c89472db9708f527c68de62eb9774cb05db82e3c3d1e084f0f2b8293466fa41cb05309514caf1941cba66587c14b18a56cd2f4c90cf488a609ed2b599228c2c9e0a3b069a8a7b42f76157504c785d542da260cd128a5332e3e0a503cba65c33943d8a09c50f8293d2ce1961e1f04e795b32e1970c010524821041882089106489ffcc18614f4ba5a58295c13ae0a4d19be827b4126e708b1a2c52d2e13da6d4b04bb82bbcd1161deebea5d794c2daa08f4b6a5c5fb413da1e1f37c59192c8b16764b05f08fa54fb160c3b0b1d82e7414761e3b0bb38259c692e0bdcbb25d7a64867a44533ec55192e1492644b2e258fa541876093b051d834ec158e15fb11245712e14925e99219e9114cc5160828b225c29242d92404b281e97a641ad2433d2bc589024ad15404b85308307c901a0b1eb7c5c21dc179e688b069755e2e14927d8b31459462c10520d69281e8fa5418760a3b0bdd9742afb170c01068a9162c588a16e1281e85e84d3f9458b852487da4183e0b1f281e829849019518b852498a2c1052568b051d82b1c2f2a15a5354555a2e18760c07054b9228c7d2a2ec8b545c5eec3c0e1707058b9422ac5171efb0afd828ec1a761e070b8382b1c162e093b04f385e547d2a530ab445c2934901a708bab59888c2a1170c011ac885b4c2c76093b0f9d878ec1a7608bb050387a5c3bce17330fae82ba413a2530ba77e8de74498248bd15805742e1802790b04a0858ec3c76157b348585822f2170c0105d08d942d2170c010524835a4146215a104a0858ec3c76157b0f045382e801a0c0105249afcc81e60a410b20878c43e6208b1047b85c3c151e1ff3067287814c816161d3d8985edac8171f050be2982142f6e0a4d2b59888c4e6a5500b8fe285e22c0170ce504829074affe717bb043d831ec14760d3b0b9d85b9c152e1f17067388432d7e70c0105248210418820891064882a442f921fc9052b8275c2d6e1db735f687c1419ca0c310bdd87eec10f60a3b0f1d834ec2dce1727044387814d9e608d7387994bcc2f8a310704f692034126d52f38be2925143cae223105268cc82d9e770f3061e8930481fa17c50b5c828e412fa0c03108b85c32e1e70a6106089cd4c3cad40f3867287814d6e60a5f0ff99edcc901a) (ReplayFast.packedGroup 6 0xcf310f250c5ee56a5814be8bdf80c85055d178600824ec110e0a2704f39726412824ee729f6832e2d22f0b9905c25245e18020c3d0f2a8255415ea1edebf0bc92143e715e17b9939585c145e0b4d2b965585ed42e16f70afb9e85e169a17c535935a85e18020c3d3b939cf9c3caa09553e0bd95c43dbe1f050b088c2a2e82f0a49050882bd46152082706138289c2c4e1e950b82828ec3c760d3b0b9d87bec152e1ebb043d8239c67c20afb0bee82124155221e8b9f3c5f14adcd53e786728588c114a370abef3cb8fc10795de78afa827d4cbce1621060195ad2cbcf0c0138f3822e418c20940b4f3c20043e8227f8b8f3c30f49dce15f504fa822e43faa6ee78bc1825f29dcf3d9b061e5db9e2be24402ab73c3394a14e1e0527b382984dece1d9f0f5f9fd9cb9ce08bf06a695072b9cf0c111f4a8313c18761f3b051d822eccbda0b170ef3917b449820cbf04698794ccf697f6786089ca34189d6f6785a68aada9ecf0ce5343387bcc13e617e50f0a92d9ce14e1d9ea5b3c2b4cb0ce1fd3066d85b6c3db609db06058242c1a16170b05c5828ac2cb61e0b06158252ce8ce1eb9049c9b99a82cf166f045f82c14f84d6e678400831243e0a51e50b379f09c9b0e08bf06278248c14f2678d0ec885a0415920cf10ac49580c123d7467b05395074109a0d4d11ab822fab0cf70a70f5f5a19e3e0a51e50ecf87afcb74d60678672820f41946239b0b5e8304c2d4a15b2abd3c20041a421f210bc65ee9e3c463f02add3c3124a83a4d87170f821341a9a0c4f045f997b4bc0651390b2d8796c12b60c0b0b058242c18960b4b0b758286c2eb61f8b3e53876a4159266a719185da9e12460ca51d5e59a9e10020ce504d8822743d120b210b4082304e94e5303142a5f29e14920829061492dc4a09174a78400823041682160ca253c24ec1a7673e5174885d947bc970a785a69ac9aa14f7f273053c2d343e0a72e8bf93c33949b0e0c4f2793c7b14123d77278b9f856fc169a6b27058a83254f1a56b278f828584488297327841e82b4c3ffe087529a387b8c13c615e30ef182f4c3d6e15b70f878323c3b5e0cdf0b9f82bfc2ffe0d3d0aff878643e0a7626a713c3534f9e97627a51382b1419ca1ff3351387b14193d6a27a6c385d3a944f3d690ff99009aa44f1da104a05889e2b1274e50ba25f09e1a9a55b53afa5b09e2c3a09ed0ba796a8c16fd64278524821ec2bf616c73d20820a42da20b65152b85f42804f0ce5049c85f14d30e174f24e38298444621e6129638202c1416084d06a68302c2c160a7f0b2d8272c3b5669c70fbc85f64124616e30af28f7e4193d69c791ab823ba938f40c73163823bca58e084d06a6829fc1346344104008596c12b60c0b04858202c1ad608f527c688ba2a58f7ae3360458b1ea09a0d3b3a63829fc2c9a09232a635d31e1a9a2dd4aa63c3394f18e1e1536c25e31e100216e31d788ba242cb60cd50b9a8a742818f3e95061d824ec3e760a3b069d822ecb5460b170f4b8779c16fe24c104f6939a2a68f0ce5041e82b4c3ffe51870b6187b0c13861dc30be9822dc156e090f058785abc16be1e3f047f82ffc2c7a1eff0f0c87814a48e7a4706a79691c44617a478ff99b61ab48f080b06058596c149a08e2a923c3394c08e0ac5060a877947b121e5b0b0585b2c2c56504706a785714138a4847843c99e3418b150478ff99361ac08f08010ff99b61c1a9e0a4d04718596c12b60c0b04858202c18961f8b06b58d8c4c1d153878b2d8256c1816090b04059b7b2db0f1fc526c3c7c14d30d7587867285b942b8a1ec5067c8c1243fb169878b0e83044d1b67544a8c3c7ffcd43609ff0eff85cdc3e6e160f0f07822bc2cbe1e5f061f87dfc7ad21f05264d945ec2f8a6c86a143c29243f122d173b965b21e19ca1fff049c9441c2dd20a192f0d8253c3df615fb0efd828ec1a76173b0b838279ca09a379d126085c7c16de2437063287b142fde17252683888c4101633211ebc8302c16c63914a683c3394ca0e728d048a5941e2f56086b06058242c10160c4b0fc590a12a20f62fb0bfa8293419ca1fff25039681c16de504d069d8b754e236799aad03ccc84446253aaa503c7ffc129e7ffb0b799f6d43d2e0d3b282682dbc66fa53ab1f188268c2cb60c0b0fb5877d444060d3504bf82fb47ccd7ffb840083004149216d30fff9a36c17da097f19be834d4901a1575056a85b54f70a09210b9083484a5f60b6f2826834ec10f615fb040385b1c3d2e17950bb282d942e660829052887e742fa215a90afc831c412820c3b0f9d828ec117617070ef3903f2a5f73321221d58bee3ffe1fbf356685934a272223104a7833943ffe17a319be9b5ec2de608953eda997b4d6360a970f4b95d942cb60a3b069d82dbc1816170704538279c1346092b207e85d342e3e175905188319459a96d7b852487ffc3eaa1575069a825fc17da78d3170f8b45cce262bdea8bdc29243ffe0c95054a85a541a2a6c7b0fdf9ab342c9a513911188253c3eaa337d0aba834d412fe0bed170f8a36ca5b16c7b867285fd499760c15052487ffc12720a4d19be9beec16de5dbb0b2887694e3b230e5169f5beee3ffe53ab19908268c7c6222310b2d8253c181668db0fb582fb43bea097f069a8880abb7708010b6987ffca09a0d3b04c387e1c1ace1e97042b826e48a36094f346d82fb412fe480d069a855d42eaa0ad50b6a9ee141242172106909c0ec60521f230ffc9e9042da217a5066e88052997708010fff9566c1a12675b04268cdf4bfd668db05f6825fc901a0d350aba85d5415aa16d53dc2824842e420b210690876e4ad66443b05b79c13418020a490bd1857ec130e1f870ba38349c3e4e17e7060b826e417ea563b0528826a42f4a46db04468250416460c3b1fb48845aac770a49067285b4c3ffe08293d2085b443e464b85181485c7c106615e51e7487e9415b616db05428c3e288770ce514f69f96c13e615e5126a5c0ee3d260b530edc82924187a16d30fff95accfcb60b6f2f6d830ec2c76093b0f9d828ec3c76))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x612f8400820f42da64fcf042a8315414aa16550eeb85a7c133e0a3f069f965dc89ee1f8f05769a0bc2e66165305ae8234c3ea61ddd0fc18204c2e3a53650aba5a0be19ca1f3306a687c147d2a09df372a8f3a43c0a6754a7e7d5f3ce79e7bd6abe7d073c104a5977227b82e3cd79f0aed36ab9cf3e3f06558ea9e7c30042da651cf0b999d0541626099d243a901d43ea608c3063685cb43e5a1e0d0510828d2a39f16531d599ce3a839f558f0fc18930411860b430b7387b9c2bce1de7051d878ec2e7608bb0f0385c1c2b8e09a70abd87f1c2f4e1ea70f9d9213c18920a49067285b4c1a9a1f051f4a9cc9c930a31a73c2782334a49e17330f9982bb41a9e0a4f0faa9053cfe0a16051bd0950d4c89e1da90b6485d7415922297044e85e543ed217d10b488248c2c19694f856987ca47aae0d4b15a0897c2829f0a49216c9ab5c989e16c906a985c4cb49e0a090bda82db2b49f0c010f40830e416b21738a927c30042ca60b5d0f36835b410c217b4a627c5e8c85b249d9356b5913e149277b704145e13e149216d30bd19813a909f0cdf227b94bdcdaad604fb9c785ccca4ea741504ce87d4c2eba40750636820a42e46172d3b0d831446ecd738f8b2982d743ea61ddd381b858b463e61e6d060485ed2ab1f08d306698594cf31f0c010b6987c14930a597726ac85ccc7d2a16e70b8985ecc1a260bb3051d85e5458961e070b8382394157216b9216c857e416b21fc10be85723e18020a490f98822c43b920c57047b87bdc161e0c8f0efb935642dce0a3b0fbd9402c2f6e0aed2b8787e0cda1d570f867285b4c11a60cd30b2985ccc16ee17130f62855dc17624d0f1ecc9b43e1a9a536aa687da03c1735750f8672824ec19f6088704f387c5c3c0a0c3d380787e0c11a60cd30f29825f411266ff733078323cf1ed660fbd0782c3cf1ed7a0f86008292419ca78f70f98822c418ae08f70efb82ddc2aee500b1ecc85b142f6e0b9b057682ec4d01f170b37889c0b2e01f7bd722fb82984bfee1df73c7b57fdecfee6ff78f7b9e3da9fef4ab504ef87854926967f7b9fb94fdc191e0cdf36ab908dca5ed73f7858798bdaa7ef78f7047b933f49bed7df7867285794454e3ce8a6fbc300414921f31042485eda8bef0c0105249e3dc3e6208b1047b87bdc161e0c8f0efb9402c2f6e0ce5061e8930411a61e530576825f416ee157d0f629546aa5ef0aed0ba758bde16be1ebf36ab913dcd9ef0aed06a7533de19ca0aed0ec785b142b1d44f79bf2908daf1ef3e951fc7563de17ca5cb4b47bc248c5ad948f7969387afae1ef0c010bae87fc4a016096d05e09489adeef159904cc8d2daeeef1e1917ca9a052ceef1e19385351dde7b827b778f7d857ec17f60a3b069d822ec162e09e70acb939a2baef2f9529eb9a0541a760a2704f38f4dcf3e979779ff4965de18761f3b051d822ece7f151778400820f43d4216d905ba85bf42d794e778400832846609567792609825accef4d57061e519de19ca3d9910dc9a9de3d8a0a9ea53bd2f5cd18a1ff30fa994f94162e17170f8b8325c14761e3b069d822ec18761efb053385b1c2df65c84a83bc30ec3e760a3b045d85c1c3bce6db6a7dbc7df4128577b7847291b42af6f20f1067159ede2d460a5d06b95eede14921de90ff4820a2976f0ce50fff85ae4486e171f0bf78319447296db7861e8a99c63aa16b8aadbc5eac18d60c0b068587a6c19b60d5b3eba5c6de120608c4a8dbc20f43afa1f7d0b3c5fade107a1f7d05be82e129d6f0871348b5dade18020a49061e85b4ca4d23607146d8871c5c3e0d3b0fc482124936a09870ec385d1c198e6e370adc9ccdc74a627273df68334c12e20c710be083084144237731fee87bd416d20a3b0ec19c2b42dce097d0bd9877f4492d73378600829242da617f10fd0820a415720ca9064385e542e7608e5044b87dccf7d9693784b8831c4c1ae71bd1fee584de180215f504fa828844e456e3786008789cb9ea08bb061082a1c2d717a3786729be5c12296a378600988dc64e62f813e39588de1a0a504ca11bdd0dc634e24c0ae1bc20f415a615c30efa5d0de7cce31a73f40939a2886f0d350eba5e0de3fe678d2ac1bc20f485ea0ad2a41bc268cbac170378524857ec11ce73d6a01bc20042ea2172110408d4243b22160cabebc30443e0a6484a3ebd1c143bb97bd7845b87adca1b16bd79e498292297af0d4d3eeb5cf5e7d121ddca9ebc57ec11ce1e9722865f75e3e0a1ff330595b75e2bea09f5055c85ae418c2162104a05e75e187a0c3b0f9d8974c147608bb04138779c7a6e15f504fa877543b06097cab6bc7e24190e173b057d5eb5e18162584ad6bc7db42c9d6ad78524857ec130e1f870b638599c11ce0c171c4b820a299af17450f498ec7aa9af0801041e82c0c110616d9173e8c1f416ea15c10b405835e18020c3d0f40828843dea1d830fda5dd5e11da1ff6ababc324c3f4967579b189955a8eaf685705695ed5e13464996adabc312419ca0ad305728799412ca0ac92ff287f4abaaf1f25048a5b55e3fe65e16a6abc29642cb23d16aaabc5b143ddd655784008312419ca083d04f282f94d4ae16810ba887be42bb21ea10b5e85e343f520ac90b14876442c1a16fd1c845a95e10020c49041e87ffc2b2239090fcc857042d7a160d0b14857a43f5217a90bc68220c3df1685786258252c6b3e0c0b0b858596c13b62f9cafcbc248c18f16f978bd5831ac18160d0b0f4d8356caad17b97867285a946da16b978672835943cba0968a9cbc2b4c4b2643978ec987f4afb2f3d35041e5765e18920ce505698245414ca1665056487f4c153a2c96b4cbcc95c10014997867283194122a0ca505529c94494115e97840082a843fb14e9786248592412521e29069485ac4c6a62eb11c8452a5e18920ce5170f9f29ce15a1da904328c02415914c9786829825ae92f080b0f0582c2c5cfa0c0b048585c2c2cb616db05cd8af72c12f0b17044b828ec2e7616e706439186aee2f0d3b049d90c5ace2f16c704738cf842fba0a490b699cf945d22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b0b158776c9d2e16913dcb7e406107a1fff066d82b6c3db60c0b0b058342c2cb615eb06758238c12460a230fdf877d42d7a094d055a828c412a21d8cd700c7ffd0c023ce9066d8302c2cb608e3049187efc129a4c7ec300c33943ffe7a376d00c31942e3d9a01867287ffcc46e0d3b043d857ec130e1f870f4baf0043c2a363123ab9bffc3f7dbc018fff9bffc3f7eb40104dc9146d200261ff27ff6d00618020a490b6987694174a2e95283b820a4c84e0b7304798568c2da217d11cff825e412820c3913a5640063ffe09b927ff85db43bda097f3f0185c7adfff094d16ea53ffe18920ce50b6987ffc438e6097133285c7cf7da0cd304a687a4c2f661fbf0b998594c16e6097f05fc9e9042be2175906149f7dcab6e47571a0182452c3ff1fff0bb6877b412fe21b93946917b4ecea62bf0b7151bfe3ff208050574879e4187216b90f0485c1c1476097abe7fc7ffc1822517b0bb6908dcc2fd54ff8bd185b445a7e0a312c7fc59442e9968ff8afd85b1c3d2e7bb73e8d583fea4d27977227b5fdfee64e176d0be29f5fa9eff0a970f4b8265c2b2e0a3b069d85cec11761f7b0b83824ec13ce0bfb2cbf5f5fe3ffe7e7f050c9e5fc82fe7db50f4b96ba47ccd797f8fff985fab2ff0ce50fff945fcfdde094ea8bfd23a4a8fd617f8fb6825fa82ff0c11211b5f9fe15da094eaf3fc7ffcb8fe1fbea73fc34ec2bf65e1aab3fc30f49dce15f504fa82ae43baa6ee6a53fc300414920a313f7a8eb9a84ff0a312c518eb9ab8ff487f3eda99efa98ff79d7056196efaa8ff0ce50fff9eedc936a17ef0b6285c7a90ff0a970f4b828ec1a760827049d8279ce9d96fbfa35f835ca9f7f39311d735defe14da0952abdfc7fcccf7f0ac30be29e75cb77f1f053adf8209c2c4e1e27051d85cec117616e7044b82a1c66b575bf86009bafc2bea09f5051d82f542e0e4b7504a05c6fe3e0a79e4a8dfc5774172a09dca0dfc28ec187672b4af5fc7844176d6ebf861d85b9ce36976bf945885622ad7f0b8b1a9e87e2a8d7f1e5d05645eafe49e21eb924235aafe15a61e6b11e4835aaa57f17210fec58afe107a0ad30f118288c3fa60cdb24cc85b6aa97f67770ecf592fe3b6227a8a25fc300414921e7105388a6c2917f15910b405c2fe13461f511a69582fe107a16bd26b28fa142b356f3f840083124b7be0c810f1887d243eee15f7359fdc8fcbc7e16e70f738279c3bce0a3b0f1d834ec117617bb056382c5c140e178704638205c2bf609870f4b87cec89ee6bcf05db578fe49827b770f82930fc152e1e97051d834ec2e0e0b17049d9e3dae47f17670473828ec1a7616e7054b87c5c9ab14c3facbb9356489ee0b170b8b87c5c112e0a3b0f1d834ec2e76097b0fa385f1c154e0ba70f5d82d1c14ce087b0b638321c9abd5bdf86008292419ca750f069d826ec1776087b0afd8581c130e1f870ba38331c2d8e1667047385f9c182e1e970bcb8215c975e0b17044b8325c1476173b045d830ec12f617c7055382e9c2dce0c870b7d9a17c3f06735f06588772411ee1ef705878323c3bee3d990f4d8566c1816090b0b2d85b6c79d20d4d0bfb8781415a616d325af9e17c8ebf17330f9987f4c2d465d60a5afd20dc3ced735f852485b4cbabe092506929e34ababf44f70f829357e1a9a3e952b3b8de74486e66772f2f87774fcbe703704ce856743f4a304abf2fc23349cbd5e5f8bae82d74c89d4e5f8b6987b74f4be17330b299f9baf4bf0c01052485b4c1066179d0439899bc2f2a0b690fb4992143f82459eba2fc20f42d7a094333f287a6af0bf524f0ad196962d0bf0a490b699ef5cbf3e09250692833dcf1a55f9f86729ce7c3c0a7e9ebbcfc31242cb6095b06058242c18961f8b35b782b22e73f0c01052487cc411621ef705878323c3bee17890bdb82bb4d435459f861e8de7464e617d10f288596412fa1e530bc182db2fd3f0ce5041e82b4cb13e09e305f1913dc4982174f1f4a87c14992e379d1939823bc3d3224370bac8327c18ca081f0f6285c94130a2d871efc5627e1002083d2b8f8215418aa0a550b2a85a7c147e0ce506a68fa549fed571fb6ab9d07c14c244f71260835343e0a4c971bce890dcba3e651f228f5747e18920ad30612828943c4a701eb28fdb3dc3d7d451f867292dbc99ee749705768293c3b1e158f04c78248c2e4a09a306328de8441b208e30b2d8796c1ab60c0b0b058342c125609eb066d85bac19963ce933ab9e8dae83f0c4905699afbce3de0c250512878944982701f86a687c147d2a179f304b8de7464e61faf1a4c87a642eb20cf904919a38c12556bef8672820f415a609c30ee1960dc4982165b0605824ac3e0a3e95304b8c9cc2ede17590f8f8319419f171ef86a695b4c96de46ef39775fbbe3d8a09c50f828fa546f3a24c1121b833ba8ddf1f051f4a8de7449822437267b5cbbe10020ce5041e9d25c66fa1f051f4a8de74498224372b3b82bb4131e0a4f0ac78268c3eaa172504918836411c60b750f2d82cd42e6a160b0b5e85a043d561e13275b5adbe3d620a88a5b7c33947d2a50a7045f8313c3e0a379d1260890dc8c365e03048f827bc2cde172504918268c18ca7a37047188db479d17e6f85248d65c119a16c9110c835b4a49e0bb505045e9bee1ee1ff10fc45a9be107a0cdb0b6d8302c12160aeb0bcd8596c2b3616bd06118238c2d1a480504e688e02b0df0cdb056d85b6c1816160b04858772c1396159b059c834e45e725177041c59ebe3ffe6d570b7685c6cd7d220e6a5d7c33942da65c8f309782e7c106e16df0adf87afc3b3e597726ac913dc2dce1ee70af38313c14761e3b0b9d829ec3c0e17070b238571c134e157b0fe385e9c148e1ea729e782334925e17330f99835343e0a3e95045f9a4bc3f0608c305a19053c2cde16051bd09780cbe5e1f5305d985ecc5896644eaf97c300414920ce506a983214c89e1da90b6485d74646e2297044e826c4f1a60b690fb4825b42fa217b50b4887a04d29e0b710f928591413dd692fbcc78334a925f1653046982d0ca49d) (ReplayFast.packedGroup 6 0x164d0faa875d4141a08b5245f66b8619ca0b8b0565826242b120bb105f29211ba5c3083d05698278c2bc61de3206360b86107a0ad33a63ba9842eda09ed6c70aad8413c615e30ef182f8c193e0b7f3613857c4446217451ffc8282bb1c30ce5041e82b4c3d8609c30ae18770c2afe1f1f043f857c42c9a52631eac85f943c2aa761053c85a442b5217d10558825441a6a1e890ec68b5041715a7618515858ac1816160b04058312c2f16223139fa6ad862eda09ed39938f6643d36159b05cd9343c81220c0b048585c2c163e0b8b0b2582c2c3b62363111188cbe42b11b56184008312419ca0d110b88822dc3d6e0a0104808335dfcc274c72629828dc14863d99049187a6c18160acb051597e5cfd320a78ff30c2b4c7d2a0aed39938210c7b32099b0acd8582c121609cb0ed585b6c2fb21fd34d30827b43c6e1d93129a66986b2ee2326f530c7774438e3497304b9a4bbe4c36f3f1a4b6c9861002083d0fff824641a320b190b8c87c6412ae0b570fdb831dc3b9e1fcf059787cbc195e0aaf04d7856bc167a1ff3461087e0c2f8a3d69067287c143c320a4d55d0b8185d742d0618b0ea9705bc41e061c050834ec10f615fb0b038261c3f0e17470b638239c182e1e976dd0aee842d1e161d4e10a970411a6f0a11af3b62837743fdc1067276e8619caaa2175d0ff7042d1daba18600829253a4280a1069d821ec2bf6160704c387e1c2e8e16c70b338239c182e1e9744d085a3c2c3a0c11219c821243f129c2152e082b34438e2033356b825042d9208a906548d89c584d89a18672a3a8413ca0be51b188312c14960c0b0b05828ac3b56cea104f6824bc97c61ecee750e970500418ea18f678292419ca0ad3705082c95a942176d04f6824bc2be2cca1041485b45f9420c0b0ad58336c6b2a0d4504d8859943d121fd3154a85e2bf9430b8b05158562414c217d10b4887ee399430c2904d28d654566e0aceea50e97042c5ef0a16c50830a46b2a0c0b0515bff03b1436ad729829b094992e42d92bab8334be1430a490b6985e9410e647d6f050c5e542eca0b655f906028612763e95311b6fc86149216d30afd8201c2d8e0d67047387a5c2f2e08290b99830a42f3a3595060582e2c145616ab3b08831cc3f86e3210eee8334c692e59771f4a9c383c643176d04f6824bc2be21e890558ae4842b519d21846783395b242161d04f685a3c125e1ecf0632857c41a8a0bab048582cac69e1b9218b48831e3b243a5c10b178268dbc42168f0f678339418ca31451a788302c1a56165b0b0582b6c79d25d60ef10c30042da652690608834ec86722e1f1b038871c198e16670473821243f12203304a0895cc2fe2083332276a88619ca16d30b0e949a538420cd3069d87a5cd1fe17650f6785ccc2d8a1713056767086162e0a3b061d8df94c12d8c2186728f5a5778215e50bf28305479d20cdb056d8302c2c160a2b069585f15a0420d050467821e410c60cf8e810edf0414c21e195fe0a1f050043162f7fe0c248c10f1bfc18b4785874a4d260ff170f834ec1ace08e742e06df063c324d870b47a1f042c5e0aed285161f074b820d4d5b606ef063c3217c50526af7042eda161d04f685a3c125e1f051c2e85fd55d820a6106a69958bfb831ec50f676f7078b821f0552e0858bc19ca2115049187b3c3bca0ca50b71883c46b29a5c186a695b338b834d870b476170614924f05168b90ce4438e082924da87e24109242870f6782b3c11e217f13d3a82ac4d1fe2fb3059287a4c3d0a2d871cf16bb061a6a1f75183e85a8cd57db6c18bb69ec4bad8315890ed88cbe3cd830a970acb828ec11761f7b6d606eb063e0a4a76ed60c2fecd7ad9ac18563a2b042d8daac18bb38239d15830a3b069d87bec19f66bd6c960c2924423a24151cce820a30583176d350d7f306162e0897051d85cec2dce0c876660c90dc6f398cc1e4c0833943ffef9410fbc876e5d182da010672824542f560c0b0495a9503d1830801062483394107a1fff0af28f3a414c60cdb056d85b6c13b60c0b0b058242c2e160a2b0b558296c1a561dab0f05832ac2b36094b44c0834ec13760bbb41a087be4120616bd28db85a45760217d11d7382b243f7e1da90ac89cdac3da1834184008292412a21751051885f442d02094d0b54835043ca1b541856485a042cba0b5104b46950619ca0915148ab5603f2831fff05b7988dc1a7615fb04c382004107a1fff37ffad0043f7e09b9049185c7d34823ce9066d85b6c3db60c0b04858342c14561e0b06158b5b43d721f7d33c69d17c2d021e03048187bc4fbed9a418672820f588820c0b062587f2d588209150fd5831ac2c160d0b0b158356c5ada0ce30fbebb1061946745ed620c312419ca0a6518de82b242c560c290b059b054f481c441862483394107a1fff051585eac14b6165b048a8338c3e460ca33d208250c18521f7d0b8f8b5b414ca0c2b05648342c3c95ef818672820f43ffe1e1504f2820546c620c4b05258592c3c960c0b0b058242c1a160a2b0b558296c2cb60d2b0ed5832ac2b360c2b1ecc85afd13020d3b043db2605ab020b6f37ff87efc12460ce316b68328c9f6dd581841e87ffc13460ce30ebe9d17c12061ef904a88248c1462094d0fdf72606109ad680c4c0c7ffc110e3107055c877b42e3e175904bf857c4748608c5044282e4c17627eb704a173a0619ca15f106328cf443d11d6818fffa9a0465a657f4d340c300414621631694087bec2bf60a3b069d85c1c12763a15055c87f047039d281852487ffc146216310b548313410521fbf0668909fc94fe08512e3f828ec2c761ded0f0385c1c104e0b17277e878ec2d7248bd0fe38ac0416b21fb50eea85bd311031fff4d0082dbc6f4236314040834ec10f6e700c040c33943ffe31070bb6877b42e3e097f0f62857c418ca7a371e749100ce519e701906c833943ffe09a3388dbac0376031fff0b48876444dcdeb0186248339415a61fff570085db43bda61ff04bfbe40479d27d753d1b9f45c3cb609650f3287efc2c161fd3315f82b2475ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac9051d82994152e1733128b87ccc3fa616a304ae992443e2e0897064b834ec2e7608bb043d9a3fc190e16fb055c821242bf23732f838dab5c1a761e7b067d8221c3e2e08490b5c8334c108a1f70efd8c20056962393719be82dd4166a60bf0b9a8308c2d026a6f042c8f3a43dfa32673ecb6eec6149216d30bdd87dec3c0e17070ac382b1c2ece0a17058b82124e5ea0aa90654829c411521ddd0bca85f4414da09f90afc87d4c5ece17390ed985de416b1a5b18bb28594c16ba5b05197982e9c2f4e08670ff8828ec3c760cbb056385d9c5b3616970bbd8fb93836316d34d60aab05cd82a6b128e085ccc2eca165305ae96c142f2a0ba71572828ec5b35a6b184d38569c14761e3b0f7d823ecd7ad9ab185c59afa4ad7daab184a591d5c2e1609db1e746cac62ca65b0504698d1bc174da2b18400831249a1e1589057887bc4da099cb18427830446a9216b90edc8211416b1b4b18f4d8566c1816090b0b2d85b6c79d265ecfc58c5f156e61b8b18672afcc415a598b18672820f41946239b0b5e8229414265d96e858c336c2db60c0b04858596c2b363d993ecb6fcc615ca08a53e8087f4bde6353e70fe96bcc614921631127285aa52581b731ce98b5cc69cfe80a0cb98c3394107a0ad304f18578c3bc60c9f0f629b09b36630ce50f628271419ddcb318bb6accc41a12651ed998c353cc1fe48f6c998d343c13624090d198c7eb4145a0c5d22ea7f4c619ca1ec56b609c0b33a630a49067287ffd01420d3b05dd821ec2bf608070b038261c3f0e1747066385b1c1a4e1f2706538359c11ce17e7060b87a5c2f2e7db57ea887bfc2bfe17370b07bfb44129ed431053082bb4e64e0a431ecc87a6c2b360b9b06058242c2e160b8b0565828ac2c96082b0b6d82c2c6c621eb95a1885fbd7862179505b285c7c10521ec50614b674378630ce5056985b4c164a15a50b9987814f74e4846da18e7f4419c9d431867287ffdeba20d1563e885db4e64e3d990f4d8566c17360c0b048585c2c1716165b0b2585b6c161636311e74888c5dfa209a50bf7a7f46138a4284f7e8c292419ca0829127285b442fa2a7d104dc87815b6a1a7d18bd1963fb8fa30a4910e3bf744105216d155e887e0cfefdabd18b699825c19a608d30bd985ccc2ca60b730bb99e9048dfe09b8fee8c33943ffe0c2904d285fbc138a0aed6ce885c7beba30a49067287ffc2f2a0b650b8f820a43d8a0c290576b6746e64e3d990f4d8566c17360c0b048585c2c1716164b05858ef046c62223125307fb4614920ad30b6987ffc1822acd10bca821942eca0b650b8f85ccc10521f330614a8b442eda0bed3993825fc7b32099b0acd8582c121617db0b2585b6d5fc23bc0d168c3004149228db307f821243f1222b304548e76b59a30c01052483394164a0d1561a8826e43c0a88d1146d821243f120ca9041485b442fe217d16468c5f044e4d88d1856985b4c3ffe176d39938f6643d36159b06058242c3d160a2b0b2d8576c105616db0f5c8f3a5b6a217a504d285ccc2fde0a730fe98584ca7ce2a34eda8c292415a6082912729e9042da2084d0f918338c3c461fd3053992e1386a30a492a7f9ef93faa39e11059283455f0a2c2510bb68587413da579339938353c2e9e0a431ecc87a6c2b360c0b048587a2c15960a2b0b2d8576c105616db0f5c8f3a410020a49067282b4c2da61e0565288fa542dc2163b0f1d855ec3c12aa510414830a42f4a09a50b998563c14e61fd314db8d614a7ce0ac105c86a946f60a34e4e528c2b4ce98e0a4f0b268248c19c648471b858f75384a316d352e099c5de142084d0b99b2e443f0624c126c39cc9c2dce0bb7051d82c5c975e5ad6e228c238c2f322004fc28c34251a2208010624a9e441a620b310fa48243c3e1e0d010ebba7e442eda73271eccaf7843d362e7119c167e462da6a5c1338bbc2842e666b3f65c887fdc3f060ced399369e462da6ad9152e099c5de142173365c887e0c15da7326e5c8c29242da6d8a10ed2826a46bce09b90eee8234c11e60b170ffc828ec3ba20c3b264b6b64610020c49067285db413da73270fc18290d0d220d110f88822dc3d6e0901066b878dc7b3215f10f4d8566c3b360c0b04858342c17160aeb0b6d82aac79d2b691053085624741e09e505d8822157bc1b691ba63828dc2c9a1f5505068358c96518691841e82b4dba22a29104f18578c3bc60b7f3613857c414ea22310bd68a4c41415a2918524820f415a616d3768887b0c138615c30ee1855fd4ec215f17c48a0c442fa216d1041485e95f6221732fc48c29847d2a7f3d2e5e96e3418760a3b0b838200419ca1e0533c6821e414f29ae10b4087a642d220c0b045a87ce41896175939fa826842f1609510b05830c42dd60d4d5370821fbf62374c718b6821fc109a0d35418885f4412a21d8d04f5857ac1816160b0f358282c56d98311867285a443c0a0a78ee88c7c7c193eed119eccaad8413624d0ec688c339415a616d30ff287b14138a0aed39938290c19ae1f1f064f833bc7b3215a50f4d8566c2e660c0b0485829cc15960a2b041585b6c3d721fd30f119211b3c230a490b6985e5410ca176505b285ccc10521f330bce830a554221f83399385db4ce2e1ddd0426bc98354230ce57bf085db42c3a09ed39938290dd022fbe10ff2877943d8a09c5066b87c7c193e1d77058f833bc7b3224990f4d8566c4b321fc306058242c3b620acb0515820ac8fc9e811862482b4dafc257930b278763c1a9e174f1ecc8266c2b36160b048585f6c2c9616db0564abf863fa63ce90ec98851befc39a611f4aba983afc30bb733c9983fc18223a271ac38bc9bf7c3080106248f5a51bc20d31059887d24121e1f0f0680875dd7bc253470bb6833b4a8d26b3f0ffb6f7867b32099b0b058272c3b5633051d2163786107a0ad35ab0a0b8414c26c251f4a82f8418769a61051d85db413da15c739938290da5c2ab610f618570c3b86157f0f8f972f42be2a7612dc6a6b8418160c4b39fa85e2c2c1616eb5370821fc1a9a0a51343669b861002) (ReplayFast.packedGroup 6 0x15f10632917b419c60c233a2f8240c3c0608c50ad5876ac1816160b05c58292cd7e99b29867283054e519ab2985249ab5cc12ef3298b648234c6bcecef10bca78ca618920ce5041e859bc1346c6293a2f8240c3c06a929048f87b1418ca15f13e53894d43b5215ab0ed58302c2c160b8b05258d8c45d520ac8d494c200419ca15e5060a8785479d20963066d82b6c13b60c0b0b0585c2c17161f4b0ed5857ac123608db04a5894d4ba0627f934f382d04cac9c6298672820f418460b7d048f87b142be2f2290f0a9100c79d1f22986718596c3cb6095b06ad8302c2c16090b06858312c19b61ddb0fc5831ac6c620ce50f62857c4bb2e1e89059292a5b4853080106248339415a60875052682b35a692a7c90f889ef5c3c860a431eccb0b243d36099b0acd87d5c1816160b048582bac1a5616db52e0828dc3eaa6fe50fe9893c412ca3e34d3e4ff725c7920bb705769b55c7b5e1e431ecc87a6d8592a5c10605859dc17ee165b241b78f276392f40968e49bcfc3fedfdc9f0e4829851b926d5726c3bbb24de7e6c08c6e4c790c7b321e9b0acd82e6c1816090b0b858596c2db60b0b1e74888c56392a5c161648293c906e098ed8e4f0b25a0c1d1c9b38b96ba4cdd5e1c9849cb0b255d926d5726c3bbb24de7e2f9532347bb2615da5ad6d764c7e0c7b321e9b0acd82e6c1816090b0b8582e2c3cd6165b0b2585b6c16163ce96830a9704a8d2ff49379fa0b2528920a4f0fb687d54886dc2c98fbcadcc3059316d318838b87c6c0e0d3b05dd821ec100e160704c387e1c2e8e0cc7069387c9c2cce0d67047385f9c182e1e970bcbb0925f98208d3066985c4c2e661f730bb985e543bba09a51f8b7fd262da63e950b70830ec2c76093b0f9d828ec3c760d3b045d85c1c158e0b1706838231c3d2e1de704698334ce93617950fb9823942e660bb3162574d2619ca083d056987b0c138615c3045b8243d5292f14906a7a1924ca3e1f8352e0951a410fe6f3f0faa855fc1a6a1d7506b5972f412160c1504ad8f56352930a6168a48353de293b4490fbcb4183a2930c491118a192410160a0b0f05859d54b826c0906058582c1216087f379f82bac2bd6164b0406855fc7bce089d05646192796626d56fd24cf3a419b60c0b0b2d88d5bd4930ce5049185c94e8118a498b838321c1476173b0b738225cb7b1a249f22482ce3849336314e2482efc906efd5104b76712619dab4310af7834d456d98c498649bf30419a5b449fcc485dbba893600d381665126de7e164ef224d535cb0dda449862482b4c184a0a250b1285b5c2eee0bcf0f4f8257ca3ca1d9f4fc482985ff120b8f0576888c451b26d56ffc4cb87c438e28db75c467e26149af78905768cc9cc1fe0b8efbc4db55c3f063d9952e0951a43d36179f4dc48302c3eaa1e6b221b66e26de7e085ef5c4c339489ee72f524da82124664e08f1057782ac4daae0c1f0fc18f6642d8a1e9b04cd8302c2c1616ab0ed5856143d0a0d45040987a642eb20cd316c185ce3f31309397c586e62615ca31bcecc4dda9c19c99989867282b4c3d36159b06058242c2f56165b0b6d8245419c60aa51eea606270d120c4eff44c2bb4daadbe898427b7a26107a86890b9e87cf42d5e1e3f05ff98f55e4121ebecb44c20041502ca88d344cc69c7a6e7436c344c200515120a81048c87f3c2b5e63d56544ec984185d8a89dd78b8a243f2a082f3e139ff53c513a489042699c5c894e2f29115e8d524523a0d3b067d8221c144ee489178c89fb459ae1794f244c2934922da489cc448355c17ae63d5049cadcc4106d98898600830f502121e41064c82a6410ee17bd178c99fd42e0e0887064382d341a9a0a3b069d85cec145e1e2f1eb487bec180e0b870ff38245c2d8e08e7057d8225c10921f890558823c43eaa8d09069787db41a6a73270fc18f66419a608d30f4d8266c10261e9306058582c1836091b51986342619ca17a31c6987fc4139e73753490899bc3b461f330614829c418ba77bf38ba82fe42d9e08d304a8821942e4a1f831c6b9618455cd8109d90483004187a16d365048255416aa17810aef835344f6a52b5179a88af4da5a30910b99834ec14621d7b0fd385b44b60a0908e504d8f5482cef209849ca74c3641317f51eb493c15c4130c01061e8795412aa0b550b7b876042f0215bd0566b502398131edf32b89d05be8131e430fb69785ba8130a4906729f05d9be20c150ef2bc02417bef5f10fb69cc9c3f06f0710b64b7bc3e0130a490672a96c5e7e2abf1356bbc1c41a761f830f0f833ec188e09470b6287e24190a1eef0ff8820a4763e65ed04918354c2cb61e5b05228302c2c161e9912f76afc619ca1e1f12639555be7e393f1128b8b425776193f1852485b4cd5ae0d3b0f3d833ec10921f890fb887fc42b4a2b08e6f8f07c5ade2f5f1852482b4c17be1f6d399387e0c7b32f0710f4d8566c2d9217a504d2826a41816090b0f778a62c2bb616db05398f3a5de61c1f18524a5bc42d92d6f16f78fdbc41a760d67347fb3bc62eca349713377dbc63af60cfb174d75bc715e21e1ecb78fc1c43c3e1f832f0b87db515e20bdedd78c30f42da60a7d0b3e85f8c3fc64a76c578c3394195ac1b152d8ae9c51ee215e50bf28585479d2b4b1066d82b6c2db61edb06058582c12160d0b05158596c3b560cab061587ae5a1e2bbb1051d82a5c4a2e24c70f77a23c6107a09236228bff03a1e30a49356b834ec3cf60cfb04249cbd43ee208f10ff882a1410520885266b63dc614920ce556b89ab5c1a761e7b067d82124e5ea1f71047887fc4150a08290f7d8ec7c3c0a0a3b0f49829b569624e993ecb82b1c452e165b0bca8302c10ca1f2b112a6b5c619ca16d30614aeec414760a970b9987ccc3c0a0ad35a588e4dd55629ab1685893a64fbaa7d97162d88e6c3fa6165b0f2d8256c1ab6097306058582c12160d0b0ec585d2c3d961fcb0f95859ac3ed6085b05ed858ac3f360bcb063587ae4dc41ba7186248292419ca0ad30b6987e0c7b32159b04858592c2db63ce97838830a57762)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d99066987a6c2b360b9b058b8302c1216170b051d879ac2cb616db058582a5c3f2e3ce964f4824dc906e08d70491b81a303b30c01052483395b9b21f310458835343e0a17c50bfb959acde7e64850bdb8203c14c20ced28518f6643d36159b05cd902441816090b0b85827a41716164b0585b512345b393311ecc70b663c620a570afbaf3663c32dcd98be287c154851ecd984d1a99a359b3346f061d733663e0aed58c66ce6d64bc060c4d32f691d5c2cb61e5b06ad8302c2c160d0b066d8776c18d61f050be2b4364172a2e1f2f0d74366149216d30fff82b0dc6b2171f3dab82dbcc46e0d3b0f4b9f6d4438e609706698234c10261e932ecb82c946a7e70ad041485d9418522566cdacc7ffc3f7e094d2f3f72d663ef60cfb051d834ec152e16c73e8d78d6617f62e1f045d8565cfb69fd598fff9fdfc2d7ddd5984ca91ddb3ab30c0b0f957b566107a0ad34c2c822f4197a09e30af18778c3d6e1f0f62acd47942b7eb159053f835349c4e32772ada834ed12b308870f8b9e3db62b3164d049c82005859208ef683085d3c15da6d570fc1951a4de7e0b7f069a8268d14b2363106258292c2c960c0b0b058242c3cd6091b0f0585eb4446209f11174875d314b31f556e2c888c5a4b3080b05058302c2c160c1b048d85eb42e12082cee2cc33943aea1e6b06b582dac1816090b06858202c18961e1b04ad8212c2f5a43050ec483054bac19859840083394107ae7997dcc87e5410aa0c55052a859543bae0af7041785a7c147e0b010f0283394a3caa5c10b6f8277c2c9ad799b11a87854b1ede799848c8573c3f9e51e54b447ee667ad2e398ddccc355de4121f56cdccc5abd6891eb998676b512357330801057687d549a1e15890eba876c49ed1e3998600830f54892f1e90f2a8255416aa1e7d05eb85bdc3c7e1d810bc0856f4177ad999042699c5c1a760a270526979d43dbdd999d60c9b55d63320aed0f6f995c42c2253b0d8ccc213d98128a190bfaaaac4a2720c11760cbba6414ddde998f8e82275ec31ee9984008339466fab4b104d1bac643c3e0c651a208596c3cb60c0b0b05824ac13d60a9b0fad8336c2dd61f9b1e74a92643eda1f5505efb326418ba31670b1187c75c1320b750b9aa42642d01cc998524879b4174e0a3b0fbd85d9c4a0e2d9ad24ce826410021f6d0faabfc65c1320b75059a982fc2e6a1681484c827343f321efcc84cc56442c19e099863aa3c6341330c230b1189b4c4e2dff19841e82b4c3ffe1e730bc9835743e0670bec78cc20041892178d2bd387d442d020ac9044e9d29b0e3353e7138b8564c4da62b553ea07ac663d260c49067285b4c3c3e0c654e0c832b42ca61f555b0c85ccc3e6654357b0c85924113a34410b2d8796c1816160b0ec5824ac2b5617eb042d8336c2c561eab050d85d6c3e9a3ce918b3b846416ea0b35305f82a344701e119840083394806e16810ba09d29c13220c2d06118244c3e4a16c5182f7d8672cd22c5adb0cc2924152e16970acb828ec3c7608bb0fbd85d9c1a2e0bfb042487e24ef7e2372c50cc29242bbe0d4d27139b4b41a762d51067d83045d8321f8920fa828c338331f6d05ef7b0663ef2be88d60cc7e0d003267171242834ec120e0a270f8b833d419a61edf1ecc87a6c2b360b9b06058242c2e160b8b0b2582c2d39621e1f700cc2bb4446236317e986006610020d4d32b88577c14863d990f4d8566c3b360b9b06058242c1a16170b05c5879ac1836165b05ad8592c2db6081b05858f3a4159a1f5562f487d3417beb2b16af48213c446236310576ad0c43aea17350b40876c48246082d0f8e8244babd30c110f0fae9c4906e0a6ee2f4c7db41a6a1d750530888c4906e084f7104829bb93d30d3506768adb3e3d30c01061ebd9a411320c99054c8355c10ee16af0ac082e043b7a17bd6f348213559d20d2f73749b55c3eda9b68f374c3534169a1e2f051787d547b321f6d069a87a6c2b360b9b06058242c2e161e6b0b2d85b6c16161d751e7482984446248370f47b8a24199dace9865682b35e1d20b5d0b29b05a4daaedb6933d787a3c10ea0c110b9c85c1c147617c7055382e9c2f6a2c18f874fada4daaedb690f47b5da51ed2175d060885ce45a561707051d87d1c11ca1f796f4463da61822fb6963b485ce3aed30c117db485ce414dac7698ff88f87c110dfb69860895b5c2e71db698576a6da6169a0a2ef5b4c29242da617a30fc187ce42e0e1f0704438321c14761e3b069d85cec3df60b870fa387f9c152e167b0ffd85b1c11ce0afb044b85ccc11a60cd30bd985c4c17661795162587774105208e505368768ce2ea15d10ee8856a43f121770e0b4c7e0c11a60897183f87ce3bcd321e14734828bcfc2e1f837f44639a615867e16fb34e90a540d2084d2a0e659a679d23c41066d699a618920ce505698248c19c6165b0f2d8356c1816160b06858312c2e96166b04f58336c17b60b4b0b758776c18d68469057282a94194a1fd305648257469de1f5104b485e3419e216f10f5a611a618920ce50569824543cca09652dab82b243fa61d91054e87ca43b9a160cf034d2c1419c5a069a8f2820dc2bee1ebf67d4834241822d0610fbca06239f530c4f049cb9ea3ef530ae30b718308c2c467768f3d4d50754b826f3f045f832fd375208ed36ab66ea619ca1f836e5494c14a9ca6c251883a31241a7609ef0f4b8271514920ab90b5c85d65a552166f04d18247c2be20c6547549f29c3b52a1a95cd4975842cb63f713bcf6e6a618920ce506448248c19c6165b06ad8302c1a160c4b06359755c1591a1a9841e8248c19c6f2290b2d82df41816745f0ad58780c4a698ea98400833942fca3ce93efb8336c15b616db05c98302c2c16090b3a2f85aac1a561e0b3f5b87be42b622440e954c3004c12e0c39243a82504e06e1fc10b6899213b9530a4926daa62a47d2aff49061d858ec12760a3b0f1d834ec158e1767058b8259c3d2ef329356b662a619ca083d18838b87c6c0e21c7069d8359c11ce1e975594859bdc65209a34d948247c3d8a) (ReplayFast.packedGroup 6 0xa2704f393b9c13ea15f5055c85f54ddcdcf85849dbee131f0b1fff062b87b5c2e6e57bf47bc9efd4f7ae1f83603c7ee16144e09e7497c76e163ffe084d51c282d343c1dcb858afd877ede70b0d3b0b9d8279c742a4ee7121b68e163ffefd8505a687cdbfb0b1fff4ec282d343cbd9d8585a687ffc3dfe15ff0b9b8583c3e5e165f041f85f150b09a5858af8823b5baf185858fff825343f7e3d6979428253c14321f050561b8d655d0ad185844a85a5596b268ff042487e241a76093b05838221c13ce6a36d742c3004149221c7146d8c41d4d1276b7304b926d410921f89069d8234cdc6e6937043d825042fe28a85d168820a3e50b0ce50fffab7e415861f0571ac9786d210af8853eda8c41c1a76087b388d85b4c3ffebbf93856b42142fdefcc106698234c2e262966fc42c7ffc3d2e099727bf834ec2e7609e71d0a890dc2fded085e9fcaf413210b0ce50fff8785413ca0be51b189780c1896094b060585c2c2cb609db5d82822542d2a7db5358d87a5dd7f20d3b405082dbb760b16d30fff8871c620e0d3b043d87a5dd7f20b6f304b8234d060a1f7377c09e34b060b0ad323af85b4b7a0b0ce5450285bcc2bca17e51e748d81c438e3107066d82b6c2db61edb069d8302c2c16090b0685821ec1456165b0695876ac3c160c2b5dfc9c2b43ffe171f5f0288d5c3d7288f0df02c298c12c608010524820f43ffeaa050b4087bc5340a0b6f16b685d9416ca1799041491ec4e36e745ecd02c5d443db21ef8d502c564417321678c502c7ffd840a7db50f4b834ed0142ecd905b770816620e0d3b043daefe4e15a0865067287ffc2e3ebff95558944e5356265ed3eea8596c3cb60d5b06058582c1a16174b0b3587dac19b60bdb0fcd8776c18d67b574c588245449021f2511b3ae2c37ff30ce5049185c94122a17ab0fd5831ac1816160b068587f2c2c560d5b75248338c2f32ec40ddfcc2c941a2a8cc144407afe618960a4b06058582c2cb60d2b6ac074fe63ffe1e9b0acd8302c12160a2b0b25820ac2db636311e74a5be35bf30ce5749c857145a6e86f9466c8db643d36159b06058242c17160a2b0bd58596c2bb6164b041585b6c6c62ecd906248339415a61eb90491a6625b3120ce3057282b242d460c691c7087f4c2b121f1d0ae6856cb2df3171f06728248d73129988c37ccf3a419b616db06058242c3b96165b0acd8db64b3ca0b38d97cef3e501f20abec97cd3b9dc0f215f50f4a9745c3faa318ede7cf13e521f20b9ece7cc7f1599b1ecf98ec999edb59f30c01061e87ffc3caa09550acf87f7c187e1e193e0b713e63fe69f38c27cc2f946c620c4b05258302c2c1616ab052d876ade1f3a279613c8250ba1f31ff3729c643e701f217c5607c683e616be8778e07cfade4ceed80f9852485b4c123a0d1d0f0c82d3566f2fb790aee63de6132a15953b8ba6de3aef30cdf057fa1de3cef3093b04f393b9cc2b587798f0c9e85bf6f317671b5193b9bb6f30d050bb766de6172a53f4f5bcc29242da6cb798492834943c327836d9bcc5844169a1f0528df85d9c11ce0a3b069d830edc0f1dd7984008312419ca0ad305d887a241716178b0fc58302c2c16090b062585d2c3d9615ab0f4d8336c16961eab05358286c3bb6086b1b6c94e5d6cf20ae50b328299544f21fd3056494f9c193a16133dcb828b42d8215d4db3cc312419cabc790569799e63d36099b0ecd82e6c1816160b068585c2c17161dab055582c2de4f30885040087a2474861db111bc689e617627eb6e13cc20f412060b9304626f1e6122a2481129a87c943fa64e7735cb82b23e8f3484d0fe96d1e6d32e3305129a651e6771a338d28ad834ec10f615fb57986e1e67b326a1aec3cc5934906d98799b18888c550f30ce50f62a8ac310f30d3504d18338c131a1e23140e781e61802ebb9061e701e61802fbb9061e7fee619ca16f30bf28305479d20cdb0b6d87b6c1816090b0685828ac2cb61e0b0acd830ad1771fbb98b088e6041a76093b75dcc221c144e09e72ef362ee6187a16d36a5c87ef410fa0bc30be1826f42f8a1e190f82af2e4137e3d99350da22e4169e0c11174e821341a9a0acd063f87db43afe23570fb7b06e41876093b051d834ec3ef60ac7063385d9c2bf67a411019aeec3837308010600829243d721f6f455c834ec2bf67a412b6985b2411f627450ac8a23c43c7616910b4087fbc15761dc70490912fc186a277104a062ae619f616a70fd39cbd4109208cd3d3782024897e88f10ff76f2e618020ac305a68584463020d3b049d8221c144e6dd6ea5cc30f42da69f39053e85f8c3fc61e19785c87d3c2f8a1f0521f6876fd11732231605c7c2e63f8a2cdd058b828ec187648e95d60702e615da728cc05cc2ce41a72080137bb820f33e7317c5419c7bce63ffe1757053b85f3c2e5e08af0f5782ebdfa72f3390ff985f150672176d060e8587413da0a2f0f47a8b641a5df3398562833943fe683390b0e87a3c3d8a09cec19cc786527b1fd39d69c87fcc2f8a1e190f82bee635a73176d060e9a86c145df5399562834e4fbcea248ca9cf0b24131de5398f0ca94e63e0a70cb4c2c614e618020a490f98822c4c10a17b6f49cc2c2c458a5138e49ccf5a5fc7209d7047b8573c2d3e1f5f0f0c85f143e0aa448ff1cc20052d12f6390f808244418ae1eb75e6c820dbec7308010672820f520720ac5040ab48e410aa0c55052a859542fae0af70f7b828fc1a7e1e1906a692ad3a473b8390672a70e43c321f053242830443cae1ec5056b670e619ca1e195a1cb50e43d8a0b776e6c6d0e63beeccd8ea1cc30041492dcd90f8287cc41162566b0bdb6e0e6107a0ad304f18578c3bc615b70f878323c3c321f0562ac640e7ffb215b70647878642f8accd8ffecc2004107abbd9042a8315414aa16550beb82bdc3dee0a3f0580878641a9a09df0be2b5e6419c9bbd9d5ec82adc161ebcd90f5f6af6785b21e1971ec877dc186e17c549ecc7c1530b1e3d9c0ec835343e0a17c50b1b9921418221e5766ec82bb4a68dcdd9856985b4c3f06)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8e5540a829f42fc61fe30b19878cc151e1dff056185f143fe60c1d0ba9a6057f68a41bf058b6a05618021fff6072b80542c821e0f0b87b5a93c02b1fff7ff2830fc127eb864fff2f339557c9bfe58ec99a65bbfcb0cdb3b738302c17162cb6e7f2c312419ca0ad305d8b3a043d1208a50f9282e2c3fa60c0b0ec987a8c18960bdb37df6af9619ca1fff0be2b8c95c9ca0c1d0ef68797c12fe16110f82a67942dd209e51b188312c1496094b06058582c2e16165b0bed8276de1ca0b6f0b8f82b4c1346ecf917b4667963ffed1e505b7b5cc5cef20d3b37ffb8793a3cb1fff40f285c7bc3cb1fbf0626b949383cbc9815dfc6079619ca15f10632b8b95ccf2dae54772bb3e5cdc98ee58672824559d0217ab0ed89eb5bcdcb0ce50569a9594154a2339220187f4bb5cb0bdb0bed87f6c1816160b048582e2c141608ab05d5bc9e3c5cb0ce5056982ec59d021e89045282e2c18160cdb05edb0d9399cb16d30fff82ccd4f4a09feea72c7ffd674a1f7ef272c7ffdc64ad325060e8253bf1cbacf9597c6e3963ffe16bf0f6f826fc157e1df70edfbed93e1cbe779069d87ffcdffe65ed0fdf683962d6eb164e072c7ffc141e1fdf0fbf833fc2dfef7653993ace939ecb1e9779c28265beecb0ce5350d87b7c137e0abf0517820dc3c0afb65de7ca2d94109a0d4d045faaac4a272dfa4c5b2c5db526ca095f350d8767b26cb0ce50f02a0d9346cb73270afb70d97d9f21fd2c1b2dcc9c2bee1ebf041b8cfa41a121e190566ad59413da0cbedab2c3394195a1ff327939b90b4acb0ce50569826c42d4a1e8905c58302c3e5615ab066d82214872e3360d8b2c300414921fff04208310412220891064885f2414ae09d70f9b82adc2b6e1db7533285db5ccca0875350d79996183a0c36d332c33943c0aea65042682934186e161166a27a997e4ca8a650b1b72997334a0c36c532c3535fa89f2658bfaaaac4a272dfa52cb287fcc3c320aed0f2b87f14afaddc6586089921338cb0a490b69b2de589f1cc658feb827dc2b3e1fdf6a32c7cfd89f19465ec3287f5c13ee093f0f9f87b7d70cb0c1d567c76197bf4a1e31052b87ddc181e886586878223c2bee0c1d7da297afc3fe60b4d0f0c975dceeae5e16efd2c2925134a8ea547d26be96143a0a117da263e962da6bba5069982ccc2d6e09bf53d2c30743c3217c50f82a0493774b0a4965d287f24186e0c1d4cd272e97a74a16ff055face96183ab2f8e9d2e0e95ce8ac4f94fa2858443b7d83a58bb68307413da33e9065f8d8c5534ae52546d2d3c9c19c9f5a58f278287565f1d5a5f3a2be694169e1619050885f14e37df9a5e27cbed1414221f4eccd2c76ddd34b161159a26a69619ca15c542926269619ca17e5060a8785479d20cdb056d8302c2c160b8b0fa5857ac123608db0524a5a951d4b0bc90b87ada963beed6a5860eb8c932d4b08010624aca94186ec2a50bb6827b467d25d1b065f9cfd4edce5d032d4185a03654b0a49060eb0a943f9216b7719270a97ce8ad7457fdc7f29619ca1fff04ff877fc3e6e160f0f07822bc3cbe0c3f0fbfa8c942de60c150f0a8f3a419b616db06058242c17161dcb0f358566d2e4aef25043aa42962c221fff57a285db43bda5d1b04bf9cfd4edce171ef792c7ffc2d7ef5390be287c158592fa4905b765c963ffe094f0fe282865a64a16bf29a385db5364b0c110f828a36c6c0ee35921439f3fc2f29d325843a87875c64b16117da268c963ffefd59043aa7494129e1e1d6292674966c6216110fffb83142eda1ded04bf9146d0a4ae525b2f69f45c8bd9c5258508b83130a4b2d3729c38c4ddef51d925861e85b4dc18ab4c50fde82f0c2f860d330599826f41466fe2504dfa04963fe6bcb8ff12c3394b2ca1ff34812820542dca1de5057682d3da16265ed3eea8596c3cb60c0b0b0587d543eda1fcb049582a6c3eb60bdb0b1585bac3f361d7f044f85b143fde6d750642a90943ef2ac253d208f02c7979ac25853882694109208fb0f1d8791c188a1e99347b6909610020ad30fb78268d340a168174e287f4d4932f61912c5b7a642f62099134a76409615da0b4f6858997b49d327dd55a58a6ac4159a165b0f2d8256c1ab60c0b0b058242c1a161f550fb68762c2e961ecb0fe5824ac3e56166b0fb582a6c10b60bdb0b1587aac2dd61f9b0eed82f2c18d61d7f7a62b27141346089f04008339415a60c654d0285a05d38a1fd33e20a1c6410e2f61912c587c941322305ef4e2c588c3e3a9098e4e2c200418920ad30fff87ae43ede089f5d62831d5cd8a1ed30b1194f9c3e3a74a70b40834842e423d93056483574c0ce178cf362c339415a61fd311cd85994dc41bac5840082dd4126a0b35305f85cd42d0217d906a0a8b143fde1e136fd868b1618920a850442ab3143d2639e305a2831a417e1acc591d3976041476bbb0fa62cab150171b4c5ca62b53163fe64184ca62c30f42da69f452cb2a23143fe6f1e90bf187f8c94ee0aed0fa772316d4ee0ce4c462c29242da6b0c584928349415be7836f062c7ffc13fe1dff0f2f87dfdfab2087557a267d1765f2fb450edf6bd163ffe09ff0eff87dfd668a16beeba2c33fc2dfeb2f8f3a2c7ffc3cbe175f056facbe3f68b16d30fffacd1412661db70547877fc169a1e193eeb6cd163ffedb855ea28209411ee165f0fafbf5162f8ad0f8dea2c7ffd9a8a15b70647b5de42bfdcd458fffa9514156e0b0f507c87bfb2a8b775705db795163deee538d2a2c7c147ad20c010524af91411220c9104c085f15a28aa245069d821ec1061d145841885eec10f60a3b069d85b9d408ac844df22c7ffd1f0ad2450b078783c3e5e1e5f041fb3e141a7615fb0f4b85f14fb6a5e7f05618a36c438eca4504a783135e509ca45bddb821243f126e37309b749161492b2f90ee4bf113448b088705138279cacfdfc458f0c87fcc2f8a0c3d1efb8ed141a7608e70f4b8cf842fba0ac317e4827d42bea2485058b82ae42d720a3b0bc18300cc7d9c845a773830f4178e0a271d0a857d418061e34d022c30f4110e) (ReplayFast.packedGroup 6 0x57b705ed7a9d6596e622705c5a75641109f275841ea3b95bfcae475165b82e2c2f161f8b06058582c12161f2b0ad58286c10d60885613c9d17c16fa177d518a791d619ca0ad3543a8302c3e5615ab044285d143b263db0d43ac200417161e890ed889fe42e420ce5056982a9474f2bfe50fe97fed610020ce5041e82b4d9b6a09e505f28d8c413d20c4b05258592c12960c0b0b058242c2e161e8b05c5828ac2d5615db0ed5832ac13b6c2793a2f875f544f208850ba28764c3fa65d6528db82e443b620b411d07736d619cad5b504f7b22554b09d5b5852482a15cd6a1795059287a94134ad6b50b37a02841a7615fb0b038261c3f0e0c170414826e42da2aa510efc830e43c12097b0abd82dec14761e3b0b9d85c1c2c761ee7555a75ad619ca0c65477279ad6158e16c70f63828ec1a76173b061d85b9c110eaab59f4ab3303956b17c5748a62ad7c96a16df060ea1de3a56b16df0ff9a7ce42eda09ed0b0e8777c3f1e1e19665a8277c2c9a285ce65ac33941a9a7ae30f628587ba96b09df0b2692ad3c96bd8b50600829243f021fc905aba8393b16b0c010524833943ffea7d50b7985f94182a1e151e748336c2db61edb04ed8302c12160d0b0b8582e2c1456165b0f058566c1856094b419a859043c620bc9062b831dc3c1e170f054787865666a176d060e9cc9d71c9b335c99aba6943bed9335b99387c142f8a0aed429c60cd7786a087559309cc9c2edaee350f0cb94d42da60d330599832dc1a1effb8f29af14d4e8c67bd6e29ac5b4dd26a89350f19824cc111effb8f49ac5bdc2b3e1fdf45dc624d7a26a1f770607b0b63a26b0a490b69bf8d51772091d068eb0b53fc6b0a490b69824941a4a7836f71ac7ffc13fe1dff0b9b8583c3cbe0c3f0fbfa88d43e2a0a9504ca85654bc360a19244d87bec2bf6094f051d834ec19da0b1704f39356412fda2358fff82bb4129e1fc54d926f0d63ffe943504ff85cdc2c1e1f2f061f87dfc2d7e90a57272650d63c32b8350fe782cbc155ef835e68a830bb706bb0350f6b82f5c1a6e0cb704db820dc183a7a16d81ac30f5806a087d0687aca94137dc035cfeaaff54183ab8e4dfeaf0a943e7ef8e4cfeac7ddc2dee0c0f0447857dc183a0b4d57d2b2a552a8a5616d3eac20043ffec3d50440878c43eee16f706078583c1a1e088f71ea857dda7ab0b4d060ebf513c7ab0875754a9cc9b87ab0c01052487ffdb3aa16410ee482f2418ee1e0f0b8782a3c3c32b6a5043a9a86c2eda1ff3057685edc3f8ad438eceac30f42da61fff636a821f41a660b33065b82abc13fe1e195b2a821d4d436176d0be282bb4169eced50f82bd9539dab084d06a6831fc97b2aab1289c87c141822d924e36ac29242da61fff5a6a824741a3a0b2f0fef87dfc2dfe1e197a6a821d4d436176d0ff9b0b563bba17670473828ec1a760c3b0b738221c3e2e17c53c7b7d357a9ca0abeda6ac7ffd36aa89550562ba3543b9e1f2f0ad7a6454185e1e19486a7a357eeaa1e19506a87b5c136e400d041ba43563fe60c1d529c683571eaab8e5570a85db598ca0a490b69ac3143fe694556e6c63d5610eae914fbaac7ffc3bfe1e5f061fbf56410ea0ce50fffb8c943c3a711b04a766d563ffe084d3debb5954158a99557eaa877fc3cbe0c3f7eac825354a2a1fbefeaac7864169a0d4d7caaab8542edacc655aaa82b7d38c9b5558ff9a955417a2e4554c2c695570aaa167f419c615563e0ab4c4fcaac22fd556251394a32665563ffe1f2f4c8a82d34185d8955e8aa8773c155ec254e8aae85542b3e093f612a685562da61fff6b2ab8454166609ff0f0cad9543e0a17c50576bd956f7a60b4edb2af3394137dd655f7cab41550caa091906abb54530cab0a490b6987ffd84aa092506928773c133e159f0f2f82b7dc22a1e190ff985db4f1a5c2558fffb8e543c32ac550fca87f3c3e7ebf94d62af11542b5e0b3f708a87fcc2eda9455beebb91562f8af2151f4a71156107a8855055e87fcd3e72176d0b0e83074fcc61f8ec42af34552d128b65627c7415610021fff0440832043eee160f0447afe57c22a1ff34fcac5db53e71ef95840087ffc109a7bd763ca8220410ee1f770b0782d350d29c795fdca82465aa29fb958ffface543b9e099f0acf8797c15bee1150bb6a7193672b93950f0ca7653272b1fff71cac77fc3e5e083f061fbf565c22a08756c8a676561002083d05a6835352d12d195708a87e5410aa0c55052a85954167e16df0aba87fcc3cd61f050be29a61c18164ab517b887e3ba32b176d50ca82cfd89f1a1958ff9b31959d2ac4f9061e85b4c2fc61fe3785c87d3b9d2bc4f90edf859fc19da1f050be2a5314bc9aacd91f4a61a5610020c810b7b8223d46caea958ff985db585b1ca958f769ddddf689f295a95f82003652b1fff7da285db5852a1e190f2f70a563ffebc950f0c8583b792b1fff764a878642cbdec95867287ffc3c321737041f8253d612a171f0f62bc2542fde8495867287ffc3bda8d1504bfa96142be2c8958632a2257bfcacfe4f84af2e14bc35b095867287ffc182a3ce90ef6825fd012bdfe50b8f7fc562da61fff478a85b4c3ffe1633538a877fb1e2b97150699827fc143ad5a4cb8ae14543c3afb44d38af6c54143ab315558ab8c55f689db158fa78795c2f6ed114d58ac29243f921e57050ebed13662b1fd704fb87cfd2a29e3158b7fa1453462b0ce50569831942be225853113824543b621d937a3c7345610ead6a4c68af53950c2a176d59a275456105eef38ca8aeb3e4143a084ed28aeaac4a272fca4c28ac7ffc141ef5a50fbf764562edae324cc8ac21d564c1e915861e87fcc183ad115053ea605459b9d115dc32ace93222b1e110bdb784563ffe8615043aa9855bc2a6a1b0f07778563ffeae15350d8583b5c2b1fff779c9a86c13fe1dff0f2f830fc3efefd58d30ac7ffcd4361736c30ac7ffd142a0d5705eb834dc2e6e0cb76b52820db142b0939590a7c85759b22cdcd90ac7ffd782a1e31043b87ddc2dee0c0f44328583b782b0c3d0b6987ffdde72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacad0be487cdc3b6efd44d656c7ffde95a0c3f57167d2b7839a0a4d5016752b6187a16d3043e834cc2d6e0a4d5b2a7e2b6187a16d34b96821f42d860d330b5b85c3d815ae4b4d856cd8c42c96090b0acd8f6656ca9c0ade672826fc7b321e9b0acd82e6c1816090b0b8582e2c2c960b0b700c8227b2e5b0c3d0b6987ffde05ae92d053e824cc3b6e0a8f05ff877fc59bae4b5058b828ec18761efb1ee0a14b57a5a0875340abed137a5b1dbf1ecc87a6c17360c0b0b858fa5417161e6b058592f5c4462167f6462aae630a5b36310b258242c2b363d9950167a4b618020a490fffbf8b42c8215c90ee48783c161ea12df25ab04b7805ae3250efb7f8b63ffeaa2d0f7f830fdc96aae2dcd168f6643d36159b05cd8302c1216170b05c58592c16161fff700c85c7bb45b3e9525db668b63ffee3250b5f6a8b618020a4960e68310411220c910be482add62caca650400821d47b321e9b0ecd82e6dfa8a0c0b068585c2d92720d4d0f358306c10360b0b0409858dc4462c9e90fa682bb43eaa1d75325f820b3e05b1fff059b8283c3efe16ff60e6680b7d22a1dbee016c339410ea0a4304218790c7b321e9b04cd8566c3b360b9b0ff985f141816160b04858342c2e160b8b06a5879ac18360b5b064587d2c1396091b0b258206c161691cd11188d8c55b9a176d04f6a61e568628c0d04076b737eb9a084d0f0cb1733eb9b1e1962e69bcfc1a9a080f64f485fdb8b9b0ce53b35820041892eb990fa68203ce47e1fdd0b8e82bb4a24676bf3816647362f6e16190b0eb50e3839b0a490b69b0334123a0d1d069b8303c165e17df0fef823fc15fee4b57a6a8290c10861e431ecc87a6c1336159b05cd87fcc2f8a0c0b0b058242c2e160b8b06a5879ac18360b5b064587d2c1396091b0b2582c2c149a94cd0f27858642c3a84cd0eee65336446236316466aa335099b17670473828ec1a760c3b0b73a2563519b1e190eee7233619ca176d04f6a61e568621e7f6a2485b955019c0cd8400a7d3415021fcf6fa6e6455f0699f4d841e82b4dba9a08bd04f18578c3bc61eb70f878337c2e7ebd4d0adf87fcd569a174f0b0c8587539f1ab4d8be2878643e0ac5590bb6827b4e64e0b7f4b98888c414ea1675692c6f536183ad778eea6c20041892f64d0f8082c442e221f110f6b82f5c116e0901725abe535a7aa0836fca6c339410ea08431ecc8790c13361ff30b0585f1413960d2b0af58786506721f0504f6aee643c6ece4d0b318f8d447620af8e726c268c1a6a1d8cfb26c20f415a6878d0b9e87b0c13861dc3048782d7c3c7e163d049eb2935311a0d4ee526ec9343d7e0c1d487c6c93610ea1ff30526824e53e72c78d0bb6827b42afea84d1118a513419c6165b22f68302c3d96092b3ac36513619ca15e5060a87854b97a2cb705c58302c4b7216d5221b6a13619ca080b05058782c1816160b048582e2c15960a2b0b2d8272c1a56164b1eac9d61c6c6215e50bf29cfd419f2f2950af887a2417624846e3c6f6de53731878d852485b4d8b1a0925069287ddc133e159f725aa5635ab1a3d990f4d8566c17360c0b048585c2c1716164b05858d8c444621e193c1b85db550f20a1eeac6ece94173d958d8bc7858643fe654d2e2c6eabd410eab9f55446b6235c96a3d990fc18790c3d36099b0acd82e6c2f8a0c0b0b058242c2e160a2b0f358596c1a5615eb047585b6c16163ce94b46a6234109d968d8ff9829353f2a828d4f9c87c1413da161d61648593c131e0d350400875d43eaa16d52e1b85a04134617510ec660a3614c21e194f9c87c142fda161d61648263df11a1db9241b8dda4149e0a3b281e90cf488a648a2fc46c3534906e0a4eec46c7e3d311b1ff30b0ea7ce3511b08010672820f5c21a1f95042a8315414aa1655695a87e0c3fe617c54686a943414c209750f0ca7ce43e0a17ed6d868277da96a1e151b1899d5418963c8137f276c361a9a5e993ee19332c18de433d04a88268c88a61d8d2451827ac2bd60beb051d8302c2c16170b051582b6c2e563768c686c5db43cea0ced72a28777dbab26f3ed286e7ce413da1ddf0624829343aea1e6b04b58302c2c160c4b0f0d9ba5414365ac320ca7843619cae4b51ecc8790c148608430f4d8266c2b360b9b06058582c1216170b0f8582e2c1a960acb0515879ac1836165b05ad8322c3e9609cb06958246c2c96082b0b6d82c2c6c623ce91118b50343fe69f390bb6827b550f2b43105efa3037a89216e55a06c29355019d40d8ff9a10353f2a0801159883123081b0ce5056285b943bca09c50f62a7fd3501b08010624b9fd4741eeff50ed8826c417b216810564822d43aea09a10b668b1633feb9f9545fa7bfd610020c491d07876c41362168105648354441d1e7f5840087c2413e225990b4085b543d221d753dcb826b41226082cc5fae7ce43e0a09ed616482c7c1002e5f50f84827c4bd2e25990b4085b542f5e34f10f4887704f72e0bb93d5f8293419c5e5f5840083124741e1db104d8ad50373eb080106248320412620d310b9885bddc96a3d990ff987a6c1336159b06058582c12160b8b060d8246c2db6eaf54f9c82b4c2eda09ed1d0787fdc14ea16750be685eb43b5a082d0f39832cc4181eaf5b3c9b0b6355ebb2f50afb87fcc183a9f38d97ae4bd5a22a1edec97ae2ad43f06cab50b6faf3e42eda33e9068485f1412721e190672a13d4182a1e151e74827b4197e9b293b738247b09eb0ce5041e82b4c3fe609ed065fa3694123e15f10f82bfed410ca0d1574ba82f946c620c4b05258592c3c96094b06058582c12160d0b0b8582e2c145616ab060d8596c2bb61dab0af58782c19561feb0615833ac13b6c2793a2f87df416fa1d7d0bbea89e4110a3a430ba28764c3fa65d65045f835345ada08010f6c8268c2d020ce30ed88e83c105a0a61107e85ab4999609511cc47a5d712ea09ef444aa961312eb0a85793a859bc2eca0b65052482b4c2da6dfe54050834ec2bf61e970bcb820a42e661f330bce892643fa61fc30ec9ba9d414c294790426bb3e42d46) (ReplayFast.packedGroup 5 0x1e9b04cd8566c17360c0b0b058242c2e160b8b0b2d857ac2c9608eb0b6d82c2c79d21fff6d0e825fc17da094f4c3c85c7bb43bd8792e1b8293510f20ad2e50ec33959cda0ce5490e826dd2cd9921d8672b087415be966ce10ec33942c3ae7ed043a827b5283a1f4f06a7b073532da0a050b0285f152a71941d8672820f415a609390be2ac0743d8609c30ee182ffc2c7a093d63c6858159499b01d8672abfb53fdae10d7bb2828142c0a3d996164a4cc412dd9fed8bbfa4cc570f1afed867287f94102ac1cd725a85dfc71b24676f3f6cf5a5839a0c1d0edf61fb63ffe16c3065b858fc2ffe09ff0b0e83394169e1e050672b92d523da996d05218210c7b32b0ad0f4d8266c2b360b9b04f68302c2c16090b0b85875fc17160d4b0f358306c16b60c8b0fa58272c1236164b0585a4cc513db9879111885b94138ab40cc8f6c3074137de1ed861e85b4c3ffe8a6d5c76821f418fa16c3069982ccc2d6e170f0b1f85ffc13fec86d05a78586575da09bf0508bfc5375db996d0be287c15ecaa084d06a6831fc7ad2e4b57fdcb42c414863d990f4d8566c1816090b0565828ac2cb615db0415920dc19ca0ad30f5c8248c19c616a30fe982a94a7ce4846dc76c7ffd81da0a0f0b9785f7c3efe0aff7816b21b4140a1e4f0f0c82f15a989c0eddfb6a03b6105e1daf40d66fdb618020a490fffb2db42c8215c90ee487bdc3c1e0c8f0547b21b42f6e16196db6877dd222afb44edb6c5f143fe691cd0502a14e396db1fff74b6857fc3bfe1f370f2f820fc187ec86d04a7828643f8a0c110f82b8d65a30a0c0105248c41c51b60d3b042487e2410f6d96d06b485fc591a26484ecb6e2a141491996dc43683393d2db0c01052487865bcda0c410448832442b6e1db75f3687c142f8a1ff36e326f9b7a8da1e56ef36c7c151cda159f0b9fb51939cdb0b3f4b36639b6149216d3586285f15ccd9966d8f02b0733ccdb0c3d0b69b29b43dc617e30ff187fcdc8aa4a776a3687d3b94db3d6960e6629b610020ce50fff87c0412220c5706ab87b5c17ae0d370b9b832dc136ec1cd0502858143eaea86d7cc4820dba8db0ce50fffb21b42fae1ef7041785f7c107e163f059f87815ec99a86d843ab8c9390db17c55836621b6120a1e43725a6c1b619ca1e05041e82b4c3ffe81ad5bd6a3eb42d861ec304e18770c156e0b0f795663eb7c96a1f836bd66deb619fef02cebd6c300414921fff75d6859042b921dc90f0785c3c151ec12cf5d6c7ffde75a09ff0ff9bfab3e75b16d30fffbfab42de61d950ff982fcc2be61dff0f9b8797c187e1733054b87a5c132e0a3b069d85cec2e0e093b04f3b86b410ea3d990f2187a6c2b360c0b0485b0b242f56164b05b78d8c49efeda2cf0d6c7ffd5e8a72b50b5f606b62d5eef38ff56c300414921fff7c56821358d5a16410ae48772417921e0f058785c3c151ea12ce356c20f415a61fff6a56bc0b5855a1ec304e18770c156ef2ad85af878fc17fe163d049eb29343dfdc2ad852487ffdc96a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ee34b36857fb64bb1fff650e87bfc3bfe17370f2f820fc3ffe09396c8e85afc2f8a1f050fff877b415861e1d04bf8253c19ca1fff0b08a9475ad3a1605725aa81742de67db567b285c7d366217ef0632857c509f2e2e4d02ec33943ffeae9d388d833943ffee59d04f282f946c6209e906258292c2c96094b06058582c1216170b0b558296c2bb61dab0bed832ac13b68981069d821ec2bf6ef810b8f82924107a0ad30fff857c5e1f2c27944ce9d17c3fa61d7d0f999759460964fbf0fdf79677dd3a0ce50569a7a7418ca15f1424ab6b951dcaa5651ed8a267618921ea30ec9835cc3cba0ac905258592c2c16090b0ed5832ac6bdd9e9d8fff85c7bdd3b1fff404a6ba7619ca1fff060a87855012a3ce8eb4ec33943ffe0b6f4050834ec10f616c70f4b9bffcfb6a1fbf0626878141246451b725aa8a743de61e15624e68a7619ca083d518e9d17c3efa889d067185a8d893a0be51b188312c3c960c0b0685828ac18562d6ce24ec2b4c2da61fff60f285e542eca171f0b99b7f94b435889d84008312419ca0ad30b2d8796c12b645ed06058582c1216080b062585d2c3f961f2b04f58786c3eb60cdb05ed858ac3f1636310f5c8b5b464aad989057282a942e4a1591056487f4c110a16810b519ac04ba05a31d841e87ffc3c06160306718596c8bda0c0b062587b2c2b56363160f285e5410cab4790b8f6947619ca1fff0b74aca55ae622166ec8ec33943ffe08750be287c1585920b6f0b02b92d47b32) (ReplayFast.packedGroup 3 0x1e8504f88d85b49bb080105428307c2be23a0f0ed8831642d0208b50eba87d5417223448d86ec33943d8a0c1ec86ee0b053e71e0dd843a830742f8a54bec06ef87b42eda9f5d06aba03b33ebb0c010524833943ffef95d0fc0824443f9217d70f9b82adc2d6e15b758b283074186e996d05218210c7b321e9b04cd8566c1736161d04f68302c2c16090b0b858795c126e0b8b06a5879ac18360b5b064587d2c1396091b0b2582c2d2662363144f67e57618020a490fffad9742c821dc905e48315c3dee1e0f058785c3c191e0a8f060e877dc2c3a09ed0bdb8203cd4360ce560168f6643fca9330db2ec33954cba0cff0f02bc0b34cbb0ce50fffa6974187e093f0f9fa59b334bb0ce50fffa1fb564ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89dd0f188232414ae08770b078343c111e966cc4eec312415a61fff406e82094184a16250b6b8275c11ee0bcf0b4f87a7c14be165f04af8357c3ebe08df04a4b83743b3e1ff3486e8290c3c863d990f4d82e6c1816170b0f4582e2c15960a2b0b55879ac16169f390bb6827b42c3a085f05c7888c561baf4dd05778293549b9f4dd840082ec4741e) (ReplayFast.packedGroup 0 0x40087ffdcbba0a81048c8573c3f9e0b2f0f9782abdbe99e5dd8624833943ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 182, 193, 206, 249] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h120, h145, h169, h182, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd5e0ffe83ff01ff61bfc0bfd045ec07f8017a0f3d0d9e0efe837f70d1e051e817f43878087a083d800f07f7433fa09fc1bdd0f6ef036e0d6e8737409b803fa1efd803706d743aba0d5c0e5d032ee1a5c0a5d012e871703bf40dfb074e0d7e82c7415f805fa0e1df010e0ff6877b403d81dda1cfd86db00db41ada1a6c0cfd027ee0bac05ad04d6806b07ab41d5b06560596823f401f80f9a03cde1dcc0ccd0fa686d300d341a9b02a604a6805343c981c9a064dc10983f1a0f8d0dc605c687df60d8c098d0f4683a301a34351bf054601468123411181e1a0b0d80c303434121a1e0c0e0d0506e020c0f7d0606800303fd40efb0dfa05fa80fd43be81bea05f5e09f401f5077a81bd02bd405eb067a0fba81dd436e816ea0375c36f80aea01750f3a033a869d60a740b7d01be871d021d43f6be07b41bb505da80ed076d40b6b04da00da87ad43568156a1cb5c0968116a00b50f9a079a81cd61b340b35029a804d078d41c6bc0c68346a0a35011a0e1a830d604340835001a87f503f540fab86f502f5407aa1dd40dd502eac13a803aa1ed5076a036a86b57f056a016a8135411a83eaa0f5581d506d5416aa1d541a55012ae1c540c55042a83e501e54172b01ca0eca836540b28132a1e95e06941a95054a80a507254092b044a004a87c540e28362a0b15c06283a2a0d15008a0f0a818561a140a15010a870503054082be08141fe507f286f900f943bcb06f202f28279403c83dca0ee5c0dc835ca02e50e720672803961f640f6503b28759035940acbc12c802ca1e65073203328699602640c650432801907e941f4b81e902e941b4a09a401a50f52c1d480d4a1aa50652025282297e1b240b250712818901094104b00120ebe835f403881d8a06c5c3588158a02c50e620662815f6097c017d0f3e80d1075141a8bc0a88128a0145062202228211600441f8507c2839f026143d0b81a102a14050a1c840c850242c11083e0a067d0d3e0d8282c17c06083a0a0d0502820482818161a040a050602800102fe407f3877e037e40bf209f801f90f7cc14f80df21af9057c017c873e7833e023e401f21f78027d07bcc0ef036f20b7901bc0ebc835e702bc04bc871f43cf01cf20679831e021e400f21fb80fb902dcff035c0d5c86ce4167006721d39834e014e4127201381e39063ee0e381a390e1c830e010e41073001c0fec83f640fb037b20bd9e1dd80dd902ec8276007640db30d6c056c80b6409b011b20f59c08f80ab20159072c032c869660a580259043e87160316408b3e08581f99003e86e6026640333074c0fde83ef401301e321b19c02301c3206190d0c050c808661c180c19020c8206000643fd3c0fd017d21de906f402f487ba60ee807bd0174833a013a43ed381da06da416d203681d6902b4c02d03cd21a6905340dde801a7e1fa80fa903d486ea02ea407530ed404d483aa40d50355202a9c1950177a00a901de079481ca61b281dbd059480ca074a41a53c0a50125201290d140514800a61fc80fc903e4836f06f24179380f2017240d921ac80ac90164c3990199204c90464006483d27c0e9006921d4906a402a48252601481e4907248192069241493809207124189204481f8907c4c3710171203890ec406c4816278262012240b7a1f080f090384c361006120d090484008487827070404de8302410101fe21bf182fc00fc41be205f009f100f8fe1ef00ef10d7880bc073c409e30478007887dc416e0037a0d71c3ce01ce206710d380138831c6087000710fd883ec01ec43763c07603b620db102d804d8806c61eb00eb10558822c07cc41e6382cc00cc43d7a0ebc1d310698c0a60126201310f180718828c7c0460086200310fe807e88374605d001d1036887340334411a3803407d441ea207501b5105a8c06a012a20651052801288714783140114410a200501f9107c8c0f200b22099100c80e48832470e8806888144412201c22061186840284404221c100fe103f0fc1bc00bc209e10f70077081b861ae00ae1017087380338409c383d801d8436c20b6003610eb0c1ac012c201610f300730819878698029840f421ba00da100d0c1d400d421aa105500e50812870450005081c843640164203218748034840a420e201fc103e0f86f000f043b820dc005c100e0c3d801d8206c10d60016087307066002608230401803e820f4181d006d040d7a034009410720f0d200520809043880188204418210001043f021b801d8106c0e09800181074081a006a04150301400e40834040a0010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x136585d385744084e0add0dd8445961fba0f0a8f32c2e241756055b0a7c8112238cb109105004519622620bd68c32c3b6c0b291065850083b440ba205510d6444e9630920ad28ed2c3bf41d2e0b0f0914446961eca0b51026a86c141da112a5856587296082614a585fd83b4a314b0e4f0852c6ca42ca11f258514813522e4b0417071446c96093612c10769474961f1204f3051483a943c4b11a902be458961f1205a702f3841a2384b04d5055282fca304b044f072782d3c098e0bc7071382a9c0b8e0fe708e2c28041f120ed102e88154416a21f288a62c28041da205d107108390416011b4585d387f2409f91d45850083a240b1205f10f80479161f1204f3055482b941d12056707b38131c178e044f020782fcc15ba057c8ac2c2b0c17f919858d8882ff2230b0f890f1882f1c1ece0e89075482aa41efa04d507078389c146d1b05821b8109c174d1d05877e812340a46058c8882c3e241e8e05c7026382f1c0ace0bf702f3816242a7204fc8bfcc16242b62165089fcc280408ba0589074483df41682040902f68123225f304010530856e229f305e502b8811941c891f7982008132c1c020e5907b8860e22af30e870cb4465e60a060b930269479e615fa04c302ac469e609960bcb051582b2c1f960e2b05fd83a1c15f619690a98476e609260bfc8adcc2e841c0119b985928165223730401070081584357304cb0565814aa39730f8907a38171c098e0bc702b38179c2ca205890a9cc2f240a9119398200817941ee20571070084f8409960e690eec460e60b36055b0782839122fb30e59070046f660af611990eecc2b2c219115d985108380233b312d90f8487b6609120a8905b8849a225b30b8902f282bf41ee60bab02438291c08921df10cb482dc41cca048902d583f2c15b6040702ca82c941de60b3d02c98162c16a60eb305f182ff22b330afd07d185da223330b8902bd83dec15960fcb0555811ac32311899857d82ff2213304d505eb810dc098e04270e5482e9c0ba119198224877c416e204888b0cc28d41c011a19857e8118c17460bfc8a0cc2e240bca161107a9811243be20bfb0732814f414a20b710dd447ba61ed60f288b74c3e3409991ae9850083bf415d20ee907ec463a62c120fda8874c612417551f698788838a22ed30a6305fe46da6178e0e4e89b4c2a6c090e17010779465a60bca0f73072584d822cd3150905a9469a6080a05e48934c13c40a6213e08a34c15d41c01186987c982be220d3054905a883b422f530bbd05be46ea61e520acb07b5476a62082048d05e383ada23530abd05f947aa614260ed28b54c2b2408911aa982c4856c420811ca9850083e241e8e0ae70f94c2c041e2205488d94c3f7417e513298c2483b4a3a530bc50e28454a609e61f890de48177417e5162987f482f6234531b310769448a60a72117102b18280a30530f9d075a812323f930427050745f2617ba18708de4c2804089e0e4f026382f1c154e05c702e886b2615220b008964c398c14051cc98292816522993044907328165221930aab0f7847d2608021511070046d261e8e05c7026382f1c17ee0e4f0c10479260b960f068b24c398c1d191a4982968178c38930f0d099883b4a30930acb05fd441263be20a888fc4c28042ca20bc702e382c04152205d1055382e9c098e042702278283c24a11489856383b1c14cd108982e382c023e130acb055545c260a920b0102f387426178e05c68a84c104c1de5190985948165222130e010738811222c130acb0243468261fa204488904c122415120a310224839c40a620e008bf8c16440a911bf185c9838b415a51df185c4817941cd20a69022447bc614620a888b78c10040b4204610700473c60b260ef28a78c3f2c1ef518f182ca816ac1f960ada8bb8c3bf417061d7089b8c49c4080d1d71822183c2a2ae30599074c8169222e30efd029c82c8c1fb11a7187ae82b2224e30fcb02d5471c61c260f0a8a38c106c0bb1187185d385744084e05dd0dd8c283c09f913b185e38179c0a9115b185e383d9a336304f3057383f9c098e0e2705eb82fdc169e04d5027e83df40bba19508d98c2c342663040707e5810ea2a630bfd02f183b4a226314c102a4478c61f1204f302f383f5c081e0e4f0b28815241efa0fa902de8135416160bf28ae8c3e2409e60aa705d38131c084e0ae702278283c0a920bf302de83df22ea30b0d02ec828ec1c560a1a8aa8c139417e5195187c582fca22a30bc70207479460b7a0bf28b28c103c1c9e12518b00813f238a30a01077e82ba4179e0b2f077782fbc1cde0b050208841041fb20bc7074b45a4617120f4902648382a392305e507d282b140a89109187b0817841601171185ea8293236230f7b07e583a1a3a2304c705fb4544615fa0f7302658504422c11611857e83dcc175613a10a08c2b2c16c60f630e4047f86378211e08bf0c2fc415ca046889f0c100434020b888af0c3b4c1c2a0fb888f0c2bf41ee614e107b18758420420ef28a70c179415fa0f7307a982b4c16c6136182a583bca3ac30afd07b983d8c3a41116182f282bf41ee604cb05e5828ac15960fcb071582fec1d0e0afb085044e860bca0afd07b982eac08d60e6b056583f2c1c560bfb07bd82e1c21431bc107798152c20420ad30e90c2a4c17f9152187c4815a416d205488f10c159c1ece04c705e38113c081e18218b0083df2204305e502a583b8c1da51bc182f28392c0b260ad28ae0c3a240b120ff10f60c3ec4160116c185fd82b2c157512c182e583fea39830a1307a945306098e0ae68c60c2ff41c020afb0715828aa36830a01077e8136416460b0102a0814e23c830bc9027e45906098e0bc707a383d9c28830b0107f883a2220830e4f0b0085e060b4e05e70207876060ba20ed107c483df409fa0ba9021481522250304c707a34720617f60f528a40c17941c4a04c502ca47c0617620b008b80c17940aca059305bc474060bca0413059283ee222030549072882c022c0318010279468061c02044905e583f2c08d5180185a583d2c17e5) (ReplayFast.packedGroup 6 0x10a48b95c3e241fae0a3705e38389c1ece0e0f083a478ae1f1205c9051485fe224570aad0bd9470ae084e0ba70568460ae2f660b2d023f47f2e0bca0b650de5c3cf40b1513cb821986f923b970ab305e287e8c13fe1b4a8f65c3e241d120567026382b9c1cee0f7702a482eb41d7a0a1c8da5c77cc17fe116307bf8387c15fa0f7308458622c2c02044f072782d3c098e0bc707138159c0b8e0fe702c483a2428c60a7f054f87a8c1f661f728e45c75141d6205488c45c3ffc15fd108b87ff82bfc15fa0f730b008117408fa0e2f02df85bcc08020afd056182f0c28261b2d0706838040baa0ac10de4811fa3be70bff0bb983dfc1ffe10f3057f45bce17fa1ce302bd87a8c15961ca50779443ce08ba17b28fb9c7b8c1de5177387bf8387c32e5137385f98113c098e12948cb9c3ffc15fe0afd07b986ecc17fa057b056582fec1da61d83056945ece350605be8dd9c28041f120efd07b9813cc0a861a83054f816cc1f660ef302df829fc1fe61ad305f883fc428a614a302c482fcc0ace0b6707b382af4098e0ec705e383d1c15ce050f02938103c160205490501815f4153205b502148130235a70a01077e813cc1d12056702738131c084e0f4707bb8143c089e0597050182fcc0ac61313029c8714e15320b008a29c28041f1204f305f883fc4292614a3058082fcc1e8e05c7055e8131c178e0bf702f386c4a29270a0107c481504156213b10ed246c4e2a72057c8989c2af415ea051c8a89c2f1c0b8e14c48889c13cc1fae040f07278135432a2057c8a09c100415fa0ac305e186cb41c1a058105864778e08020a6107868290417b11ee385fe84a940af51ae382c48518c1d111ce3857e83dcc17fa057b05bd82b2c0b960bfb078382b4c15160a7288b1c2bf41456135d071582b0c31311c638994815ea28c70a0107c483fc434451fa3857e8121c1d0e0acb07e582fec1ef61585056947a8e176605b30a1146a8e155a10408951c17941f4a0b788a51c28041f12044f072782d3c098e0bc707138159c0b8e0fe702c483a2434470b0105f882ac40a911423857e83dcc17fa10c302bd82a2c274913c382f283bc408ca18388ce1c2e240bca0e250a40810cc088a0465074283cc4089110c3857e82ff408e61e4905bd44d0e1f120f4702e38131c178e056702f3816241d1205b105f881522308704c702874410e1d2614828fc1c1794158a0e448dc1c2b2c17f613f48ec1c2a2c2a111583876987124080e0e6107e582caa35070adf0717814fc3805148387f183bca31070e8707794420e08020afd0d9684d7415a60f0d058682fec0aea0acb0700815ec1c6a0bfc8e01c3bfc2807040102f282bf41c3e09ff05ff877740bfa04350e1e83c341c1a0fc105f1864f41c0204810740875f4090e0acb078d82fec2bc11d7d87b9865a41da60bfb07fd82b2c0b960bab07b58386c160e0a47024d83bec09060bd30779856f6171205e50bb283ee416720a1505f2814940b260449079e8162c14ea0a51073983ca4148a11e48c9ec132c17961e3d856583f2c17f615790769470f61fb6043b0d9682b2c1f96057b02438101c2ee91ddd857e877b436ba0bfd02bd83dec15960fcb05fd83a1c32d20ad307b98104c30291b5d873a8557226bb04cb0e5682f2a2abb125d023f86974161a04930d9646976263a105c892ec3f8c0baa0e0d096686cb220bb04ad0249810041ee61b2d05698383417f60a3505658132c0bf604870b788380409de0413056082f043f5a0ef2898ec100432d20a53054383a1c0b0e1b2d02e583f2c08560e0d075d82f2c167605d5051a82e342b191ded857e863b432d20487074382b2c1f960bfb07bd876e41ea518ed857e83b4c17f60407056583f2c09960e3b02bd810ec17fa19ad073a838340baa0a3505c68124c20991fad824583c4c2a52042305ce83acc14fd19ad8200868a438920b750b0c46ab61cea0bfc8956c38d428d11cad856583f2c17f60e870f1647cb61f960e870c0a46cb61fb6043b056583f2c090e04070f16c65a415a5162d82008178c17aa0f53070682b341f820a4d024083802379b0b8902f2811941f4a0449059c81444177116cd8bc0856c41d1112cd857e83dcc1d860f130706863a41de5174d854f81314093d134d8b788132c17960a2b056583f2c1c560bfb074382bec3ee9144d824983a4c2419104d820082b4c17f60acb026582aec2b1b0e01076082f32231b053d022447a361e5204488b46c28041dfa058902b382d9c1ece04c7076382f1c1e8e050f029382b5c1fae0b010501813542ae204c08906c77d41de51c0d85fe83c4c1de5180d856583f2c0af60487020387dd227eb04930569477d615fa0487074382b2c1f960bfb07bd854c225eb0efd0501853d6173211708c7ac2ff41e260ad28fbac2b4c2eeb0afd07b983a4c09260ef3081082ff222eb0a5905fe479d6140205c707b383a240b1205f10f60461d6366a0ef2883ac79040b111fb587c483b2408520589027e845441ecd19b585e2813ba236b04f302f983f742f511ab587c483b242bc91cb58279860942aa217d4885ac38f41de51f35826382a9c29891b3587f183b4a266b0f890d5483a240b9214c50f1ac13cc174e15d1021382c2c3761143587a382b9c22011035850181364160117d588d2813542132043702a88109c3bc911d585fb84a04322916d582fb873541d8e0ac68e6ac3bdc0bee04c7076382a9c1dce11c48daac28041dfa045305ca82d2c2c020a4f0c1283b1c1dd205e902018155c1d1e18688fcac113c169e04c7071382a9c17ee0fe70ec0446561da60ad302f1876e2352b0af105a244a56152e1ae88e4ac104c17720eb9020c85a4416211715820082cc40b0a0e6d074083cd2322b0bf705078131c084e0ae705d384712382b0bf7027e450561d4a11648c0ac3a4c1de5101582d3858940b2205d08df2c15741c1513e5858c8280a3bcb0ba707684579617921b4502e84479626d20f728f72c2e240bca05290c8444b9620ca0ea70c3883b1c17ba05910b9245d9617c605b88db2c744415cd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf849390c2bf41dfa28c102e9828cc17fa054310908280a4a430f8902e4828a41f9217fe9090c13cc09aa35c102b382d9c1ece04e7026383b1c178e0427079b839dc1eee04cf02cb82eb45b821415088982fcc1f7a0b8b050e83fb41fe20bf496e0c93041df935c1850083e241dfa0589074482ac417920ff10d0782c041e8e05c7026382f1c152e11130a0a8930615060f83029c4a30614020f89102082f44156205c90d078135454820e8907f882c041e8e0ac702e383f1c098e0ec705e38109c152e0f17027b815dc7a012a4182b383d9c09ce04c705e38109c162e0e7707bb8165c7a01204182008280415fa04f302c48159c16ce0f6702738131c1d8e0bc7021383d1c162e0e7707bb8105c099e040f02cb8749409aa3d0102588380415820b010c6782fcc1716118f027282a7c14e20b1f072c82d14325e0473056184a8a7a030efd02798161417d20fd908b8814e414060a8307418505417e60b8b08c7813941fe20ad89e00c2e241ee60ef3054382e1c0b960e2b0275839ac3d1917ff82c482d9c1ece0ec705e38105c081e1d25071445bfe1ffe042d057f878ac2b3d14ff87c48179409e611df07e281724094a0ea507e4816240ace0f67026382f1c089e05a7020782fcc0916163f0202876fc085a05d08edfc37fc09be1ebf0556878aa3d7f0fff027f83c7c1ffe10bf07df862fe1e5a05d0885fc3dcc14260ed305fd83fec159605cb02438111c27960ef28b1fc3ffc387e1d25057f470fe311605e50f15810b425be0405071f8137c1bfe0a1f023785eca23bf1afb0b378622c29be12df853f83c740b7d14df82f28137c1bfe0a1f071f8567c080a0f890c2f82f240b12056707b38131c178e044f07eb86a7a30bf0aad0b95813f409aa0bf702638113c253d159f821685cac09aa16ab0d5a81622353f04d5094fc28041f1213b702c483a2415620bc90764811bc1dfe1d070790838841c5e0efd054f829fc39de047f0ff783fcc3add1fef87b984c6c17660fb30906477be1dfa165105e382cdc1d6e16ef8746812340b0604748e77c2cb42ca20bc7075b82c3c1d1a048d02c184b223adf04f305f983e2c0afa1c2b0507459be1ffe18470a878433c1fe2172f026a82e9415fe1caf05588162416ce0ec7020b813cc2c5e18cf05c582fca395f04f30ad3847dc17e60fdd0bfb45cbe1fae11a705e382ac41ece05888c97c2e243e920f910224458be3b9e04e50ad382ac40b12056707b38131c178e0b2702d38743a3b9f04f307ff82fcc23ee0ab102c482d9c1d8e0417057f8633e1fba1f688867c13cc1d12056705b383d9c09ce04c7076382f1c084e0e7707bb83e3c082e0fd702cb81354174a188b0a478463c17e611f707ee8423a231f04f302f983e2c22260a1d076e82eb2291f04f305c587c3a211f0ab10fb447c3e1dfa1df7077e83ff416e51d0f878887c1a2a1f044f0a518131c1fe2160f82b383a22341f0a0107a78133c098e0ec707a382d9c288117f7850083fc417da17068efbc280c1c460aa3071c447de140204f30deb83a240ace0b6707b38139c098e0ec705e38109c1e8e0b97072b83b5c151e044f020b8145c0a6e0b7702678169c0b2e0b0105f9876dc311513b7855685aaa3b6f16ab0556866de14020fdd0a5b838a40b621147029082b42296f0a0107c48114c1d920e91079c868dc228e05f50290812841f260ef90772468de3fae12f5059982db41e160b4d07da47f5e2ee2053305b646f5e14020f89027983ffc1fe20b010a5183d1c158e05c709a182fcc098e0ec705e383fcc154e0567070b82a5c1c6e0ab705fb8123c0b1e0f4f02eb816241dca0eb105e483b2415fe057d0b28828f40bda042d0b8b82cb4292e177102b182a32292f0efd0501811d41cc60a8c8b8bc3bfc09be0dff071f81794143e0405077e87d9c140604b30a0a82b8c1da60bfb07fd82b2c0b961267077d8479c38e214f488f3c114c162614bb02df8127c08fe0be9051982f5409051f67870184d9c09f20ad089b3c3bf424ce0acb05fd83b4c15c61415052183f6224cf0afd07b9815ec090e0a4705fe83bcc1e26058b0f5182a7a2b4f04f305c586a9a234f0a0105eb859041fad1aa78500813cc238e0e8902b383d9c098e0bc707a3839dc1eee05a707eb829dc081e0b01026a83e2c143a051d05d68148415ea13c7076e815f2278f0453056883b440b220eac88e3c28041f120ff1058083d1c158e04c7076382a9c0ace0bd707938162409aa0ec9027287c1a228f0a0107a3839dc1eee0b0105d683fc41c391847828782c3c1e1e04c705e38389c0ace05e7051386b8a230f0afd07b98156c090e0a4705a283bcc0b86058a8843c69e415f91f0787a882b422e0f0b0102be874441e8d1d07850082c04291204088883c2e240bca0f7305d58121c148e04490779811943ff70b3d07498162a37f70a0107e38165c160204d9071c447ee1ee60bcb0f9684d7235f71a7b02c483d9c178e0fd7026a8287c1ffe046f026f837fc15fe0e3f0b55810b434d2122a8d3dc3e241ffe0bd1055883ac417920aff02378137c1bfe0eff050f838bc1c7e049f095d810b4356912bb82f281014267514bb82d38295c1fae0ad1023c83de409a9133b8bd9810041712169b0701828cc3ab605e3029a84e6c327a0ed305fd83fec159605cb05d582aec0b76047b077d811241cda0a6d0241815740b5a04ed05768286430360fcd0228838023ab70a01077e860ac2e5611050b288135416020bc70b5583adc161e0e89050183c842c91139b82f28178c26360ed3071286c6c2795169b82f28772c3fd6182b098d838941fc613cb076986c6e25820446898dc2e241ee6181b056982fec15960bab02438291c08921fcb07794606e289a0f72880dc158c25911feb87c4829243f6a172b0f158441409aa16ab02c483a2415620bc902d8813f42ca20bf707fb82f1c098e0ec7059b83adc161e05b7023b83e3414020afd077e82c041e4217b3024683a340b060475050183d340a860ae30e3182ff22d5704f302b383d9c3c4204c705e383e2c089e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d91aec8c76409020e0102ba8383417aa3ab985d78e4e255732d5902d782ebc34d21c3d1c5c8d764727138b9857e83dcc5db20acb05fd82b4c37e20493074982ff41ef60fcb028d83a1c16722398929cca4e472733a5905b74a4e617120afd07b98d7645db20acb05558136c17f60ed305698124c1d260bfd07bd82bec1f960e2b023583a1c14561df1077985bc415120489020587b94146204489aecca7644bb311fb0771864f253b316f118ecc10041e1a12ad05864bb6615fa0abb02bd8f66417f92ad993ac84be417aa34d89e6cc64f41fc628d89a6cc2bf47932231905fe4a3661ee60bcb084384d741f960f130c4149d6615fa0f0d070684be4210e0ec309ae4b56634d20afd161882fec1ff60acb02e582aec0af604bb1ecc897a274b304110e014a96615fa0f7307ed810ec365a0acb07e5815ec090e040707698178c1fc61c0c9bccc39d431812799877e8f5240ac60e4302c648e666b320ef29eccc124c1cea0bcc9accc1794164a2189020986c9263330acb0243865a27d330bc702e38ec626d330a01072786094178e0be102708422279330afd1c4c83b0c0b8617509c4cc2bf415a61b2d020382c341f960fc30a3849c6658920f7c9d8cc280416c20ee1058048c660802057b057d82b2c1c560feb07ed828ac0bb20b0d0ef1857626c330b8902f2815ec1ef60acb07e58136c08d61df10a64490660bca24911a7482b4c140e042b076d866e26fd30aad076f49fa61e860bfc9df4c53c42b312be99164839ca67d30b8905d583dac089205710794497a617fa05e30b884a7a6171205e507b983fe437821611098d82fec08920e8b0565815c414a21ee89a74c1794092a1df1087482b4a61d30afb08cc8fda61c562f69851585bc26ed3058b15b487c24148d2b69820082e240b160e4702a382d1c0b960fcb071583b2c1f560b9b07ad82bac08920571079482d141c122749021083c141c620e009c34c284c09a5286985ac83d64591120698c52813ca7f530bab023582b2c1f960feb05e583dec4a5123a98d5a86aa27b530b8902f28289408920f3d0de5815c4639205b31e544baa62a1e16009b54c3bf41d2e0b0f09f283f62655304ef1154cfc4464513ca98200817943be2057102ca83ca408a20e0115a4828641c620a850704811840b020f750241817340bc60b8c9294c2bf4751205d908ba810040bb216291f444d8a6175638c905658178c29493229850083e24160a28890b008113c1c9e0b4f026382f1c1c4e0aa707d38159c0b8e0fe702c483a240a9226c91d64812a408e20e4105684c72615fa057b05fe816cc230d36c985d9829fa4d931c8b07c44eb261f121e7502d88152245930afd079e86f2c14a20bc307e64e32615fa0bab023582b2c1f960bfb07bd863d24e9305e5053281512569305eb02ad815641c893d49850083bf40b8e0e97075b82c3c14061d05073183a341dea0ea3058083d041471324982f281424162a0f089624c3e24731204f29224c3bd416013849827a82bd4140605b505804fe2614062f8987c4813cc0a1e0b0f026382f1c17ee05e70727859441efa398985ee817743ca2054890c4c104c17713e89822c838025d1304e105f082c024d131ef10f6c4ea2608020ea107d083802451311fb07f1864f259131c5305014d2261dfa0f19024c8824251133d511884810b43c620bc702e383d9c0b120e89128483e24266a04d508c2851924a130f8905548af440a913109850083e2408de04df06ff83bfc143e0e2f071f816fc5b62150f1d588cec40a920ae707738179c17ce04c7076382f1c084e0aa702b382a5c09ae0bd707db82bdc17ee05d702e382edc0b120e8905e8829c41fe20b01078082ec41c820b4102a089dc441e20ad1027c83f6241e304f307728ff440be63c9093b8c13541f8a1a69025c8100409e605a507f982c2c0a16057d0b74828f408fe0a130568847ec17220e0102ba891c4303605530b6083f3248e305e50725810541d2a19691e008121c16ba05110565815ac159133b185f883a245062056696d8c179425be04050bd94e6c617261cc094d8c2e2417f60ffb05658172c17560b6b0b544eac614020f8902798611c2a1e13431c188159c1ece04c705e382b9c142e0f7705678103c3c62054905f883af43c8a057d023482b7417e6363107288134416020fb119184d8c61dfa0573022583c8c0a393231877e8280c176a168c9618c3b4c15a60fe30c0d4e0c62b820a009418c131c67a1303182e082f0416893fd18256878c42d9a1aa90c388544a57a31f3505734cf461f120ae7050b8152414020efd05f883af41d121ecb02b38131c1e6e0e7707bb83e3c175a041d0251893440a420bf49268c5f8416e538d187c482ab435461aa90b6682f1c0b8e0f670a6284cd4154e118508984f546155a1e3105e38171c08ce0e6707b382cdc096e0eb702c483a247f220a0107c483ec43cea0b0102a483c8415ce048d0263815b438293f91850083e246b2221910580811c40be205490cd882e143b49359190c8828041dfa0b01079085bba43230a01028082d043a0a048d07fa82fc428c61b6509fc4f24609e6043d0f124d2461fc60e0a9248c3dcc1de604870dc1877d241231bfb05014fc461f1205e507b982924169214ff07258152c082a0e15078a82a542dfe188b02378137c1bfe0eff050f838bc1c7e0ef3024382a1c1d0e0b8705658172c1f960e2b052d83a6c16b60f0705e583dec1cd6376102df8c7841ece0bc707eb82ab43c5616ab026a4c78614020f89077e816241d120ab105e4816c4155a1cb90b2882c04178e0f21075b82c3c3bde0e8d0246812d42591376185008103428063e610f1585cac397204d50b55816241d120ab1058083fc425bd3e61896f83db4308e150f0b9783eb44a4204d513908127c1d62058902b382d9c1ece04e7026383b1c178e042707a382e5c1cae0b57076b82a3c082e051707ab814dc16ee0b8f02678169c0b2e0efd1b908f2841d060499029c4f28614020efd027983ccc140605f30c6786fec16020e230cdb4dc86090a) (ReplayFast.packedGroup 6 0x5c7074b83adc161e382d1a96c16341d1a212d07a08390c7a49212d85008a8b4087204a10580498b608020e8108dc4a8b61dfa382d02c683a34087205b507518280a705b101b077e4a0b615e235549816c2f740a9a0a910c388f394091927cd82df8ef36155a0b05050888892479b0dff1ae64f736095a2b6496e6c12b4202935cd877f8a7324b9b0eb9198a83862539b3acd0c454c736178e21cd82e38fb361d2e0b0f1b66c38e46d0a05389d66c13a4709a042d0256838bc5b8a204d02ef816bc14be0bbf022f828bc0bca214d0202870f4689a35d915468100415fa0b0d07868ded41cea044118ca485360bca0515078a870f4160a3a59115a8aa34161a0e7515e28420a689b0b6f05828e962709b2f8d07178fe5408fd204d87678fe54175d2f8d82f28ca340a2a0f150717829bc1efe298d02978137c160a041110da4a63609de04df0237838b4387a134d1bda828d41e192a8d9dfa85bc2651b0e2f0297829bc0bca040507bf8137c6119288d928685802611b27f505258395416aa0b4b07a58a83415420adf1d068d4340a7e250c9a86c27fc4c19250d87c48113c169e1bc902638389c154e0fe71f8a4983617fe16009d06c3fbc5cc92a0d823782b7c0a7e340d02088d1d2681b09ff1c064903616420ad89c06c38b4387a0b0d073a8edd4163e0bff0daa49fd67d6a33f49dfac47ec0826193c99fac11bc4aea0a09056f8d5d40a7e31f507f78c6d263eb0e2d0e1e88854161a0e751dba82c1413fe04110fca85e045b6a0bc707be813f40b8e05dd05ff813cc4bca0bf3055e8147a76eb0afd05c985444210631d90cc2865a26aeb0b9d185a495d615fa34750cb48121c1d0e0acb07e583f6c17960f7b071682c3463b21aac9e3ac17442f9222949a3ac38b4387a0b0d073a8420c159a0ecd149c813ba6f6b0401057e838b4387a2f951aec8de6416192db585fb8283c098e042705d38f2d2636b041f1a0a486d608de32b49f5ac2a8409be046f053783dfc160a32b5871686a0a456b3f9505b74f2d61da205d10548816441402143507c44c2d6442a0a7e905ac14c4146a046c979ac73240bc93735820082e240bca27951f1282fec1ff6040705658172c1f960bab07b5829ec160e04bb023d8141c0b563bd508dc8120415020581058482dc408920b5d14d8839341cda0f2505128178c1c653bd5820082e240bca05c1076083f0416120a310224814f41e520eed07e682d9409260a72936ac2bc479a93ad582f283a543be210e913ca4f35608020b891aaa865a44f2a0bfb020382b2c1f960bab02d582c240a620a310598846e408920bc109e14d55608020b89024382a1c1d0e0b8705658172c1f960e2b055582d6c1f360e6b0584814c414620b3108dc811241e0a0bc10a7c4fe560a5a2dc497cac38b4387a3b1493cac28b458613b9585fd8101c15960fcb05d5816ac6029359588ea8154409fa254507684c65617fa219582bd83dec15960fcb0555811ac20912a95871685dd469d1229587c4813f43f120bf705078131c084e0ae705d38fc561da205d1072885fc24e2b0a0b07364ec561c5a057505864cc5608020bb905c083ae25a2b040105c4817941d2a1969024383a1c170e0acb07e5838ac15560bcb073584822442b0e2d053a870f416193415850083bf41dd21d28940acb294684930158ef889a22402b0e550b0086aa41d121f3502274ef961f1204f302f38103c2a420a5d072e829f24bcb26e50c8a841946eca1e3490f2c28041dfa058d1c2483a324dcb1065097286ad430e132e582c882a4422013ce5876881484160134e5877e8f99466ca0e5507318158c7f113f6587b482f141d11376585ee813f24ecb057b024385dd256cb0e4f10b24cd964d4a2ca50b008113c1c9e04c705e382adc161e372490b2c58046a493e6596528a9925ccb04f3077782fbc083e13729532ce6946a4a2f8905e383adc41493465857e8be9417fa0b4305988134c26e20a8897d2c15ec1ef60afb056583f2c1c560aab0235828ac510935a58277811740b7d39a585aa85804089e0e4f026382f1c156e24249352c2cb45f123525165282f1c1d6e37249652c171c36920bc702f38393c589216509052c3bf45a4a101b1b92c28041dfa058d0746812d4156a3d2592248280a5a4b302505004d4960bce040f072789c642ca13125855688ea471a13e2587b982aec1d760acb02e582fec150e38249112c4104178e2c25875b89092684b2e890500490964f321da49c12c2b4c20860ed29812c2b841fc20b009fe2c81a43c612fc5850083bf45c8a394505804af161d9a0acd14fc48f160aba0bd307054b7161db204df1ce24971636d216009ce2c11bc710a05e5132282a5432d23cd9024382a1c1d0e16f105658172c1f960fdb079d82fec1d760f7b020082bf42c5a0bfd073a8124c1c1a0f5307ea81134450a0ec11ecc495161dba13649ca2c2d640aa236a9071c8288c0bf12e45828c8124414f1264582008179415fa0f731d4281754080a0a13152c83b4c1c1a0bfb07fd83f04159605cb114282eac1ed60e1b02bd82c1c090e0a47024d812041d021d010779839d42b7a0bfc9b42c280450d20efc9d42c17942de204051e6c48a1608020e610d5c83802690b045316e08144a710b1a6910824a2160912350505444821615fa0f730519810cc17fa0ef30249838f41d66058a9e82c13bc082222a89a82c100417120431071884422620b1a0907004841608020afd1e6c8ffe432d20487074382b2c1f960fdb07bd83c34161a0bd507ea82ff416ea0e009ffcc100415fa2a59078682c3417aa0fd5070082dd417fa057b056582fec3d5129f982f282bf4095a2b79054a865a4090e0a87074382b2c0b960fcb07ed83cec17f60ebb05e583dec7b320bfd02378d76463b2162d1d5c4ade65572046f057e83dcc64f22ed9056582fec34d20ed305698124c1d260bfd07bd83f2c1d0e1508993cc17947b722bb902f182f54080a04010e1e8976434922ad91aec83834090205750ac14aee6175e1a690e1e894e27b73040102f281454387a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa11082082f1c0b8e0eb71bc1811fc14020efd082082f1c0b8e0e97059b812dc1d6e0b0f1c168e6c41d1a058d058f884b41c86251d12694e0ce085a04e9058289f4c6fa63383170e4df4e1c5a05be93e9c38b40b7e1aa305e38171c1d6e3783170e4d74e2de20e9d168a4e74e08d63be91fd44c74e0bca256313ca8904c140e0b9307d28fef408560a250c324f34e79861a189669cf7b429021cf09269c3d0408e938d382f283c545a2930d39f298387c09be0e3f050f838bc08de053f077f837fc52a605bf1be18104409dd3953876c8b84a52a70aad1a12874246ad93e53870f8287c4326053f071f8a94e1c5e046f077f837fc09be05bf0716869a46f8604ef183e8168c34323e8302bd83dec095a0acb07e5811fc17f60e870cb48a1f4163e329302774864e081a0a01077e88df415aa0ed51bf4876a265270a1f05ff838fc1c3e0ed9029f8c4945c2605be9849c2aac63323b829f89c39ac7a3a0e2b05c3865a27627040105c48b3f40912057107b88c4126a27057b07bd82b2c1f960bfb0743865a44f292e13993183d140b8a19b50237838bc1bfe0eff1609c127c51c636629209c17944f2a22891dc18f89417f60ffb050382b2c0b96042b07b58386c17b60e3b02bd8291c09360efb022383b6c65c63ae302ca8284c37993ae382f28998c1ee532e382f282bf40926181b05fe838941fa631ec9471c17941d2a04950ef882eac08d60e6b056583f2c1c560bfb07bd82e1c34322a9492b1c121c1d0e0acb07e582fec1ef61a1914f64d98e1d3a20629331c2f941c4a3da907794c98e1ffe046f0717837fc1dfe0aff0274838b434d227a29031c8f3434320afb1fb48be924f4737c3027781044634616010daa8393c08fa0bc71c7e8168c439931a39b218168c08c61a1910e6815ec16f60f7b05e382b2c0b960fcb02f383f5c1c9e2dcd077583c6c17f60f870723811ac0a360e87023f82ce432d229231f11829fc173a24829491c3dcc09aa0fc51fa14f88e17120f8907b9813cc174a04e507b282a7c17e6054907f982d241de63b4302244c08e1f1205d10b1283f24628537c3874e88f343432057b07bd82bec15960fcb071582aac08d60a2b0ef885bc469860a9e9761c2e542c020b4b1ec18393c38ca31cc9161c2b14153d3cc3967e828c461d134c382f282b14668621949461c3bcc086634ad0e4a4fd0e142604d312e684f2c30293b4385d987fea56870a13075c4cd0e091205310c9c4f50e160a1c6514468de724a87160117ce8fa641c9d314387c4872d4234a11b502a44d90e7a0a0b1d1d664e90e0bca0af107d2863c416113c4382d38179c14020f8907688cb94317d304391c18162a408705a31ebe4fe0e1cfa0f55053e4de0e4a1a160114564ee0e1556180d02d54ce0e09d2281491c1c2cf408913d83827983d1c0b8e04c705e382f5c1c9e16010e124fa0e1402356d188e82f1c1ece0497074b887347eca05891f3e838e24907046f0200817940baa3403074e8c1b408c61a1902bd813ec15f60acb0215838ac1fb60fbb070382eec145605ad0b78814340aea0e01105a814c40aba2195053683b141c65340387b9813bc75fa05a30d0c82c140822057b07bd82b2c1f960bfb07c383a1c74fa3f6502c482fc41fe23efd024f8d2b455f93efd850083e2417620eb10b844ebf6160a3d04957ec3bcc1d263868917ec15ec3c7a0f7a967ec2bec1c562f6910ca4e3f660fa2f9d18364c3f60a1e0b0f07878131c178e0e2705538179c144e11c491bec13a477993d7d9ece8c1b25afb04010210879e24afb0e93071e8162a52fb0afd078182c0c0b093e7d8da0890325cfb0afd07b98138c17193a7d82b38139c098e042707a38143c0b2e36cd1c3ec2c7c50fb0b931c344c1f6178a0b0511544fef61ee60a2d1d6a8906415e629e895dec2e541f2a0e5505aa8580416960f4b17ce811bc089e0a4f07278153c098e0ec705e38109c154e0a97022b8123c0aae0e8f02e382c3c1f2e31dd02778179409be0dff077f812b4690a047f1d6a8f4744f2a0bfb07fd8281c159605cb02158386c0b360487024d83b6c607a0be5054f817941ee60a65077983f8c3799303d82f281654153e2d1d058f8db345f8a39dd079c82be4084a052507cc83c143cc939dd877e8114c6c3931dd8daa894341da205d105c88384409de0b8902f283dcc1ffe04df054e837fc1dfe047f058f8eb5437e23d1d1f1282e4c17f60ffb050382b2c0b96042b054d839ec160e04870523812ec1db62d1d1c2e839940aca04490779812f409ba0fe307e6828341c99385d82f2815e40b2a0ab91e764fe7615961f7897ceca47425bd379d827987e545b6a229507be8177423513d9d86ff83bfc09be351d1cf6811fc145a249d070288c74155a1aa305e38171c1d6e0b0f1c1688794093a0a7e924ec11bc160a05e5058f83fe44f2a0a07021583b6c463a3ad5168e82a7a463b19b519544f476743a0f72968ec2e4c5ed9351d872a898724a3b05051b4c8a6b2523b0e5517544c4760b8e25c5120e4f8764a1a2e1d8516811fa6c3b0a2307c949876155a39a49d0ec2eac1cd636290565838ac17f60b870c3a490761f120f47088286d24098e0ea90b074bfb60bca0f250d3849fb60bca0b65059e83ca267db0f730ce1897b27bdb0f730a408a9b44bdb0bb307794e7b6165a34e494f6c465415f931ed85c4817941ee6059502328299408920ef3026e8d24245db303102004f3b6171205e505f281494164a04490a0c84c6c57d2241897b6c17941f4a0595029282c9453d2241891b6c9d9415a53d6d85e38171c4cd9356d87eb8103c2ca20f7d07c4813cc7f8a1e3107c587c924cdb2d2516124e9b64daa37349536c2e240bca0f7302ca85204144a0ef3022482cf46ed1306d91e68387c14020efd16d682b541daa2bad9bf483b7c160a0a110ed44b6b64f9a045502df82ab47e5929ad8500813cc23aa3595027e83df416020add075a860a417e61d05055e83fd2695b05e507f183894279528ad85008f1d4605a22949f96c28445e5b0a01077e86a8c178e) (ReplayFast.packedGroup 6 0xbc702e383a5c161e1da51c16893aa5acf2b27058e8c59c0abe3acd05cf4c59e0bca040517334f99e7a4e0ef29733c8f34155e0edf07cf817bc097e042f16e54f19e0bca0f73051883c9416120aab05658166c0ab604870782897b439213ba787b7811744e4d33a79015829fa474f39a71ad38a1ca5b4f0adf15534d69e0afe0b7f13934e69e1ffe0e5f05af83d7c414d3ea785ff8dc9c09be0dff077f88a9a554f052f02378cb1a454f0b050d34814bc1c5e188b05378829c6f8e2f2c9053c3cbc15de0e9f13934dc9e155a188a9393cac9c684e0b3e9593ccb1c6c4e0f9e9193c168c758d3d2785d9895f25a4f0a01077e83ffc15aa0ed502cf83f7c087e04e915d64d89e1bfe3427191382b7c46f93227852a82b7c50960eff14394d09e1f1204f3052e8397409d20aad12e38f71c1cf937c7852a815547ada35c695e3c171c161e382d1f664f71e17ee18431c164d71e1eaa3be492e3c2844155a0b051fc182fdc081e04c705e383d1c58e53ac7966382c74658f0bff029f827fc44952cc7827482c14460e05e505ff814fc13fe05bf1c0382c7c1eda0af1112383f94142a1df105d583eac08d639d3055682b2c0b960fcb05558296c17d60b5b07bd8284453b5224794238127c0b8a0aad05088bb0c47552847820082e240bca0f73059882c2415560eab02d582b2c0b960fcb05d583dac0bd6055b02bd8121c16d60e5b02ed811ec088e0adb0acc8cfb4760e0be505328119472760ef302248d2b41eba043317f6839b41f020f349d83c2e240bca285b07b948c1e0bca0fa5153d8c41c700e0b3102128e90a620f37fb167d4841e0af60b7b027d82bec159605cb0215838ac15560b5b022d828ac1e0a2afa9c03c2ffc0a7e09ff02df829fc0b3a3c4a9bfdc121c150e0e8705658172c1f960aab05ad82f2c1f360f0505ff814fc13fe05bf1e258167455f60af1053f4abee08020b090fc1814c42fb12cfb85ff814fc13fe05bf024f8f12c0b3a0aad053f82bc446f60aa1076c89c6a66f73e1d0b0048dee0bca1bd9024482aac1d5605ab05658172c1f96059b02ad811ec15b62e9b02ca4a9ee0bca0afd07b9828543be20e691b0c82eac1f56046b07358e74c159605cb07e5838ac17fe053f04ff816fc15560a5b05fd83e1c17d60b5b07cd82e1c14223c4b02ce82ab414fe27db05788394c6bb60bfd1c9d8127c1e0a05c50e4887e0c6d920f990779838e4478a0a97074b811fc098e0bc707a38f10a72770b3114be4a4ee0bca31ab1e6d83f94142a1df105d583eac08d60e6b05658172c1f960e2b05558296c17f60beb05ad83dec170e0a9f13edc2bf415e21f7502d18a76c6bb6197905fe4d76e15fa04c307d982d1253b70afd058f860942c0223ab02e28127c1662324914be89fa44bd53cdb854f82bc461363b950dec8122415560eab02d582b2c0b960fcb05d583dac0bd6059b02ad8121c1cb6047b056d8966c163e1825187e85804705a23ab02e28127c166233ed11b682e240bca0f731dcd8a16e0b2a14810d4a828941de62d7d13f681122773705e507b982f9414ca297d07798104c68c9259b82f283dcc5a560fa502ca8b34c5d370afd07b9860e41e0a1f790261872440a620bfd1b6482cd41606271507794c26e4356282d02d18e46c093e271b82e28a7ac2c020e4f02a782f1c084e0b0f1a448769272370b8902f283dcc1662346b058482aac1d5605ab05658172c1f960bab02f58156c1cb605db023d8111c15b633ed12f582f9414ca046514be83bcc089234ad021983d742e2925eb9176879e4352929eb8500817941dfa23ab058f83e9468d6049f187582f1c0b8e0e9705878769449d70e39078c81264206930eb87c481794094e05a707eb83b4417223e6b0298846e43ef20ac105658136c0b2a0fc5026a816a41ea13e6b85c482c24155605ab056583f2c17560adb179a8463467d1346b82f283dcc16620b091d2182aac0b560e25056583f2c1de60adb1b648b6aa475711d50b6a8acaa5b5705e507d28e90c29020a2508834c6ae458605e490d5c1794555616011286811fc45863a6c9555c1794153e0ac505788a0b45a560b1f08ea8c3f42daa382d159581714093e0b31184982c22565721cd05e388cae0b4e05e718114b4ae0bca0fa5151587f8417f60407056583f2c0b560b09029882cc43ef12a2b82f283dcc0af622fd05658136c17f605950de08102c1de5202b82f283c541d2a19691c6983a1c1f960bcb1d448a0b4153d2dcb82df8fb2c32d20e8707e583dec34323acc9f65cd73434320b0502bd82dec1ef60afb05658172c1f960e2b055582fec1d76046b029d83a1c1456324b15a5814b450f92b4b973e838b40bca294b0ef885bc4153e0ac51d894a52e1ee604ef05ce829fc14ea0b93026981734082610b49925ce54c163d224b82748f12e0bca278b1c2582a545095384b94398a12e155a0b05050888df448e60f45102149e2e0b7e340b14398dc2c1db20b050e32810440b8e04ef05e38393c7b9a1601023f8c34c0a5a0f45054f81714093e308b0d0c815ec15960bfb143e8c02a6117306d1f898eb54153a31d29b85c2c141c5a05e5100584104178e05c707b38842c1e8a2a53100a88b0c09dd210b9b05811fc4ac63cf29b05cf50c4a1a0a7f0b008a94c336a0a9d1e698c1b2681705e505fc83fe4140a300b970982c7a4017287302f2812b408fe25631e7983d14160a2a530b008113c1c9e054f026382f1c084e0a9705878abcc0b4605391a4485d3255e7306d12a183a7409dd3cf3876c82c144ae63f131a898c1b453da2bbd05038a94c085619b5054f817141db61df1054e8b4744826049e92b9c168c3432057b056582fec64e60e550b008393c178e21cd1c3e4c9ce54a619b502e28b04a58e70a01165983bf248e70a01155983bf250e70a0102f283bf414960f150cb48121c1d0e0acb07e582fec17960f7b04ff82ffc0a7e383302748e2cc0b461a1902df82c14155a2ab3850884104178e05c71659c3a5c1d6e0b0f1a964e2ce5e6605bf05828c34c6ba619b49799c2ab4160a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x22b782068f2de15be05e511618d39a496f0e2f02378387c1ffe2b37057783a7c1cbe2037058e8b69a566f188b050f8b4dc1c7e2036969bc2c741c7e32c6929bc284409de045d191b8d8dc7d4e0bdf161b4d8de1f120e4902e7811747d4d323787e7812bc147e3436961bc2dfc706d34379693811740add383787ff83ebc774e0e7e901bca7341c5e0ed902378387c71ce0bff07bf829bc0a7e05e507b983ffc13fe0aff056f8cb1c09d20aad1ad28167414220b051c0382a7c52760af119bd8ee5c1fca0a150ef88df9c17560fab0235829ac1cd60b1f05658172c1f96042b07158e79c1e560aab078d83e1c16b60e4707bd82c6c170e05c5059c8127c16623249182b8f49c410a1c9507794c15e1ee634ad15a183bcc4c5a0bb311764ee5e0bca0f73198b8fc5c163e39e702e28127c16620b09055583aac0b560acb02e583f2c1c360a4702558126c088e0adb059c8c25c17ca0a6514614c25e1ee614811f334fc5e0bca0e7907d28d45c4c2e05c5024f4cc5e090e282d056582aac4d113517850083bf44c2e2ae7024f8841c78ce19d913b38c3aa4c2f0b8902f283dcc16623a43058483894144a0aab077982b2c1766059305d58291c608537e78ef882eac1f560e6b05658172c1c560bfb072382e1c6dcd39e795e38da642daa11d505e389834465536e787b982e4c7a4e16689573c17940b2a3a43026d814c47f3934e79ad28cb1a49cf2d2713934e39e1ffe0f3f076f82afc167e0eaf075f8b59a4ecf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3eca93bbc11bc0a7e217702df838fc564e0b1d02ce894dc674e3cb7119382a7a42ef0e3f1f3bc14bc4b6e0a6f1c3b8287c479a0b1d0c45811bc1c5e0adf07bf8cb1a70ef0fff057f8287c1c5e09ff02378b6dc163a38e707bf8167415be33a71a734b6de474e0a3f1273496de08de0a6f07bf892dc143e188b071788adc71ce29cd058e82b7c658d) (ReplayFast.packedGroup 1 0x26f827fc1c3e0a6f0c45814bc17fe1a6907bf8287c1bfe0e2f077f82b7c4eee040d0237838fc7cee1a1907bd83f2c1d0e1969029f8aa9c163a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 120, 145, 169, 182, 193, 206, 248] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 248).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h79, h85, h90, h113, h120, h145, h169, h182, h193, h206, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b91 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)

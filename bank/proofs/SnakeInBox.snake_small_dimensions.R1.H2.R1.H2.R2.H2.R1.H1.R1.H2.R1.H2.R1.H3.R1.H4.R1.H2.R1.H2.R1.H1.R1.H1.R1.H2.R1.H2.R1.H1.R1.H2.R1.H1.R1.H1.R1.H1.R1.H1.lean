import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(45,true,true),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(45,true,true),(31,true,true),(55,true,true),(7,true,true),(7,false,false),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 10939834499)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 78582687194285503361908741)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719709601923)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 109410601984131) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177464438922))) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 88859811084653856798556166))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573461) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 135801968418983)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136616439954784637960077444)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 43435608825863))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625468941)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 62128917192783) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172850320))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672045637)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 135804653084887))) (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 1843297) (.fork (leaf 106390194929471083827036192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 135805190037671)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 16980599019) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4473253) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4440501) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4440517) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4456943)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1925131) (.fork (leaf 942091) (leaf 1138803))) (.fork (leaf 10200743955) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))) (.fork (leaf 37850546188) (.fork (leaf 38253281302) (leaf 38387613732)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 40267268206))) (.fork (leaf 40535769206) (.fork (leaf 5046837) (leaf 5128809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5210739) (leaf 43491762747)) (.fork (leaf 44297167421) (.fork (leaf 5489301) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 46444913219) (leaf 47116083781))) (.fork (leaf 47250317893) (.fork (leaf 5833407) (leaf 5849793))))) (.fork (.fork (.fork (leaf 5915337) (.fork (leaf 5931723) (leaf 5997267))) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))) (.fork (leaf 6259443) (.fork (leaf 6324987) (leaf 6341373)))))) (.fork (.fork (.fork (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 6488847))) (.fork (leaf 6505233) (.fork (leaf 53962023513) (leaf 6513241)))) (.fork (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 738238467))) (.fork (leaf 738254851) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 20341569134595) (leaf 20341837570051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 92919001325703) (leaf 92919001325701)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 113811198697607) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 17044108140551) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 31337759285257) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 101715094446217) (leaf 123318403422882320981606548))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 121506840682651))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 88521357615255)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125736550106432867944038544))) (.fork (leaf 124806046703747) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 25841275035655)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 31338833174537))) (.fork (leaf 57728185999369) (.fork (leaf 97318121824421) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611181998220) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 33538661720085)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 94300641405253634983526424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 138001394393243)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 12953575609) (leaf 12953559225))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 124808194449539) (leaf 46734412161093))) (.fork (leaf 55530236715013) (.fork (leaf 136617030286625992909299906) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942))) (.fork (leaf 127007486189767) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 128107132035271) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128107132035269) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104501263) (leaf 61028197523471))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945487) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 1712209))) (.fork (leaf 62128917192781) (.fork (leaf 140244250521373594172883088) (leaf 51133264076869)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 51132995510293))) (.fork (leaf 122610110881943) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 136903762043033) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053652125))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 64328477483107) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 125909316706469) (leaf 65427989127267))) (.fork (leaf 65427854876711) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 127008828350631) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 149311710749391465442033838))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005018599603)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 151124878140404171691163828))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 141303956283609))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 16980598971) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 4342029) (leaf 4325657))) (.fork (leaf 4325659) (.fork (leaf 4260127) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4358443) (.fork (leaf 4292909) (leaf 4243763)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4276537) (leaf 4227389))) (.fork (leaf 4292925) (.fork (leaf 4260169) (leaf 4243787)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4260175) (leaf 4309327)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4358509) (.fork (leaf 4227445) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4505987))) (.fork (leaf 4473221) (.fork (leaf 4473223) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4407703))) (.fork (leaf 4473241) (.fork (leaf 4440477) (leaf 4456865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4489645)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4424133) (.fork (leaf 4506059) (leaf 4424145)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4538839) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4424165) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4456959) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 1597579) (leaf 13690830859)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 1794187) (leaf 1925259))) (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 10201751576)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))) (.fork (.fork (leaf 1532051) (.fork (leaf 1794195) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 94568200896536) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 136349643374616) (leaf 11544059948)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 13691543628) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 12550832180))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 136351522422836) (leaf 136351656640566))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 1597531)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 1990747) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16644989048) (.fork (leaf 38119047188) (leaf 38656098346))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 40133034092) (leaf 40401535092))) (.fork (leaf 5210681) (.fork (leaf 5390985) (leaf 5472915)))))) (.fork (.fork (.fork (.fork (leaf 5538369) (.fork (leaf 5554845) (leaf 46176444995))) (.fork (leaf 5636775) (.fork (leaf 5702213) (leaf 5718705)))) (.fork (.fork (leaf 46981849669) (.fork (leaf 5784135) (leaf 47518786119))) (.fork (leaf 47653020231) (.fork (leaf 47787254343) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5882565) (.fork (leaf 5898951) (leaf 48458424905))) (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 49263829579)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 49935000141) (leaf 6021709))) (.fork (leaf 6431319) (.fork (leaf 6570777) (leaf 54633194075))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 4 1 (by decide))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scIncC 9 4 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scIncC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 33] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 39, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scIncC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scStep1C 10 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩, ⟨(sz.scCapC 18 (by decide)), ⟨(sz.scPropC 19 3 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x56a016a87350335604d418d5046a006ae1f540f5503aa0daac16a806aa1d540d55e0554195504aa00aac3ca81caa06541a55c14a804aa1c540c5581150215400a83f2be0f9407950dca05cac07283b2a0d940595c3328132a01941e9583a501a543528152bc0528392a0c9404958225002543e281e2b81c506c541628062b0e8a068a814506457e091401150f0a070ac0c28342a0a140215c3828182a04140815800507f941fc80fcbc37c817ca03e41de583790179433c813cb807907b941dc80dcb0d72057280b907397c19c809ca18e408e5803907d941ec80ecb86d902d9406c83acb06b202b28659025978059079941cc80ccb0d320532809907197063202328219001961fa40fa503d2fc3748174a03a41da58369016943348134b806907a941d480d4b0d52055280a9072978329012941148014b0f92079281c906c97059201928749034960524192504920092f8789038940c48344b0512011287090309702120412800907f160fc407c50de205e2f01e20ee283710171619c409c500e20f62e0ec406c50d620562c0588398a0cc5f02620c628231003161f440f4503a20da2e0b4403450ea206a2c0a88328a09440145e1e440e4503220d22c1488048a1c440c45c0888108a00441f8583e101e143708170be03841d8506c202c2c3308130a01841e85c1d080d0a1a840a8580a1072141908090bc1108010a1f040f0581c106c141608060b8741034140a08320b0482008287817f0702030286810281602041c0506020202e080400050ffc07fcc0ff037f20bf803f9e1df80df902fc0cfcc13f003f21ef80ef9c0df035f20af802f9873e033e409f031f3e08f800f90fbc07bcc0ef036f20b780379c3af01af205781979825e005e43cf01cf3c0cf034f20a780279871e031e408f010f3801e07ee41f700f730ddc05dc80ee7c3b701b7205b819b9826e006e43d701d7381ae06ae4157005730e5c065c812e062e7822e002e43e701e73039c0d9c82ce00ce70e9c069c814e064e6093801390f1c071cf818e068e4147004730e1c061c810e020e7001c0fec83f601f661bd80bd901ec0eecf06ec02ec86760276601d81ed9076c036ce1ad80ad9016c0e6cc19b009b218d9f8236003643eb01eb303ac0dac82d600d670eac06ac815606566095801590f2c072cf032c0d2c8296009661c580c59022c042ce00581f9907cc03ccc3730173203981d99f06cc02cc86660266601981e99074c034ce1a980a99014c0e4cc1930093208980099e1f180f19038c0d8cc163006321d180d19c0a303232091801198786038640c33e1a180a19010c0e0cc1830083208180019c3fd01fd207e81be982fa00fa43bd01bd3c0bd033d209e801e987ba03ba40dd035d382ba00ba439d019d302740c74823a003a7c3ed01ed207681b6982da00da43ad01ad3815a065a412d002d30f340734819a069a7829a009a438d018d302340434801a07ea707d403d486ea02ea603a81da906d4ff02d40cd4826a006a61ea80ea903540d54e0aa802a90e540654c0950115200a81f29e0f2807290d940594c06503a520d280529c3250125201281e29838a018a434501453e02281c2906140214c105000521fc80fc9c0f9037920bc803c98772037240b903393c139003921ec80ec981b206b2415900593873203324099031930464006487d27c1e900e921b480b4980d2075241a900a9386520252402903c9307240324869202927809207124189008930424002487e203e2703c40dc482e200e261d880d8902c40cc4f8262006243d101d1303440d4482a200a270e44064481220222600881f0907840384f0d84058480c2074260d0805090c840484e01081e0907040304c341014120209f8702030240810101300040ff883fc01fc70df805f880fc077c60df005f10cf804f8f00f80f7883bc01bc61af00af101780e78e0cf004f10c780478c01e03ee20f700771f0db805b880dc075c60d7005710cb804b8e01701e7107380338c34e014e202701c71e0c70047104380038c3f601f6207b01bb1c176007621db00db1816c066c41363e01b01eb107580358c3560156202b01cb1c1960096218b008b1802c07cc41e600e63c3660166203301d31834c014c432601263804c078c41c600c630d180518808c070c7c186008620830003187f403f440fa037a382f400f443ba01ba302e80ce882740074787b403b440da035a30568016887340334702680c688234003461f500f5103a8fe1b500b5101a80ea8c1aa00aa219500951c02a03ca20e50065186940294404a038a3c18a008a20850005187e403e440f20372382e400e443b201b2302c80cc8826400647c3d201d2206901a9182a400a443920192381240224401203e230788038886c402c4780c4074441a200a230c8804888044078470708030886840284602101c110608f81040204400203fc307f003f086f802f8701f00ef083780178619e009e100f00f70f0770037086b802b8602e01ce106700270e18e008e100700fb0c1ec00ec21b600b61f01b00eb08358015861960096100b00f30e0e6006610d300530c04c038c20c600461e086000610fd007d0c0f4037420ba003a1c3b401b4205a019a18268006843d43f0750035086a802a8602a01ca106500250e08a000a10f900790c0e4036420b200321e1d200d2102900c90c124002421e200e21c0c4034420a20022187080308408401043e00201fc107e003e0c3780178203c01dc1c1b800b8219c009c1807007b041d800d83c3580158202c01cc183300130431801183803007d041e800e830da005a080d07c3a801a82054019418250005043c801c83819006904148004830e200620811002107801007e041f000f030dc005c080e00760706c002c086600260601801e8107400340f86a002a0405003903064002408220002070f80078081c006c060b0003010e800680f02800c808240004061e000e0103000d00e0a0002010e000600c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94507978273c1cd20839051d838ec15d609eb067583b6c1c820e1906cc45cd615960d9307e5875c432b115358629822ca326b0acb06e58364c1ca60fcb04b583aac37e11435863d829ec1cf6097b0575827ac17d60a1b06758316c1a760d7b05cd8266c127604090d8a82a3c305216550a2a8234419a20c9105f081044390209910f8a459563d2a08d106488425238ab04090a2ac374c1b260ab30c0c47e5619aa0b69079883702272b0a01042c83e6416d20e19072047a561ba60c3306c98354c12d6149584d58625623821bf0884ac2e443e2b1149042f45c56238218488d8ac73e410d21c65066b85d941a1e0b45020482b942a8a1d7104cc851641ce609730468833441b260c5306488436415660f0b0544821241bc204150dc483e941a9e0e7904dc45d9614020a090572835e41cd2096904e2830e423620e41078a8758238cb0a01050482b94318a0d0f06bc839a412d20c3908d88273c1c820925050a826241c8a0bc107a4844941b260dd3046886c96192209b906a7854961f221949042f444960802040904c982acc1de608410544820c41bc20cd105e983f4c10660f9306298394c1fe608b3044583be416e20415068283de2318b0d450aa2875c413320e7306c982acc3fb115458200810241f960c2b07158364c18a60d5306e9839cc13660953046883344113210d9049082a241bc208408f42c280415ca08a1069486fa4151e1f7906c98374c11a20cd10648827843b520c7b073d825ec15d60beb050d833ac1af60cdb049d873e415820e41053082c8419d2040d07528217c18720f91073c8353a39f312490572453e614020e610630839023ef30a0102048282415660b73067983f2c18b21a990687875c43fb20cd70730831841c820ceb0775837ac15d609eb05f5828ec18f60efb064d82dec1cb6121902048282415ca09ad05ba83dd420320eb5073c82cb41a9e0e8906c4825441512040d06c8839943382085e8fecc10241a8a145904688334413c21549063d825ec15d60a1b062d824ec21b218d9862482a2221b30a09057283d241b22098906a7839e42361195985d68272c1b960c530729825cc1d561d988a2cc2eb41fa60c3306298354c12e609ab0eccc3a6413320a03020182174123a0aec8d4cc280408120a0905728298412c20d790720833ac1bd60aeb05f5828ec18f60efb072d8406424330f1104c483d2430330a2d054444066135a0f7508d882cb237d30a0106ac860a423520d0f06b08298412c20cd70720833ac15d60b1b063d876a41b260ab304b5865a42a91156985f08210232d3040907518278411220cd106c4820cc15120e5306e582d341b5a1ba9861684ea6155a09628ed4c374c19a209e10aa4446a6080204090eb884ca41b2609930559825ac37e209ab06a986ca6186616c88994c2eb41ba60e730455833441406040304de8336415da085d054c460a60802040907e5830ac1c560d9306298354c1ba609b304a985b2611a20cd105f08104420e114c985658372c1b260e5307e5825ac1d561d710df8455261f9a0f748ca4c38d408191149851a810323c930cd50720459261b1209888d24c335410e91249851c82c541071144984b48216230930a030201826f4177a18888dc4c10041ce6097306c98314c13260fd3042083a4411a1128986168258a39130d53071582bb231130bad0751835f41efa1b0985768258c18560c5305b54642608120a29071482a222c130ab304d9836cc1b260c5306a9822ac18560f6b0df8c2eb41d460a030201826f4177a1ef18576839f412c51af186968258a25e30c5307e98334229e30d29020a463c6114610f18ad882aaa3ee30d93068545dc620c20d0a8db8c3e4c17a51371848883d423ae30bad046e870c232e3040107e5838ac1b260d5306e98254c1ea209910420441c615120a91042045ec615ca09a505a444ec613960f230ad8c314c18d519b187c1827e2236312b1057247ac61ca60dca8b58c31ac35630c5304e544ac6174a0c388e58c2fc41e420d9b05758246a3e6309a30ff082a8c1946084304e182d8a32630e2b06a98254a3c630beb05c387f8234630d31059887a0238630edd0576450c614120bf107f883ec4126209888de8c282415ca09a304d683524131208b10596823941b4a0be3074a4534610e209888c68c364c115510d1873883b3417e1175187d683bf41bda093d06fd82bac1a0d115186c982b2a3ca30f6905b4837b41a320e408e28c222c14060e53075544146175a09290666810541a160f0b04458364c18a60e5307e5831ac1d560aed079182e74080510918675837ac15d60beb064382e1c2a231fe10651464463fc20aa28888c2eb419e60fcb057683a741b3a0b388a08c3aac082a0e53044547f8615ca09a3074982a4c16c51de1894083fea2bc30ccb07c9820aa23c30b6907b4863822dc30bad020583f2c1e0a08c30576463861c8210e186f687d8608360a1b020346d86128a0b830bd04758613120bb10458827c222c30bad0b90835f414ba0403079a82aac18a60f8a8830c364c1f951fa187c185e86114609f90435876861f260ff28ad0c2b6c1f3119a1857582b6a234309d90501823cc1f260caa8950c280c39430a1d0451452861b260faa8c50c2e0c15d910a186fd82bac1b35172186be8100c16721d2184558364c19e5192185758316a22430bf105d8826222c430adb06cc4688616aa08408910c34641bd91c2187d6830f41fba0dec8810c5f0408051fc184558100a2f830bad055a832d41aaa0f9d05764670611fa0f3888e0c2eb416ba0cdd057646b0608120bcd075147306175a0403050185d041c3a1b408ba0c253415691b41857683e74129a0cb48aa0c10241d460a63073182a222c830409044f82ebc15111c4187d6820f417ba0dec8820c3eb41b360b9b0575827ac1bf60e1b06f683b541b811e818720826241bd6128185f58396a39030401020482dbc1a3e0e5f0c8045c061f5a09a3069e822f41fb20a8e8c80c2104151208530b00c314c13651a0182008102413260ab304208287c1511) (ReplayFast.packedGroup 6 0x96b06b582df412fa0d9307c982bb41f560bab050e8248c11460c4506614401e2d620dac8ffdc3a34189917fb8e50821f237f70ea306158314c13660b6b0d78859023df7123b045545bee15d60cba8d7dc3fa41b3112fb84568258a39f70f7d04b283ce231f70a01062d8396c15d60beb056d837ac3e75157b875187d6c1155117b8c84836b23cf70cfd04b183cac1f260d6a8e3dc364c1665147b88a8836b230f70ceb06f58106c15d60beb050d8321c170e040707d68268c21221fe106e183b0c15460ded042182d8a3e771449072045cee1c8208e906f644cee1d460acb06e58364c1ca6096b075584d6a34770f410668448ee1b26171a8e1dc100415960dcb06c98394c13260c4b052583f2c10660eab063a8234428b60d4105be821041442185b06fa4436e1d4208408fadc364c12d60e2d04b144d6e1ffa0dbd04b14556e12d60b6b06c98314c1ba608530a668234238b70ca504ec4516e20b60bac8c2dc32b42e35105b85fa83ff4133a0fed057644e6e1ba60c3306c98354c12d609ab0b4dc2eb41d4604030501825f416fa1b7c884dc10241f120af08b8dc10241d460ab304b586bc41511191b8f428648c13c2181b06c28506c33c60cd68a0dc34a43419181b8cf18335c1a52040105008282415ca0ecd0cc582a3c16220f110a95824541e2a089505948262418b60a5b072d82bac13d60beb054d8366c147609bb059d82dec1bd617010720821a417820a7106f883f441a6a09b504aa822c41cd20d0f0d9283d441ba60bd306c983e4c13260b5309968330410811d2b86c98292a2a570a090f458712c17820a7105f88366c15d60c5b06bd826241e920d35020483a8c1f6a0d5d0516830b415120ab30759826cc1b660d9307c98314c1aa60dd304558274c10a60f6b066883d440806158304b182df410a11c4b8500828241c820ceb06f582bac17d60d9b072d8534417e1198b86ac86c2c26251e8b85008282413760bbb057583fac19d60c5b07cd844841c811b0b850482b94241618b3072482ca4112209890c9082c6a24170a01050482b9412820cd507608344435e60b290e09826241aba0c5b0575826ec3ee51af38a8983fc41aba0f9b07f582eec3ee709b50a398343c26e7132d0eb9c264c10a6095306c98314c1aa608ab05b5838ac37e11473820082c64146a085f0cb887acc1b260f5306e9821841f820f508f59c10041326096b042086fc41f82159c8c59c7ccc15d615328f99c282416360d9b04488252422391533850082b9419d60c5b069d835ec1c820bc10d6983f2c1c560d9306a98374c12a60f510ac184cb429a60d4f04bc8343a35a714530a6987a541ea114d3850482b9419221949042f82e441f220d4f04dc83ae419ca041904c48343c1b120da10e404514e15ca169306c98374c1ea20c910ca48217c1f220d4f04bc8700c1a1d169385728264c12d6132d0687825e41a9e158306198354c292913138668860a43d2915138500833541d821e13843a83fc41776121387f583e6a38270a0905728392416520989062d82bac163609bb0d248224233c709290fb14478e1b2618e28f71c2d34254516e386e9820cc1b260e5306e58638e169a0a2d093147d8e081212cd05a6833441ba608330e2a8364c1ca60e0906e58498e185a1c638b36836b228c70bad075183d14199a08a305718287410f91da385658372c1b260e5307e5825ac1d5618948951c10241d460a2d06d6830b43e470cad045682a2412c60db306a983daa32470ae50694843d4309a1d7d044a8608c259a0cd68c11c2b9438060d0f04bc835e41a9e0a8f0aa4831ec14f60aeb04f5833ac18b60d7b05cd84a0c1b260dd30455861242286095306a9838ac2381114382008280408121d030ac1839041282084107e083d44082211c105448760e2c020c2a8ac1c10041782084106a083d44192215248941c264c15660fcb0b8a8102413560d530619860643a070401050084c741b220e4107a882f0424070d4104204700e265a0ae505d683a8c1326085304a98364c18a60d53045582dac1c561d710df88280c08060a8f073c8353c1afa0f7d0dbec2bb4157a09628ebec282415ca12cd066b87ab423ba0d0f055083684265a099304298294c12a60d9306298394c1aa60e7305f98342c11560b6b06f9838ac2a921d71063d825ec37e20aeb050d82a3c18b6093b0e7c846c41872086904c4824941d4a0f4904e78720414620a45020a83be41932090507bc4477608020409058c861b42a920c7b053d850b415d609eb0547833ac18b60d7b05cd860741282131d0f4e8364c13260ab307e5825ac10820a8908e083f0408221bf10acec3d4413560d53061947a760802040907a98374c11560fab0430878741f820a89020883d42263b0a0907a4826241262111d876683fc23c3b09b306d98314c1aa60c2b07b5864b2303b04010500810241d460e4105e0835341b5a0a2d061683cb42cda0d9307a98374c10c20d4107a88324413920a0d05448217c1b6608ad06a983dac12c5166d820483a8c1566096b09d482a2230db0acb04e58372c1b260c53072983f2c12d60c6b0755864b23d5b0a090572826b416520f2904c48316c15d60c7b077d82cb41ee9132d820082a841b4208408c96c470437e20a8f0a1682dd419aa1bb50f3a450b618f60a7b073d825ec15d609eb05f58286c19d60c5b05cd8266c127617650e7c44b36169a1f4d0a66c100413420ca1042047d3608120ea304c98214c1b260c530565826cc16d60a2d06d68493637520a888e26c2ca41e5209888c26c3614341a0cd705a685234159609cb06e58364c18a60e5307e5825ac18d60eab0f3a4523608020ea30516836b4185a09a10650821043902085305568314c16d609628d06c2b941d4609c507628343c139e0d4d06ee83e0c11460fab06358364c18a6096b04e582aac1b5a04030a7ac30b431eb091304b1443d6286a15488fbac280419d608fb067d839041d1a0a71069a831323ceb0ea306a68470414060403045183c8c11c60a1304b145ed615d60d7a8ddac2804188a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ea18ea7828025d430fad06758106c15d60a1b06438101c5b020aa29650c328c15460dc30ac74e28615d60feb06fd8376c7e4308590f2883e626e430fcb06158364c18a60acb04d9845ea7a430bad07f68107413b125218452810441db12921820081024175a0d8105c083b4413a20aed0478871ec1f952221852d8256c13d60feb059d830ec24ed282187ed834ec24ed202186cd83e6c15d60feb06758376c27292bc185de8716a678331c1020448f061f960c2b06c98314c15961fc714e0c2dac540131c184648332427ee08d09760c617c1d4536c187518368c1b7a157b05014cb06175a086d050e8b306198609229a60c2eb41d460fcb04b58a80437e2096304e584f7c14260c53050e831ac12452341820483a8c122609c90756495061b260b8b0455832d4156a040307ce835542afd264182008102460022481056583b2c13960dcb06c983e4c18a60e53055982b4c1166083305448334411a208c90488823041ee12d8186218290c3a1d258184b585d7a73030bad082f8364c11560fab05018100c11460f23050e82e742afd228187518f2061b4615de9640c374c3b1d3481846082102490304090751836b4185a0a2d0b368364c1ba608ab080782344080609c916804f406188617469680c244c349e0a889280c2b2c13960dcb1880c364c18a60e5307e583e2c1d5610209d00c2274374d2a018751853d41b592201845583aac1b260e5306168e006145a0dcb0e314c006080204090c14873fc37e2096b05b583dac1b260c5306a98374c10a60db30b64473fe080204090455826ac1b260d5304c982acc36511d7f85d08436a2aff0bad075182bb43ede0fcb0489851ea24ff0ebd06de87bc228ff040102048631c252e0cd1086b8284420e11dbf87e58364c1ba519bf85448278c1b9204148b5fc2eb413de16410ec182bb2297f0ea304b1821f412d60d93049546cfe1346098705238529a2a7f088d04da464fe14020a0906758316c1eb60e410de782622287f0bad0739822ac3fbf0e99042e8100a37bf1f2f04b144f7e1d9618f706e54577e08120ea305718278c14060eab0f7d8394c11160dcb0b97810523ebf116f020445d7e08120ea304b1859b412260b130524850440805165f87518417c1b2608ab0ccf8617e15c60a02882fc25ac08120ea306d68427c12c6129f0b8d4667e175a092b045583eac2ff60a02894fc372419c61faf0ad88228a213f0ea304898384c080610f107914747e1a9a12870c43830b43ccd1e1f8559826cc1b660d9306298354c11560fab061583dac3ce91bef86e98418428b11def84f582fea2bdf0d9304c984cb223df088d0c8d47bbe175a091d055e826642b5e0d930739463be1f260eb30c0c47dbe175a1b09075146dbe19e21fb706d6475be17e2143106388390222df0dc90756479be164e0f27044683dd4146a0c7b0bda8103220df0911066847ebe1d460f0b0555810541dc60a028ad7c2eb41d460fcb04b58258c282e173707858247418a6097304cc47cbe1b26096a8b97c37241b591b2f8500828241bf60ffb020382bac17d60a1b06cd8396c08360ff105f8821c414e21e4f04c446f3e17620a5104144773e1b260ab30b274673e14021a31050447b3e1f5a0d9b042d82bac14360dfb04c383a1c3fc20ca30f9882f0c1bd91d4f87f882fc414e2198f0f27c24c41c81164f851685502349f0ab307598364c1f260acb066583ab41b59178f86e982b2c1b5a1d8f84e4823422b1f0a4306f64663e14020a090438829c41312188f07204723e08060af5065a4623e18b60d5b09d382bac14360ad50e4b4743e39ae0dec8a87c100419a210d70468825d410820e91067e83ff2281f0f9305c94603e11960eac8807c374c115608d1077a8100a27ef040105658372c1b260e5305d9820cc17920f5104108480a29ef0e690d7d463de1f260e53069583aac10fa0a0289bbc3334200e0b228abbc2fec1ff609eb05f582cec10761277872c82ae238ef0f930799451de1e420e408c3bc364c156510778d6382eb23f6f1ab1045945ede1ee20af10422836c23b6f08450cdb456de3a420f388cdbc100408120bad0554826a4126e0fb705448319415620b048f9bc364c340117378a0b875c438a11337850082b941f5a0979042c83e64143204190b9d448de156208848e1bc3cec197608f90742440de1402096105308390237af0ceb06f58775e15d60beb06cd8396c21a216d785048713415c912d7897d83a8a39af09a3074383e1c284d10d787f0833423eaf1357075145d5e170a0d25020a44d5e15960dcb06c98394c12d60eab0b0b4595e1dd20b048d2bc1004115609ab06c98354c13260c3304208264411a1139784e2837741bed159786cd8216c15d60a1b04c383a1c32211297899682342392f09bb064383e1c176a1fe104268328a362f0d4706b083b1a3a2f0da706b08299a322f11e7088bc3eec14360bda8b0bc7e9c1ff91a17883084702242f08ab0e9582fd2282f0409075182f141f8a04148bf3c3eb41bf60e0706f6824d412b919e785c88234223cf0ae504bc85e9a2dcf0ea30559836cc1b260d53045583dac20cd1f6785be822b414ca0f43020183c4c11560d9304754799e1d460fcb06158364c18a608ab05b58419e08061fa785be8258a2f4f0fe907cc46e9e1cba0dec89d3c3eb418b60e5b06ad82bac17d60a1b064383fec1f0e1e268a53c324c16c518a78575823ec19f61ffa8b93c37ec2e8e0aeb07498321c19451927856d8461c1bb51e2786f687f84330d1a278575833ea244f0dc306f64709e38760f508a13c2d8c3fc20ac3065147f1e175a0ea30495822ac1ffa0fed0a634671e15d615a088e3c3fd413ea0d21041a46b1e15ba0f5d05764731e13d60a7a8a63c2b8c10f918c78eb8864c426591f478b7d82b6a2e8f09a306fd83fec15d60beb064382e1c3fc2164785b183b0c1945124787d68316c1cb618fb057582fac15b60ffb042c83e641ad212208cc3c370c19451187857583fac130e0a870a8844a1e1b5a08ad065687bea310f0bad0b4d8280c0806) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b9846689ce251732fd904ab824a414f20f0d1b9cc33344e732d391c9c4ece61a160d9304c982d34299a3be8969cc3d14238217710a0b4e4e6175a0f450a0b841441e16088b06298394c18d60eab09504c8e61f5a0ae9048c83fa41bda0b8f05f68a5641b260d0b07a28505a5fb316d70786829e44bb20ceb057582b6c6b320ccf06948d3624bb329d917448376a53b313950667834a45cb13ed9850083eb418b60e5b057582fac15b60deb07fd8b8c410b134d987d68b96419d6041b05758286c15b6040708f383e64171e0ae9048c837b417da295906c98342c128a141694acc2eb41f9611110b9082bb25cb30bad04a28505c1a160b0b04458364c1f260e5307e583fcc1d5611c1020183b3466e20f9b07f58376c10b211e7043482e3c13f20d7d0c504d6661f5a085907cc84e541ed2091908704fa6614020a0907d8831c413120e41194cc34443f29229985008282416620ef106988390413120e1905288f6a27e330adb057583f6c1a760e59065c4ac6608020ae504bc835e4171e088f06688c54417c20e9104204846615ca0f4506228255c1f9e0d6107f483d942aee28210e1082bac15b611e69c0cc2b94175a097906bc82e3c111e0d7d04de82bb277d30e4506188505c15e2153507854b7a6334228209af4c3a8c790238e89cf4cc7a4490129e987a28228a63d30acb06e58364c1ca60eab02018d30414052ae98b368364c159624809e74c2eb44a020dad12a0859b271d30ea31cc08768c333e3cb10def4bda66dc204089bb4c35346b51276984c2825c41c812b698738828d4149a0cfb057d82bac13d60d9b0775853e4674121698500828241dc21e6f0693499a61f5a1b2f0e20861ec7d420d9b07cd8216c2b2e0aeb07f58286c130e0bbb074387f84176a0ca3078e8489a67530a010f40828227b530e3507904b6a6169a0f969ad4c1004175a26a9065482aa4126e0fb7054c8daa672922b289354c3a8c71520d710d60892a41f460c6305a2884a249530a2d10144e2a635823f2905a28b1246f913f29875183e8c18c6095706a2884a256530ea30739825cc1b260c5304e582aac1b5a215105014c4a62dae33709094c2eb4282e0d0b07858222c1b260c53072983f2c2b5e0973075587f7c15d938298e478d6c42f81302987a582e3240530c2d04168f724490137c98b9a836b41d4622811518881242cd93dc9820082eb41d460acb07658272c1b9617350a648364c1f260c530729829141f0a13df06398392c12d60e3307a5825cc1d56086d05468258c08060a0307be82874123a0e1d054c82e3417d20e0107184e5261ce6097306c98314c12d609cb05558992661a204029d24c2eb42afe0aed0201863441f952c49875185cd41b5a0d2d12c08a8c440930d93048987f025f130bad075183db411da090306818298c1cc60e970636825b4174608631b444c62636e20ff290c4c314c16aa37d09744c484c21a1368986a68ea224d131b2f0e104ea2663e2310904914ca26365e187b1f5083eb41b360f9b042d8565c15d60feb050d8261c1bb60e870ff0821641f323a0106514f4261b26040b07824d42614021e5107d64e426081218ef05054c42608120fab0435831ac1b260f9306298264c15660cf30595834ac1fa609cb0555836b408060a030c0c81024195a09c906e4833f41ea2040104ba8350410fa0841046c830841a7131f19db88bdc41b26099305958248c10d60c6b07c98314c1a560fd304e582aac1b5a04030501832b46ae20cfc97b8c3eac1245377182008288418693b7184918773c1f5533718eb78280246e31d7f02004f5c6159a3a6115704d5c608020cd118a88543c1d221569043e4f9c608123871054482acc13660d9306298374c166608531a38c334446a231509c38c102477620dad0db78372c119237b18729820cc62a13bb1820482b241392255091d8c7dc408293db197a88100a5b630ddd064c4d6c62bc22f5092d8c2b2c151a0d9307254c6c61a660db090d8c10241d463cb106d68e60416260a4908e085dc408293cb1875182b2c13960dcb06c98314c1ca60fcb063583aac23820f2305098100a56632ec104b14ccc615960dcb06c98394c13160c4b052583aac59a20ffd07de831d25c630f99048c838642e753a318b9382b9254630ea304b1825ac16d60d930629822ac18561d710a1f8280c3dde1f6e97e8c2bf41c1937d187c582ad24fa30a09062d83d6c1052098891e8c34b43edd3dd187c887d7a5ba30ecb06e582f2c1f260e5306a9823cc1a560eab0645894841d460415068983ff4125a087c9668c471c080134d18208822941bb138d186c98264c299930d18751836b41a5a18f497a8c3a8c12260eac93a8c102421360c490978822ca46a30401067882bc41c42348092a8cc54419e2153507e94c5461e1a08d090a8c2b8c2cd93e5182048312419a13651846482a4469020f709528c3a8c12c60cfd15e084cec12213451820081024175a0d9505ca833b4155e0b010640822d417160f8b06c98314c1fa609cb0468833441b5a09c918c8c312434012191820482b2c13960dcb06c98314c1ca609330459820cc19a20b890bdb4924608120ea306d6828b431c61ee306c98374c11a209c9054483acc349e0f93048982c4c13a60af3059c8214262230c2b1b908314c13660b6b020483a8c54230a2d09264c846782209dd020b4f046682209dd055b4d0463582281104ee82eba502309dd04f78353453c20ea308e08337416ba0fcb0c148dc8437f616bf06c98244c125a1fc694f0c102423820fcb1b908364c590136e186788426c15920a889570c280415ca0fad1fb0889843fc20e9304c385d1c15d60adb1f904fd8614020fad06438e284150d3b61857283eb4152a08950b6b8316c1cb60aeb05f582b6c190e0ffb042c83e6419463a0105514e9861bd61e3117504c9863fc225a09130c2a8c7a0235a09630c28041412093505da83ed419aa088d072087dd414e20d190e5883f241aa133a185f883fc410e20a710ce74d68659420fac92d0c268c19460aa307618310c16c5) (ReplayFast.packedGroup 6 0xad9045283d441b220a889276c3294177a041507fe83994127234d10d004ddb61b5a0fcd151683d14185a3c6d08f1810241d460dd30685810541b920b1305448258c18920d6b07a883e4c1f220ccb0faf4f1b608120ea3077283494114a0acf0544859b41e920d910564832b4155a3bb106c98207c12c608a106e982ccc11560fab051a835ac1ea208f107c98278415b20b59070883f4415e60ffd05f7836341a720a7d044682c8c15d20d43119683da411aa0b99088b836d2465b0a0907d685f9c15d60b5b0bd88262414b60e5b04f582fac120e0ffb04ae837b2545b0a0107518268c15660eb304d9836cc1b260f9306298354c1a1608ab07d5829cc15e60a0b05d5827cc1ed60f451bc68258c08260f7d04b28384c115a3bb507fe810541646081f0450832f41f7a0f5906928320c146a0bef133a873ec16f2088d0574837a41922088506588f1341b6a0cd5152682bac108e0fe305b18361c170e09eb05f58346c1bd614769526c280419d6091b0a3b4f136134609bb06dd82bac13d609871826c311c1fc60b629fc6c3ed4314e09ba9bc6c3a8c1b460ca50671810541646086506614b636551a0ab304d9836cc1b260c5306a982b2c10a60f6b0a668a80477692a8d8616810241d46308d06d68f43412c6155b04e486062611b0acb04e58372c1b260c5307298264c116608330a668f6d27a1b210d02044b436081211c105ae833746b2a2e451b9048436155a18189f06c10241d460d2d0cdf49836303204089d06c2b941d46096307a28dad414f208a11e7a899d41ffa0fd71d7a83c4c082a0f43051b828b41eca0fe908f38cc5415b60cf9057582a941fb60d3b06ac82b641cb20f510648832e275eb04090772835945ba20a889e7ac282415ca0ea3053e8284c1a260b7d07be83c14082a0db707eb828dc1eca0fe91f6c8479c662a0adb067c82bac1a76282106dc835641ca216490552499d612ca0b389d3ac3ee41efa0402993ac3a8c1b460a130201837f410f2087c9c3ac3c8c11460a1307418258a7f6b040105d683654172a0f349ddac3d1443692bb58c8b83ed2676b0d930516859b27b6b040102048f94462a20cd11b2882a22636b0cad0c0c486d661aa20b510ea8dad60802040905d682aa41d520881053c8e1c4145a0a8905598364c15962490905ac1004175a0ced05808320414f2387107fe81024446a0dad13a88680415120d930759883141ba60f930f718334419960ead056c8ae52446b0acb10c887cda586b0eb316ca83a8c1d661a4f07c98384c16260a0b07824df5615da0b4304b14ef561f561877176a4cf561d460acb04e58364c18a6096b06358258c1c260f2290eac29e456893ed588e083c8a5dab0c6b07358314c1aa609cb065988d5245ab0c3104784f356131a0f34966ac1024252e132d04e48636419a130d5845582aac1d560d9306298394c156608b306e588d565ed20dac9eaaced8465112d55850086f5c794a10d09caac100408120d4d059183eac10d60c6b06c983e4c18a60ab3056983f4c1e1609cb0aa0836b41b9209c904168105462a20f5106928ee561a82091095cac3a8c1b460b1311d8859b25b2b0f9318d84d656175a0ea30576830ac18a60b6b0696886c412c5369582008dc841b5a11c104e582c0419020c53046982182492b372105764e25608020ab304d98364c18a60f5306158470416020c8104304cc560802040905d683a8c19520aa90754826a41e8e0ba707db835dc1a02088105b68275c186e09dd04a2835345e4a0a2d1b52883941b5a0acb076582f2c1b260f9306a982acc19e6096b07f98322c151224e5077283c9412c62ee507c184dda5dcb0ae507518350c14260b3907eb83d941fd211e70cd0870da49cb0ea3020a827e41aca26649072c10241d463465054482acc1d660db306c983e4c1aa60b3305f98342c1f560d3307b58e994082a09f9058989996130609629d32c3a8c1e4a096306d88384c734a08f09a32c10241d460dc9056482ab4534a09630b36835ac1b260f9305998342c1f560bab047881054198639a5857c82c8a534b0f2504c18105413f21da105854da9610c20f5304698364c18a609cb09314f2961ce20f9b07f58376c1f320859070c82464430a0e409792cf494164a040907c4831241df2318906684f49608120ea31a1283494584a0f9305e98242c16160ccb07658c544082a0dad076482c4c7ba20b649612c3fcc33613425820482b94418a0a8918628364c1656096b04758498c1d960dcb07c98394c15a608f304198334462a219e706488364413920ec907eb8a9441eca0fe908f382b6c15d60d3b0e1b836e41a860a7d07894c3162f1e04089062c2acc1b260cd306e983344105a091095a2c9d447ce133458200810241ec20ea70668876fc2381394584ee827ba528b04090716824b47c8b1f6f1722c2ab41511364587868f1124c8b1c2106fd8775c1ff53245863486d82448b09291b9c4f1161a5214171bb4857bc1a1538458e1087d84206d30459f6c8a2e4175e0b0d128282ba41c320fe905c783ee44b0a095704948e2e24b0b16d706948fc14550a0cce90c2c28041f5a08e904e0837b4214209f09542c3d3413ba09450a0b8342c1e160d9306298a56418d60b8304514fc16140220211acc82b6c15d60ceb072083d344e72095705988c1e24a0b0f99056d83b6c13b60ddb0575827ac17d60feb067583d6c1fb60cbb043d837ec130e0f1b074d838ec1d760a7b04fd8281c15760f7b07cd8f2e41a520a79103c8282415ca0f4d139c8255c66e22c79197c8269413120fb1054283fe413e132f985008282415ca0fad04d183bf4135a0e95073882614150a09f1044982814080a0b31069882d8c1c821bd104c48378c1f1a08230de7820a41bda0a75064683144193a095904ea83f6411220f74963cc282415ca08e504c4834c460f30e7104f8481e6199e25b904ab8cdc41c9a094504ee8505c1e160c53063583e0c114525b9846683e841c8a1417068583c2c11160d9306298394c132608b304198d1c279730c290b6b8255c14f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37689145cb64c12520a791e05836146a160ae506ee837dc158a08c50567830bc18620f83055882e3411e21c7707a54d42e08120ae513d9828b425460dad05448bfcc349e2b9506ee834941bee0ac505674f02e1bba0f45110085b8c1bee33b313d9836b44be62ff3820483a8c254618e30416828b41b260a890fe38244c349d25f3820482b941d460d591ee18207c146a27b30c71836b4105a0a2d06c983f341e5a0bef054482ccc1f560eb30d2783e4c16262b9504898384c13a60af30492834941ffa271d056782b641eb20d8d07a88c7f411e20c91071c82ce4545a0cb1141182ba41a2a0a9507cc82b6c1db60aeb04f589f44549a0e1b194c49ece15960d9305168680267670409070482b941d460fcd0416830b417de387110e982b2c1d9609cb05e58364c1f260c5306a9824cc17660c7307798102c12d6166d05698382c11660c8b04b183594082a353312e98c4cc12f2084e9a99c10246dfa0aa5046488b5262670ae506ac8bf0c16f225d30427827a458660f65061783d0c246d2c3382048df4c1ea20c91046482c14185e11e707f48fc626fa70b51056c82f241ffa0ab1053e830bc23ce0fe916f44974e1b220f7d07a882b641ff921d3820482b941d4612a30c71836b41b260f2d0556827241b920ac9066982ccc1a160fab04b183d446dfa04150478835ac1ed60d59069282b6416b20d8d07c98354c159e0ffd059182bcc1e560db3053e8350c19fa0e39069c8f1b450460ae9054a824541f320adb076d82bac13d61b3f0bf38281c11aa0f69063e8390c19392d9385ab8978c73c60bb9069483b3415ca0ddd06fb825e41af2084f064788804105a0c2d051682fbc4e260d930d00859b41b220dad1b4a8dec41b952713820483a8c1ea60dd3068582b2c10c20dad18a883344618a0f2d07c882a24103e1a4f0446828d412260b131fc683ff41ce20ad906178e04e188a04149409c3eb41346205d13348366c10b61597049a82bac14360ded04c383a1c1086164692f1c4e5c15c939e38694837741bee34a316aa830bc188a0a79193182b2c1d9609cb06e582f2c1b260f9306298394c1aa60ef30205825ac15a608d304198322c10c235630416828b420dd3563820483a8c145a0c2d0d008258c1aca0f430bab8c54416f208c904424c98e08120ea306d6820b4145a0c2d0b368364c1ea60cd306e9828cc1696086106688c31412223909054483acc13660db3136183e4c18a60d530718834cc13e60f6b05c683ac416f20963051182c4c110934a3820485b5c18b60e5b09238fb6414f20aeb05f58323c185e0adb06f583fec10b20f99099b8d424109e0acf043285d5c1a160f0b04458364c18a60e530469820cc10c2315106688364463213823859a8e51250470ae5044a83254162a3a1c97e1c34941c8a0c31020a823c414ca0d6506d84f70e25460acb06c98292c12d60c2d075187d5c12c609fd0456827d24d870ea30559836cc1b260d53068583dac2eae0a6504b14e30e5a8604089461c10241d46220105018100c72860bbd05be8258c12d60d9305658b50e636a0dac9aa1c36b4185a12d69ca1c280c177a16e698a1c28041bf6040705758286c1376041b0f24826d264870d4d1c6e4890e140609bd05018100c177a0b7d04be87dba60870d9b0d13831327f070c7107d88cea26f073f9d0e8f49e0e5b060ae49dc1c2eb41d460aed0fb7881241f952d8384e289a226b070bc104204960e169a22829cc1c264c10a6095306c98314c1aa608ab05b5838ac55070a0317ae8100a4507082d146e4f20e139236fc9641c2eb466060e6d1c41c8804140604031d818fc0e1d460da3048984f7c1b593b03875182b8c297d3303910089bf408053d0387518e674310e0a0305718799a520709451af44c40e1f5a09a3059e83cf4117a0d6315fe4e80e1b0a35e89501c374c10660c3306c98394c1aa6096b06e5826ac4c913003856d8376c15d60feb06758316c1f36312895fec367c23de085e91fec3b4c13a60d9307c982b2c11560d6b13244c7f608020f51066883f0410a136fd98de810024dfb04090751830b4145a337d15008258c15960dcb04898344c1b260e5312d88264c15660bb304198baf45979337d82008102412d60f6b06c98354c19a60dd30565836cc1b5a248115de82a24597a09c905a084dc244fb0ea31c6e830b463d234c106d68a8041b26091306b583eac297e0f9305d58faf2577b0dad0516859b4151a0d9304a5822ac18a629c102014c6f61ea23b9504684faf6188a32c0975ec2a2467820bc905488100410820b41046083342597b2d3d06c9825ac185a3f3d07558394c70013f3d85d68280c08062a01076584f7c1f260e1d050e8c0a25a7b0c2d05d682d2c125608ab05018c77410f93e3d85d683a8c1da60b7307e5825ac18b212d715008258c08060e130589832ac155609ab07c98314c1aa60ad30635830cc1222092307a88360c131a085108b082bb253bb0c2d18f44c776143a0e1d05c64fb761e8a08f10599822cc19660d9306298354c1f96096b0555839ac3ce938dd84168d7a251bb1f4d0516853344c813f5d84a68ad725ebb0bad093f83a8a4ebb0d4d041688e7256bb355d0565894041b26099311b84d576175a0dad0616828b479d2166d06c982e2c125608ab05018100c10fa2a010436838741ad60f3507c982bd41b163770902ec61ec7d413f9d85658372c1b260e5307e5825ac1d56169a91cec2d146bd13d9d87518f8345a1a096292cec100c733b0eab0f5884a1a633b040908e082d7419ba37210656822b447a20a88994ec2acc13660db306c98314c1aa608ab061583dac2382169a9f8ec33341e8a39809b8ec2da44ed1271d87a282c8a763b0f4510ea4ac761d460ab306d98364c1aa608ab07b589872723b0ea305658372c1b260e5304b583aac4c3b3a7504b14e87608020bad16c682c0419020d6d04278323c603a0fa11a284c07608120ea304f78ddb415960ecb06e582f2c1b260f9307298354c1566096b0479820cc1d560c8b07a2893b412c60f7d04b283ff4082a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb07658272c63d20d9307c98314c17ca0fcb1e134d75e08120dad07e6828b41e5a3e470b36835ac16d60f6b06c983e4c18a60d5306e9824ac1f560bab0429830ac1b66234705448100c14062903144d8c90c7e3a09c90556829f4197a227d06c28311465820d590c24855fc153a29a71fcb8a15c142e0eb7054f8327c1f5e242704508aba250af0d61160b8ee5c592d3f9785008282419c20ae110b44ee5e14120ae504d1828941c4a0daf07b783bbc18de0e6f041783e3c1d9a088d051a825e41fd22bb5055c870843bde0b3a964bc28041f5a2f17062a829541caa0fe7048f8c4ea5e2f0ae507668945c67ce0a9705cb8245c162e0d671b0b8239a4a2f0ae504af82d7c133e0f9f04a782cbc6c2f088d051a825e41eca0fe915da855dc38412c17850082b941f5a0da905d483ea41c6e08370738825e41eca0a850fa38366267cf0ae507668db9c75ce089504bc83d3c149e0e4f06c7822344f06218a9b73c3eb41dda31029d73c100476ce0f4f05278393c1b1e098f0446828d460063599186283d4438420d411ac18c50a76cf0ae507d68268c5cce0f0304418297c179e0caf15b483d941fd222210b6b4b99e08020fad11d3824bc1a5e08cf0446828d4618a0f5104f08350410820bc118a18ea2c1bda1c21046a8216411ea1cc7076d48e9e15ca0f6507f48c00c2aee1c2108f34a69e15ca0ed7066b82d1c1aae085707ab8395c14ae39e9046b83d941fd209790450855dc50421c210ce34829e175a082d109382f9408060a0318f48d3046aba0d9304de82e2c1f56157f05ce83e7478f521279a3d836b46e420acb07658272c1b260f9306298f09e12d60d2b06358aaea484f0409050482b94788e0c2d1f23825ac16d60f6b06c98314c1aa6092b07d5830ac1b660a2d054483d24468e040319818a40c513632431d01829f41ab21849076783114189e0e2f04bc839c41eca0fe914108888415d616d704c48366c1a6209f091a3c2eb410f20be504518fb541b060aed043e82e741bf93e4787518258c1c260913020182f941e4633b507d54f11e1b5a3721056583b2c13960d9307c98314c12d60d2b06358daea4f0f0bad07518f4ec750e3d0305f283c8c11460e8306c18258c115a0b43124a4fa1e690e09dd053c8a30c59053a8784b583dac1b260d530565836cc71853487820082eb462f60ca9055483aa411020e6d05b682774440239fb06d682b2c1d9609cb06c983e4c18a60933055982ecc13160dab04b5823cc1a560f8b0635830d4196a0a7907518100c140638750204827941bca0c4504d88b7ec10fa2521076c82a2416a20bc896fdc3a8c1b460e8316604e7ee1d4628fb05f28279408060a0304898f3ec1f260d6b04b182ef471053cfb85798332c1e562341069c833f251f70a79084f8280c6ef60bbd16414ddee1d4633d504b18417c1ad60d9307c982e2c1f560d8b0451830d479a9317b820483a8c4776227b083b830ac74f70c5304d982dac5421227b853c8f96a78f70f3504c68248a68f70bad0751830b4145a166d06c982e2c1f5608a307918360c131a0e13199d48eee1b5a372105658372c20ee0d930729825ac1d560a790df88cc0a6d772abb05f28768c66052abb87518fb5411460e8306c18c9d412c524bb850083eb4132a0c55052a83954144e0de7045b83c3414f2313a999dc7dbc18ba0f349e9dc3eac18d60d93062982acc139638c2989dce8ec1d9a0def04ee8a8ec105a3e5a9d1dcf0ec54770a29071483f9441953c3b85728ab6c1aba0ddd08e08277417ee0fcb0615837bc138a0d93062982ed41a1609b305b5826ec17760aeb07f58316c1f3616d70868828bc1a9a0c451ece8dc8255b7315b073a89d6c76b616d7062d82bac1376375b0a9f837bc1e9a2e5b19814dd6e6f060c1e93adc361464853b5b86a68fe6c66060c450c9a828bc1b5a0e7107968c10c17e1315b841683fba42b70a3d05da4f96e7eba2e5b9800875cc46e1265b820482c2444560dd306198364c1aa608cb07e5826ac27363db0982dc102479060a889fcdc2eb41d462a9b06d68427c7d360d93045583eac1406040307918228c11c60b9d050e8e9227d370ea304b58258c19c618f117604aa6e1d460acb06e58f2c41b260e5304b583aac5661289b91d586b0408120ea3041688c6c1a120a6714ee82d146235231b820483a8c7fd60b4513ae82c244836311b86d6830b4213e096304b5835ac1b260f9304558667c1996040311218bd42483709cb18f48314c1d060c6b04514ffae08020a01020482eb41f5a090f06878399c1e1e09f705fb8375c138e0ec702078c90c520622011e818960c145a0c2d06c28311419ee0a0302018283c18ae33031a608c7a415ee09bd0eb9858241b260dad07388ee0c15120dd305c583eac1e5a0a9d05ce83e741e9209c90491826341e6a0ff70446828d41d9a300107a88228413c20d411fc686f5c10821751058e82f041c8219cf0820837c24757040906ee8470419ba0b5d07638383c14ce0c2b1b908314c13660a2d06168f91255570acb06e58364c1ca60fcb07558a8aa49570401066e82d74238211110415838ac1b260f9306a98374c1f660f73053982bcc12a62b191715827f41bb209d906a0829a25c570401059c83ce412420de89515c280c703204029115c100408120f61047083d4248570cdd08e083f2c18560a2b1b9088f0430520d9306298394c712a0dd305198342c15160b4b05b58352c7b3a0a8d05168388c749536cb820483a8c104a0c2506738c62a459704090544868041b660d9306a982b2c1ed62a009065c10243c3e0a8897a5c2eb41d46090306818298c1cc60ea7074b82e7c1a9a0a7917258a52e1fca190905918f92e29420ab29725cbe241bba284b05874e92e08022c4b05c683d5417c21a3a9625c10041c620be105a08334250970ae507d68b55412f210d1076686f5c365e0d9b07cd8784c15d60feb046a8226c17762c6106f64c62e608a0ef690c5c39c4146a3f8c9745c2d145b61368b88e08aa0a4d17294506d64ea2e140211e107d64ca2e265a) (ReplayFast.packedGroup 6 0x7b4187a2820b47d0d6b418751825ac1ad60d9307c982b2c1b5a09131e7d5b5061d4665811fda834a417160f8b06c98314c12d609cb0555836b414060ae31f235f906175a0ea307b6823b412060d0305318398c1d4e0e970636825b417460863074f82c3413ba0f4d1b448f9fc12457441855b827bcb30164419b608b20c177a11a0ac20c3edc143e6581044f5c1061d5e2e7ea820c10041b026380a020c10041d027380afc0d76041d456f818208810241c122a0311fe8948463fa0f731c8e8364c20bd738184c099604124d6381820082e04cb020416aec0d560412260a1309d8836b2ab031e7b075159606161a36bea2c0c2cd41e1a4f00acc0c2eb41d463ed508e08228ced02096305a18284c15da0a1d05fe5da06175a0ea305418238c15da0b9d05fe5aa0616660cb306c98354c1f96096b07358470453d23a5f07915d20615b60edb06ed8c00c15d609eb07f5833ac12360c5b070d83e6c2dae22991f4c827c29e03317f0694820b48e016701986282a228e03040102048b7fc1da209d105e8824041e0209091bff98004f2020d4d328083d147f35650186d39600450bd790186a6920041ae211c1066e82d741f960c2b06c98314c1ea60cd306e98342c15160b4b0565822ac16d6086107aa836b419a209110751830b454020b8d0fb783ff41c460b13056c81052b0033b611cff82b9290030da707a2833748001600187268fffa80030b5d14904fffe7dba0ecd06d34dffe11421d171dffc3d14199a0af11fcd8685c16652dff997f887fa6bff33031cce8890a73ff3d550d9783254502521ff86118fbfe1a9a2a36977fce3fc75fe0d4d06d64ebfe185a2aff851689dfa65ff04090751847041a9a34ff86158e9ec6e4138ff85168adfa51ff0b4d16c64c3fe1a160c8b06c98354c179618e293bfc10243e460ea295bfc102415960dcb06c98394c15660833054482e44384d317f86ae828f453bd3e7f9f25864225cff0409075183714178a0fc5061283f1c19ce0937059b82abc16de08ef067783c3443be35bf06ae8f6fc708a224504ab83b346a6d3dbf85d78253442bd35bf935f82ebc129a215f083b838ac1aa6095311af4dafe1e9a31de935fc2b94547e0895064a8385412f20d7905c78223c1a5238df020a831141f9e273f06a68db7a4e7f0a010566861ec1f861ecf081b8649c19463a31102e8321c12ae0aeb0722832ec199e32391b8e82e62547f37df0566861ec206e3d711b658333c1f9e0c451eaa8255c12523b39020a4df7e448a095706b08db2c1f9e0c450a788342c1b260fcb08e08a77e1a9a285e98efc277442bd21df857282714448a09569b6fc2b9412f20d7905c78223c71be04150622825144956285e9c6fc342c1616088b06c983e4c1ca60fcb047983aac54563d21088848d7e1a52237119084b57e7f3a16e70c848e30a72bf08ab1100861dc3211215f86118a17a7cbf0ea306d68338c1c2609629d2fc2eb41d46098305c18df5278bf0401020483b4413a208f106d34a17e3582379e982fc3b341ac2353718018479a6f3f0d29020483a8c759e0dc505e283f14104a0c2506e383f1c19ce0ee7059b83abc12de0b6f067783c2418c62c9f04ab829e44e712c9f9d0f8efbc11420a791bb483bdc1ac20baf1280836b45c3e04151a8f8364c171608ab1c148100a6a3f08cb07e5836ac1d5a23af05558862434ad2e1f868583c2c6202088a9d0fc2b941b0a09c50762833141dee0ccf07e7831e46ed232450fd08505c1e320d0b06c985b8277df30ef05658272c1b960bcb06c98314c1ca60d5304c983f2c1f160eab0645829e4282e0403062282d141f9e0ef715558db2c4c8a0baf11b885f0261df0dad041683cb410de0a7919b783bdc168a3c4499b7c2eb416322fcf0537890bc695e0baf1f578105448de0d9305c5822ac08061c8f04be82bd446e20f3504a9835543911246f82008264c1f960dab11b888ebc15560c5307c5832d4156a0fd50d1048ebe175a040305018723c12fa084b05768394c14d63ebc9f57c342c1e16088b06c98314c1ca6099307c583aac46e21c8e9a57c2eb41d9a312f06c983f2c6a6e36cb07e783114282e0f0b04458314c1ca60c6b075583c8c1146040305ce880da625f0d0b04558105408060c4504a2829f411fa0fcf066782e3c600614f7108c490be15ca097905c7823f41f2215b702014bf3e19ea35cf07568232c566e0d9307388342c70260fce9ae7c2ebc301e0d9305c5822ac08062f511c148332c281e23709d67c100408120ae505d683eb41d460efd151b82b441da209d106e882f441112094707d382b9c1bce0f17064b8265c12020f0104848342414f2082d144d8fe6c53ba3edd070b82c641b0a09e506f283114128a0dad06d383d9c16ce0fcd061683cb4526e0d93076982dcc19e6096b1aa18a80412c60d1702018104c1c260e71065582aac19be0f930629821cc11e60f8b06358248c19060d8304c68e92414d20a9d159b8105c1e6a0ab505ea8297411423e3d1907822e412ce0a5904bc83fa423420cbd1adb827ac1db60b0708f383664163a0e3c9907c2b941922085105a8838e417b20cbd1b7b82254192a0e15058a8d7dc13d60b9b046d8e7dc13e20829070c8673a6bef09a306c38c13273ef0d1b05cd8236c1e4209f104148673a6def0fad077e8d6dc13d60edb05bd82c1c1e0e37371acc838f415fa0d1d07b48377c121a09df056f836641bfe0d75077f8237c19fe0fdf07bf820fc1afe0c3f073f828fc18fe0e3f07df824fc1b7e0d3f075f82cfc197e08bf079f82afc1dbe09bf064282efc17be087f07ff829fc17fe097f04ff82dfc15fe08fe9adbc280415ca0fad04d183bac14b608bb05fd8361c188e16d706f682d8c1ed20da507f1838141a2a0d310598864fc1c820aeb070c858826e6f0efd05bd83c1c5fa12b3786b0822341d9a0a351fc68d4de4f061c210ef085b5a526f08ab169e8100c44862a0106b583e4c19962f50951bcd0dc105a0a7914ee8996c1b593437861689e1c440220a704168ff5a406f0d8305764ff5e6bae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a13c04c37746ed15809bcf88b6a41ac20f4d055b54026b3e209d73cf882284145a57f106b091fc4156d57f187cb83d146d6947f184ee8102449020acb04e58372c1b260c53072982acc13160f8b041982a24196a08d105c8830d2f3e30c2320f8567c618f20f0d05a2837746d520c98b0f8c29e451fd41f1a37883734114e0f17043b825bc1c3e0d5f2a5851bc608120ea3395882f34e5e14af186a68a26ae5e36f7106e38339c126e0aaf047783bdc18f20ddd05a28d912c9e35f7108e083f2c18560e2b06c98314c1aa60dd304d98254c28fd5f719cc18ca2adee30bad0751935c412060d03075383a5c161e0c7906ee82d141a460fab06c982acc32120f0d17c4535c6175a47b106768309c13ce797186b6837dc18f20ddd05a2835341a520c2d075197ec412c6096b06b582dac1ed60d9307c98314c1aa60acb045583eac14160ccb05d5827cc1b660f23045183e0c16f20f0d02048e30c1b5a0403066183ab43ebe0ac90b2b97e02bf6357b107868427ca6220dacabd8c343416fa259ca3d8c1004175a6eb1065482aa41e8e0ba704eb831e41bba0b451745839cc12e60d7306c98314c1ca60ab304b58272c14d6190906a683c8c11460f0d1f2f5bac6cd620ec706ee83c3453bd66b1aa588299c18f20d4d069483c34513572b1858c912c415a20e47043383b9c17ce089706cb952c61a9a0f0d3c58512c614f268b0bc58ca17c622211c0b458c2b94175a0ea327e082cd4b1a20f6d04768380c12060d0305818298c1cc60ea7074b83c7c1ebe0c6d04b683c34d9a20d7104e28353452962f8906ae82b94eba209e5062282514115e0dcf3ee88225412f20d7905a783a3cb0620c5f3e1883b2c1b960f930729838cc1d160f4b0419820b4145a3a4abe18c36b4105a0f2d05cf822345e960b3106988fe0c566d5831847e83e44a062082d3de8540c615960dcb06c98394c18e60cf3041983aac5c560f51046c83ff2f7a338c3051682acc1b260dd3051982a2c16963a4abee8d1b447db20c5f0b6b98b42eba30b2307d5821ac18d60d9307c98314c15660ad3071983a2c1e960fd304e5836b4105a0a2d182d8e554749546d1862282514115e0dcf1acc9d204105a0b9eb168cf4ec16460c4516aa822bad9a30ad70494833341e8a0b2307d58e34477a958d1820086b04eca26b513da897d4413020f0d39a857d4608020ae53820999441702099738a891602f6a30f4705d399942d6a30a2706f399942e6a3040102049154415020c890694888ac1ba60d9307e5847047dfd455185729c104cca2099727809c5461b0a09c505628369c16ce092906669aa0478bd765185538325ccca37041069481004175a0f0d2cc89e1441f020e6d05b6820b4136e088d06db83534750e3543061695242f0a36051242883534c8414851840f82234105a0beeb028c1004175a49913cc882e541f2a0d1f058f835b4d7220ccd1cce93a42d7230ae505ab8271487220d4d378850e46ab22084f182f830bc3ece0d4d33485564611fa0f91090b8100af3230d4d3d4856646da224a9130c852646132a7a91066697c42c3230bad06a68e674f5220d6d2748dbc4408060b7d3348c3a8c750e1288bd48cca74105a319d1aff52a4608020bad07c0839b416da0d4d0616820b4a9222aff06d6552461d460acb076587d5c1b260f9304b5834ac12c6087d05be822b466615f11925d83d5ade23040105d6826541b2a0b9507ca821541a3e0b1f058083204cfc1531186e58e4741ca65f8107558100ada230d4d1100820b408020ae505d691f84132a0d9505ca83e5410aa0ced068f82c7c16020c810536835b4185a67e105018100c14fa4411203082d5c74ea3f0304e297e04109e0d590622825e4185e0ecd11d35104608120f450b718c3fcbf02391d158e836b4145a165f05448372413920415056c83d42cfc30d5d114551f8608020ae505d683a8cc8420ca9055483aa4135208b7073b82ddc1a020881073682db4136e0db73bb0825e41af20fd705eb993841e8a16e3187f98b842512096b06b58364c1f260acb05798332c1b5a1f5f1e7d82ce2c5c30f7d133a8259415e6041507c98974c1d66260cb270c1024185a406107be899d419e60af306c983e4c1ea60f730759821844a426700bbb0c2b949b420f9704e2830b480c27561062282514146e0c373a408d6641aba3a75182f83f5aeac30ea325d0835749cc20dad07968384c155a0b13051a83b347f1a39090782839c4146d4e61856583b2c13960dcb05e58364c1f260c5307298354c1da60cf302058382c1a5608d304198322c10c23cf506688c5441ffa2675043e82b6410a20d65020a501861d46096304b5835ac1b260f9307a982b2c1996086106d68c3141d594ba1820483a8c14060403164182ef4bf026f813b505368608120ae5075183d142dc630ff051697084a5420c37056292a8414060403164182ef4bf0276a19d3a8e474563a096306d682a241b926b40a550c3574ce4242a0a950c3e0c18620df8a150c30b408120ea304b1984841ad60f6b06c983e4c1aa60b33056583eac14160bab06d9836b43b6e0a89066182b244e3a0d8d047859c8615ca0ea306d1994841f060c370562984841b260b330565836b41b1a3d0d05568b0d411e1652187519e884c2420d93056583eac1b5a0e13138e5848615660cf30205825ac11d618e30b3683b2c1f260e0b1d065e88615ca0ac50462830dc146e0c31341083d0c14ca3d08ae10c2fcc1fe60d9307c983b2c31c56421820483a8c686e34ff08e05a08608120b3305f982b2c11e20bf906d682b241a4a2ff2a7e0df904808250412c209c104175a0d4d3f608e51413ba0b5d066e82adced820aed07e5830ac1b260c53068582b2c13660b6b078689a2c6e423d9d07a28251448557ec1be6082adc13de0f0d142f5db061fca19090559826cc1b660d9306298354c11560fab061583dace8817cc1820082eb4161a6d4107c0832a41d52088105b68e57c14060403069483a8cf6825f41077199102be83082d16418a30cbf023a751c8e8ddec1b59) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc89046382f1c1d4e222b06e982f4c1fa60c3306c983e4c18a60d5307e5825ac1a560f8b0635826acfe9209270611907c4668a368b050186fc428c61b1705a286fbafe9310770e6057d26175a0ea33aa483db411da0e6304d383a5c1eee0aef17c483774161e0c2320f89f9041ac20ad706668ec72ea93040105d6905241f0208a9065482aa4198e0ba7049b834dcaf114149b3248339c1dce0aaf04b79e024e0820ef6b324c10040812704905c082b441da2094707d382b9c1bce0f17064b8265c77fe0da73c2482c6418464af0bc24c2b9414ce09c522c094102e0936f890713832dc135e0e1f06a694c22df130c2306a69e2c2ef130d4d23c455e2611020b6d260451e2614020ae507d6829041b520ba905638319c1e6e0a7704bb823dc188209ed338495c24cb020eb730f88215c138a6421051e8273417321927056d83b6c1bb60bdb0575827ac1fd60a1b062d8261c1d76088707cd82a1c1f7616d70ff082fc41546608919308213412860fb510ad83d8c5abe0dd5044682edac113084d07da8856c105a0dd504468bbfc176d5709b6848375ace1308a12d84994241bad5b09b2c083adc1ac261f1042b54c26175a6e093cb8829e41846289ab684d14246b5264f109b98cc0aca1337692284c75c41f960c2b07158dc841b260c5306a98374c13660953166a5b82614f20c23237882284c8420401058083204e412382336a05c82613de0d6105ab8eed41e8a387113a888b2a981350092c048275cf3e2) (ReplayFast.packedGroup 2 0x29e41a520f0d24e482284d0520827079b82bbc9b916829a014831dc1eee0a79069494f22805347c905b08251c198e0fc707138329c134e69c8a3e4c308c83e208a1053c83c341a5249c8a9e4c22a4118e0fa7059b832dc1e1a7788a6e4de7c41b8a0bc70573834dc135e0d6f34e4c308ca96149c98d608100408125f4907408260416c2)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 93, 97, 106, 113, 121, 128, 144, 212, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h93, h97, h106, h113, h121, h128, h144, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2b507ff41ffa07fc18d5046ac01a83eaa0f5503aa0daae0b5403550dfe82ff00ff43bfb06fe02fe8055433f813fbc03f83dfa0efd037e0d7e82bf602fc1cfd067e813f063f7047e007e87df41ef810aa077d81e506df416fa037c1d7df06be02be82e54072832fa0d95825f005f43cfa0e7c1995c0cf834fa099500ca053e87a560e94027d034a86a502a5780a5071f418fa1c940c95024ac08f810fa007d044a004ae1f140f150fde83ef01ef4377b05de038a86c540778162bf018a0ede874541a280a2a19158245004543c2a0e140dbdc0b780c2a1a15050a010a870560c140415040a800503f9781f906f9417ca03e41de506f2c0bc8337a19e504f200f2e1ee40ee5037286b902b9405cb0e720672826f409c831cbe08e401bd0f5e83af003940d7b0fb20d5e83d940ec8157b86d902d9406ca1d640d650cb2c12c802ca1e6507320332f015e0e5e8699414c8197a04bd862f022f404ca00bc1c65c3e781e7a0c6502320432c00c83f4a0fa503d20dd2fe0ba403a50ed28369066940e7b0d9e04d2806943d481d4b81a906a94154a02a41ca50652c0948114a0b3d00520f92f0792039286c941648064a1d25834901494324a033c0925c02483c4a1d3d07120312868960d3c0a2501128709014f7c3278127a013d061202128209600241fc507e2878f01f17071e0de282f1407880c7a1a3d8771037140b8a19c409c5e01c40a3d0f6283b101b14358b05620162873141988098b863102314018a023c1f4583d101d14368a0b441c3df80d1075141a8a0c3c043d02a2c3288128a01450f220722e083c0645001e87f703f74348b03ee052286f74048817bbc3888188a044501ee04228777600441f8506ee83e101e170dc205c280e143b081b0a05dd86770277403ba1edc0eddf036e0d6e816143308130a018587a103a140d0a1a840a85c050815ba1c85064202428221600841f05078281c106c1780b702c1439ba03040cdd026ec31b80a0a190504820082e08dc1e05006e8381018161a041f5d07ae828100817f81d707014180a1b5c0b5d01aec0808100a1d5d00020ffce0ff807f90dfc82fe0357407f30efc06fc817e433f013f3c0ab803f2195d04ae00ae879761ef80e5d077c819706977052e037c8097435f015f202f98717073e419f204f818f9f047c007c87de41ef00ef21b7983170117416f2085c005dc3f3806f20f9d06bc02bc865e6097801790f3c839e019e781e7069e414f21b9c02790e3cc18f008f20879003c0fdce0b9c039d0ece836703ee40f7302ce0ddc82ee407703b73f0cce06dc816e43370137201b987ae02674033a0eb806b9c3d3835720ab9015c005c87ce60e9c0f39039c86ce02ce780ce074e41a72069c05390c9cc3538153a029d049c009ce1e380e39031c868e028e404730e1c061c810e410700073e1fd80fd903ec86f607274193b05ec024e8227401383e3b80f6077641bb20f1c05d90cecc13b03db20ed9036c0d6cf056c016c873640e3819b21b1d82c70136431b2031c08d9c01b03eb20f590e8e03acc36b016b20d1d01ac0eacfe051c191d048e8047035640ab30cac0f0e8256402b03cb38396019641c3a1a580a59030ec04b038b20c590d0e042cf002c0fcc83e640f3037320b9980e6076641b3205981999c133003320a1d0f4c074c81a661a980a99014c872603267c0930113200990f8c078c81c661b180b19018c874600877028c0c8c8246402303c320e19818606864383a0c1c041de1c180c19020c87fa03fa4103b000e0ff683fb40fd837db82fb01fa437d20be803e9877a037a40bd219e809e9f807a07ba41dd206e803ed0ef6c1bd80bda19ed04f600f6e1f680f6903b486da02da406d30f76077681bb412d002d3c35d83cd20e6903340d3482bb602ec00690e7687ea03ea70676027681ea43750175203a9876a036a40b5209a801a9f0f540c7683aa411d801da1f6d81aa06aa4155202a81ca9c1950095208a907b603b686db60b6c00a90f9483ca01ca786ca02ca406521d280d290294c32501252012901b60f14e06281a290eb6828a008a60d6c1c2902b6865b020a7fc00501f9207c905e401e4825b61dc8016d0f36839b03727033602e486724139003921ec983b2069b40d921ac80ac9e0a6c02c90e64809b0332409930e360636863241190019387d2011b41e9207481b490436c00d83f5a0fad03d60dd6f82eb00eb416921dac0dad01a4c0b583a920d4902a40ca4e094801490f24839201924349305240124871241890335bc1358089201ad0f56075681ab6084800490fc483e201e270dc40d5682e2407103b120d8981620662413120aac02adf872b032b403121e880e890256c0d103512028906440444e008818ad045687c2002b41e130f96038483cb40e581613c3658165a032d0e9606848142619080d2d048480420782702960704864b40c1034120209824b004b43c5a0e2c062df0e04060481024101000121a2d828b07fc41fe207f0022dc37e017e21c2d06160216820b6002c1fcd07e681f306f3782f3077c4079a1dcc0dcd06f8c0be033e209f100f80f78e06f005cd0ce68273007361ecc0ecd0d7882bc00bc7f03660e78833c43598159a04f180b307334199a18f008f1c01e0099a1f7107b803b88633608cc1b71006682dc00dc787d303d341ae20570197104b8c02e00e9a1e7107380da6e06701a7105a6829c009c438e306380238821c400e03f63e0fb007b10dd880d3075341a9b02a605d880ec432983b63836c016c4129a19b009b100a6c03603d620eb10f260358f0d5805588393405600c9a1cb1832c012c4316208b000b1c3e601e6207310d980d26c1498166203310e980698fc0a603262093100980718818c61a30024d05188713008c706180218820c41898089a0031821307f44009a07d01f8de1dd005d10ce8807407b441da303680d6883e340f1815a380b406e34171a038c1d8d06c6c0b18331a098d00c60668f8134063443d1a08d000d10fa8c1d180d1a1a8d054607a8e028c07510e4682d40323406a302460ea883544111832a3c011812a201510f280728819461a500a51012887140314702280428801443f201f2303c80dc882e443e180723fc3b201e1a070d0d8606c882c361990099100c887a400c370748034886a44152005221c918743034341922050c0091e1f100f11038886c402c4406230e880c86824341a20021b8783038340a22191009110088c3c200c1a1a0d07080308f828300834381a1a100a110108c38201822041104080008e1fe00c0d02068203000343feb07f003f083fd437c00febc37e817ea03f505f001f0877860de005e10cf0877d0278706fa02fa867d403c013ea01f587bd03bd43dc20ee006f5f81b806b8415c202e01ce10670c09c035ea18e104700070e1f600f6103b086d802d8415eb01b0017a873d43ac01ac3c0ac032c2096100b00f308398606600cf50d30813d029870c7a01308718418c008c20861801807e841f4208f400f5f0fba07ba81dd436e816ea0375875d035d40aea19740975c0f40374201750f3a05d0839d6067403a10ed083680168786680268403421ea00ea10350c354034ea0aa1053a013ae02a01c750e5083280128608a000a1063a87c8011d7f0790043a81c843640164203218748034840a4209200075c3f6802420fb50f10071081ed606201a210510808807087830801084376a0bb403b50410c00403b6a0db502da0cdae1fc00fc103e086f002f0407830ee006e0867041380136be1ec006c100da86b002b0405830e6006608130431801183803007d041e8207400b4101a0c3a801a8205410ca004a0f0f5a00a0879041d680d6a0e41819006904356a0ab402b5c148004821c410e5a0620c0880196a0841025a0c5afc0080116a00b50f9a079a87e060f800781039a86cd02cd70dc005c080e043b001b020335874d034d40a6a05801935e093401350f1a838d06604130300c00f4083a040d00350382a000a040c6a1a341c81051ac1900046a04810e1a0440f830d010d4106a00341fd50040c3e001faa0f0103800d80e0b00030103ea86f502f5407ab0eea06ea8175433a813abc3a0003aa1ed5076a0680814061900090100808780018070d00050081b540400380306000d6a8100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc330f18824c43c72384904d089aa62e920a510ac04aaa6180217950eb0823a442121d8f14148274c11661e3104988334418a23af10ebd85dec3ef609eb0bf58286c3dd608fb056d824ec58520a210fa08244418c20c5904968205410be16f90ee887a14169d2c299a5885e5268530c010588878443e81282986008762417120a730af98582c16561db911448243c66a22949061b82c443c221f410f75857ac17d609eb0ef585fac14761d7b040385a6c19f61e5b1e8487624171217950bce85d343e9a3909050687a143e3a0b4f0fa4858a418621749049682744112a2f41042f4a5263b121fa51ac4878c412620c511d58875ec3ef609eb050d8296c127638491224c74a42e91384985c485e54135209d1051482d3c3d0a305093c4c29741256152b0be9820cc3de60a6b17444d62614ba0ab30f5985f4c14661ef30b358ba263a720b390f118588c16fa0abd0b6e48a2618021d8905c485e54122217110ac287d043dd60beb04f585fac14761d7b04038796c72123d098fa8828a413522509848e85d227213179d0fa68c1443e3921098600821e462e222f1048787c4412221711061b87d043dd609eb044d875ec75e209d30539875ac67e23ab09bf8c78c412620ad115f8c59442b0133f18ec485f8c18a208d10498858a42d6617490419854ac19da0c5d1b78c78744de3169d05894ebc61166093106288eac245e308010ec48cd444ee209d30f69829cc3ad625d10b35828cc6ee31eb3163849dc614ba08b3057987eac12621e230b1185e0c12f216dd05be854e262e308010ec482cac3e560cab04e985f4c146608b30f39830cc58e31e3104988594412a22c509438c200414ba1ed30595875ac4ba20c6b0be987bcc16721d390f0c824642b0217590b6e4e6c62c56152b04e9820cc16561d6b053589ac666a225d09d58c28743e992ab18fba824b2656317e5058948ac616ea092c9e58c56d43e812cb18ada82a3269631ef9056a82be2716316990adc4a2c63c4616230bc18210c44612f3184e9822cc12612731840082bcc3de609d30be987b4c156615810b68878c272631d6b0b3589742626317e305618f8c63c3a0b129718c26e42b720ad904cc822bc134a1fce9118c29742fc608c30561890c62dba0b130f958c0c62fa6176a9018c762416d217690ba44df4614e61e730ab98274c2fa60a330fd587cac11d625d1852e85f8c3c4616230bc18210c5da316dd0ba182c4a4da30b1d05894eb462dba1f430f4e4cb46102209309168c5f4c156609309668c57942c3228d10aaa4e3463d520a289468c5e2c109609d30be982cac3de63351049c4ed4613a6178a95a8c75442c613351852e85ff45dc13d51840082cac195609d30519822cc186616311f28c7b442b012e518bca856e43d7209850fec4a9462d5a0a8c9928c58c412623c5184508560258a3174905688560248a31795060a87aa250a30a1d04664c1465f2217949028c20cc2a553f918be9824aa5f2316150b7c4de462a560c5c93c8c2a34772309eb063d4ae4618020b890b2e87f8c3e4608a3055185b7c185e0aaf1b48826244fc215889b48c30042f2a0b9b0bcd8316c13d61deb050d87bac15760c470fa08278c2ce21ed50f624bc4614e20a289b88c26242ac20b9b04f58246a66231559121048c463fc636a105f18778c2b4639118eb18564a5223098905cd8316c13d60a1b05238311c77413a1184008297416b21d590b6e8560468230cab1208c28cc186538118bf58791c6d4130118b2e8306c67c20a1b0b83854f24fc31ef11df0c29c42ce23f0099f0c7f8c3dd60beb1830827ac2fd61d630bc38791c2b2615a305f14bb86100616dc9b70c582c4ec20a229d70ced8455c30b9b062d827ac14360a4706238da843ec61de29470c2e24131215890f78831c41451376184f8828a24ec309d30fd54ed8617e21eed04c44cd8611c215e10ac04f5862cba1fc30a9e8220c3c0e09eb0b434c58618021d990acc87d04159e09d904d2858ba54c309d30b154c98613e209889130c566413322c618a9e8d1863bb21f409230c312c3c46083305354c1863dd60beb04f585fac2f0e1e471dd0cda843bc52ba19b5082f8a67430a5d0b0582cac2dba0a7d04be8201273430ce10ef085602634336a1041a4868614d6155504198312a6d4317950ff185b4c15a615929950c9c041a0d22a19650828aa79431fab0f114b2863ba6172a9a50c5fac1a0d24a18600859742d321e991050c7d047e43153d1790c306c143617069390c5bc42ac13b2184f58781a56431d9505144cc862c3a0a429190c28a42de2157105444d4862dba252184e982caa724309db04dc4a48613d609da9890c2de43c463e2186058774c10d5362185c485e5414b6153b0514876543c093c218f03827ac173534218ef5874ea484308c30b11820143f5609d30b054ff0613d60a5a97e0c7b642a7937c184c489f062de20a289de0c552c13561fab060689304116a0cb505218308a738308010595832ac13a60a330aa5830cc458126c18eec854f27583165d0b818240c2a7922c19fa0856027983168d05e64b306498216229a60c7eac2c4524c1852e83034101a0cb50ebe85b727e830ab506064bd062d860a049ba0c5b641371274184f587baa76831deb0b0d85c8266831d8905f685f8a7a830a5d0b118788c52820cbd1bc04a50611da0c0c98a0c2974150a16230f118e1043cba0cbd055e8ba04167215390ad2875d42d860cd89c20c29742dba0b7d0a9c874e4174a0c989bc0c5b743afa08ed04064ae063b1217e304898344c2e912d818ec485c7c175e17489cc0c59741a0616030a9e486063e5a0c430f114ba06115a0c030ffa49a0616061e030a9e4aa0610b6081b05ed48a062cba1eeb060d827ac143609db0b83856e41606153c9f80c7d0414520beb1380c5fac3cb53b018400876243cde081f0f2f898025a03165d0ff182a0c13060cf90ec74c40610021d890efb85fdc2c1e26018ac085d2417a632018be9879ca44031d8904478263c2e9134018400876243da60a730ac0877bc2e91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b0b3d879ec13d61deb040d8286c3dd60a5b0ec38216c108e17db0fa08a5641312166104dc4a5d6180215b50f108f9d6151a15890b3d8206c10b53a7585c485e542e520ce905148296c13d6089b063d8b2c411a130758fb48b6d240eb09d311da4fed619da393497dacc0c417a537b5845985acc776b09d30419854ac476b0ced1edac247475692db58ec48909419da0931045985acc767209d3041985e242a563ab58f0e8aad66cca0c5c995ac29742fc61fa514388274c15e6178b0fd582ce43a721e230b1182af416fa08430f3c85b742aaa1f2b05a98d5126a6b0ced17e2494d619ea1f409c9ac76242fc6091d062e878745c6b0a9d064e85d24162615730519823aa446b336104004f0d62f2a08e91f2289b14732a0bd51fea89094186d3fd58bca8e954121e09850ac282d3c3b1e0c011d58875ec16f609eb0ef587bac14b6179b053d8935413a61fab106a4eb5664021f2a956ac20043e4215810660858c419a23768926ac30043da60a7311aa8835651621dfd066f857b413120c8d054687984796123558ec4859ac14661eb31284820041802236504e887d042c621f21132ac33042b013a559bd285e5414ba17e30f6982f4c186609d30be9828cc3f56176b06558cd444ba21e230b118763c3d0a0b4f1ecac230c158635958b6e8760c1625399585c485e54484a0c37113288054121e17610f708de943da60bd30fe9830cc13a617d30419828cc15e61f0b0bc587eac2ed6170b06558eac466a21d7b0fbd8974413d60a1b0ec78296c12762c29182885be414320a2904f28205413521fcf1d8087ec4174a15550522824e42b8a0b84900ac20043b1208391d58875ec16f631a504f5877ac3b1e0a5b0bcd896941182236514728274c3da60a730595875ac2b0217491c528228412a225d11a72c58c42cd638e5851987aca51cb08010ec4878cc11661fab05088e5941142174904a8858c246cb0b8904d4828a418e225658f768562272cb1e730ab985f4c14661f2b04758ae926ccb1d890bf1829cc3ad626f10ba448996171217950bce833a415d20a29052d827ac3af608070f8e87d326f4b08010bb087b842b012ba59c52897443b1e31a50ba6856d44b4b0cdf0f81857b4564931a58ebd82dec2ef61f7b04f5877ac2fd60a1b0f758296c2f36159b049d8c064585138a58efe8337c2bda2b250ada85d34151a272585bd877ac14f52b25860088e1413121589131287d343af60b7b04f5877ac3dd60a7b0fa08798419192625860082e245c8a0aa904f587bac14b6342593e087d02484b0ced17e28c092504b09eb0ebd4c096100216e105b0856025f8b1d890bf187b4c17a609d30be9858ac3ce6176b048e83174738b36f10ba44a71619d20ae90514487162f2a17e11762c243c2aca0cde9362c20042f2a3945061b833b4418a162b04e987b4c19be156519b08243a418b08010bf18247418ba1e1d0b7082d842b023b0105e985a746a8b17d30bb582c4a728b179514a2c759419bd31458f0e885163aa60b129f22ce81475612e4585c485e542f3a0b9b12224a9162e9215b105844891614e616b30ba48254412612445840387c7415d20aa90ac44811618021eeb0f7d82fec3e8215ad15c2c77c419ea096c91c2c30041736085b04f58206c3dd60bdb0b3d87d041372096106464da163bd6179a9342c200419da0b09068482ec416e215809642c58ec3bd615da9242c3234720a092c9442c27ac11f530858b158274c1656335113c44dc161a1227058be9821ca760b08010b15854ac13a608330f6985acc6fe1250586468e416772208fa9482c58ac2a56210584e9820cc16561d6b053589742740b1d7b05bd85dec3ef609eb0ef585fac14361eeb052d854ec11f6179b0aed829ec3f0e1e1b0acd82e1c127621f89efcc22cc3d6609d3051982cac3ad6166b1358487e63b123e990ec78c5c445e2090f143c883e456721e310498833442ca209511d8087b4471b120f99bbc878c419a224d89bbcc30042f2a08b3055985acc3d6609d30be9820cc14661d6b0439854ac2cd625d10efe8337c2aca2c79061b8a5642bda36d904dc4b1e63b120ced123cc342470f30ba9062e4a1e62f2a1ea5042a8295477b20c370ed285e9419be08af0fe787c0c4072098505a78c2e413a21e310459832cc15661eb304e98774c2fa60a330f698582c3ad60c0b0b55859ac7a7225d0985ccece43c6209310b688594412a23b009d9cc7624567308b3199cc274c46730a7312844f4e610020c0105c482974135209d105148e0e43e821f2104ec856043d721651050c87de42f0608230501825f42c0938398ada826643ce21720901cc30042b7209b904cc827643e813bd986008a56455b208b30f598274c14661d6b0b35897443bfa09b9066f857b46db30c8d05468258479612ad98f18824c419a2165104a88a36449b315d11c6cc8ac410bd28d98600876242e923b010539855cc3e4216d104e9828cc3e820b4f0fd5823ac5c621dfd12e84a5662f2a0bd50bea82614169e2599162c878c4126216d104e88594476012c598ec482e2411661eb304e9828cc14e6166b0ba48a2c413521dfd05148337c2bda158905f1829c410c5259985c4858a414520cdf0af68c9827d330c010bca8b0a414322de9061b8c064121e33190f5282e942b4a1fcf04578337c173208150af687d042df215f105ea8262266331d890bca8dea466a20b391ac482bcc3de61e3104988274c2fa60cd11c24829cc109617490a94829442aaa2731068a82d3c50331e8505824c06618020b890bca856141532169904b285be460a21f410b6a88c825bd30c0105c485e5448d2090f0ac282a642d3216f9182887f3c3e8209e50eaa828a42f4a1f2104d48eda413a608b30f18883a619a20b0505a78dda63ba22ab1042f4eda610021d890f69829cc121615810ba4826c414a20931065982acc2d661dd30be9820cc111608730625829142c1215550ee282e1248d31fa51bd48cd4416720af304e9829cc529137a984008762416561f2b06558274c2fa60a33045982bcc3ce6) (ReplayFast.packedGroup 6 0x16dc9429c20046c7a3e930f9088e4c2c621e31066085604460626e291c9c33443ba22a8305a785b641a0a153b04f5875ec6d453e938ec48b44c2c621ed10ee885744169e309304e987eac587a24938475828cc2ae625089849c200418021d8905c485e543da60a730ac085d241182162911e14b44e642615d11f0987eac13a61ed305398f88a7c271d89161e823ac14661d290ab985d22642708010600829743c620cc1147187d044dc609d30fd58588c587a1e230fa185dac2dba17d30bc182f4c3b1e30250b4c830dc15f231a50b1d877ac2bb636a30adc49b8e10021ed30fa587b2c2b02168d0b5082f3449c70c9d1c71c2a7468b928e3840087624171217950f7582fac13d617eb05cd8276c3af61e5b1b51856e413720a191c318274c3da60a730fa587b2c604a15810b46830dc2d420bcd054e85d242c5237dc9c31c762414ba15330f8587eac2c461e230b6187d0c169e16dd056c85e0c117a08af0ec78754415321e290a9487f3c134a1d449b51c243450a126a38400876242fc60b2b0b9587cac195609d30ee985f4c146608b30fd58272c3ce60ccb0bb5830cc2d1a3a231f11878c4198215810b5085f34179a0cc3054e8c1727c4708010ec487b442ba226a89d11c30043b120b890bca8f54412621631046087b843ba215d1048782d3c2e92162910e18588c3bfa2a8311e1c7d042bd60beb0ef585fac3a761e5b15908897243873a430bf14fb0e18021d890bca85f8c18a2094d15be896f43e421d81152182cac3e560cab04e985f4c146608b30fd5879cc2ed60c330498858c46f4a30250ee885744121e0c3705a785d2412ca35830efe8588c74870cc313684a90e2f2a0a5d1c41877f466a2090f066f855945506163104598274c3c961f4b0f6585a346b060b4f0b6185f343cfa15749ac1c30042db209b904ed85f6c13d60a1b0a9d879ec1a0a0a6104464aa0e19a21dd105a785b641a0a09b91490854ea7107363d0498858c419a21dd10ae882d3c72060c37181287b4c46070bd304e985f4c3f56176b161e4e40e2f2a280305aa8335412ca1665112e8243c2a761ee104f58ec04113608db051d858a44b3a08d09401c762417123dfd0fd58274c3da60a731bd285d24121e1629117e4f7f617120a5d0b118b0f43c461f430bb585b742fa6178305e98763c6f4a1f51048788bf62db236210682827ac3a760b3b04ed877ac2fd609b90b2d8746c2c1a272105144adf62f2a257d193e8d8f412622d8d0b18495f62f2a0b2b06558274c146608b30619824c42c6237a50ee88cd3264fb1795052e8cd44121e098505a7877442d861631045987acc13a60a330fa587b2c2cd6168d11dec5f3414461e7d059e85b724b7b0c011eee8b4f41182175104908f5443b1e3fb5061b8fcf43bfa33510487856e413b60bdb04f58206c14b6085b101e4fcf6100231dd1b1e824c42c62322d04508274c3c660a10969ec30043e821eeb05f5827ac2fd60b9b0f2d880f47f39363d845987acc13a60a330eb5859ac58793c3d8459858c2587b0a5d0bf18588c3c461f4306618d652407b0b890bca8ef746fbb0a2906748c98277bb0b890bca82ba4115215889eeec5e5416aa0cd51a6e8a514186d29dd9efc858c263bb08c10ba88f5443b1e22f11bd28c8b417a609d30be987eac2ed625d09a6ec5e545eba08c10ba88f5443b1e21c511ce4bd76180217950fa087bac2bd609eb0ef58236c14761d3b112e858c4116609d30f6982cac604a239d0bca8f6745a012a5d8ec4824a41611225d866887744160a0b4e9a2ec76242fc60a730eb58c1764da21748902ec7bb47f3b3fb5061b4be7655523c3506288e674728a3075061b48e7645e22ec49ecec337c2aca1e65062c4967618b20cf89ccecc1d4186e08e9040083004171217950f768e9b43b1e17510fa889fb43eaa16d505ea833a414520a5b0b2d8796c13d61deb0bf587a6c17360a3b063d874ec19f60beb168087d0414321f210ef887a243d620cf50f8687cd42ae20a990487883a42c6208b306598274c3ba61ed30b198de94104215809bf6c274c3d9527ed85c48c9b46ada1f210ef882624173609eb052d823ec145209a9067a876242fc60c8d0efe824743c3a17490539859cc3ce6157304e98774c2fa60a33045987eac3e660bd30475824c42c621623156a82c4c198617d09ab6c300417121f410f7582fac13d617eb05cd8796c4cdb376104c44e9b610f23fad1e864c9b618020b89063d859ec13d6081b0f758296c10b637c10fa04feb61712179516d68e0b42e520ce90468828a47f82089a96d6c3004171217950460856d43c420b511e56833a474ea0a290efe8296c13d60c7b18564f2b652ea15890efe8216c1036167b1856c7c344a5a090f1796cde946e5b1ed305e9830cc13a617d3051987eac2ed60cab12e8494b61002083905ba8217c7aa2322d04e9878cc11660a110450858c2645b08010f69875ac2b0225d104508d392705b0c011a66827ac3dd60a5b0a9d823ec3e821f211b66883343bfa3ecd1726858c411661eb304e9828cc165639309f66ce954599a090e9b66c2e2414f6167b0ef58206c1936085b14664b3363e060cde9a66c2e2411360b9b1466c2344115225649066c30043dd60a5b0a9d823ec3e821f211ea64cd36169e098504874f5365f1a2e4d0b188f7e4121e0cdf0af683234470a3ef49726c2e242f2a0cd115588217c2ba21dd105a782c141a0a1d950b6c828a4121e16290f708ec025f1b179514c68274c1166163106688aac410be2d8d8ee882d3c130a3a5504874a6363b1217950f69829cc3e961ecb1bd285a34121e098505a7893542f361deb064d823442c520cdf0ba4857b413a20c8d0f0e831d43eea366505e68217a7a1b1d890bca85f8c126231711178822cc3d66090f04e9828cc14e61d6b0675859ac4ba21dfd066f857b474ea29751a7a832347dea0c5b11c28286c2faa098506238778c169e091d0f0e8318c2e92366505898225415861f529f7ac3004171209890ac48798411521f41046887bac13d6089a9a7ac300418f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9630ef14a61e14ba17e304d587eac14460b3d104349a1e2cba153d1e6d8a5ec3c0d22878fe6877342b4215749a43c7ff417fa16dc9c43ce1ec13a623bb10654821e17260a429f83ccd44682237a49b83ccdec3c612707860085e542cba153d1e6d8781c1a0e09eb0bf58276c14760c7b0ac385e1c10761e470adc826e43f7236a1054c8258417c6088d064687934129a08630f0a85be27ff71fe30f038341c13d617eb0bc38791c7df523fb86008778c60c20847040d82f6c2b7209b90b4c8d1827df736a1177dc564c2ac61de2937dc597414b61e5b1fed827ac2fd609db0683856e413721e9913604c3ee11d215d111bd87eac13a61ed305398de9466f73e23049848dee587a176b0be982f4c7c2637a504984a5ee13d616d91c90485ee2c2a1f1c9f3dc2d8c3bc52e7b8b618588c3f5609d30af98582c3c961f4b0f65876e42d1a2aba9c3dc54cc1166207a983dcecec2a79207b8400886ec3b112fbb85ca8564a6f77157505e649eee13d6081b05238211c774123bb84008762410d6166b0ee9828cc3a661eb310ddc78c42c620cc10e94875424d771fab04e989b8a557708011c5d8297245770c5d064e82a74747534bb8b61898ea497715ad04b64e2ee2d860c050be6823f42f421574979dc26242d4a273b951d82e6a76771e990adc4acee2fc61f4b0f65875ac2d1a0b13066187f3272770ba106344a4ee3d7609bb04f5877ac3b76164718d0498ee48a616229d1dc94ac3f552a3b84f587aea64770c9d0589488ee15860c9505024b0ee3b1217e30f0e824741626174905618c32a7fb70c01052d8796c13d617eb04ed82fac773523db8bf188c2c3f552ddb8eb582c4a6bb72031062e4976e3aa60c5c9cedc2e0c43b529db84e98d99263b7319b052d4876e3ffa1e229f6dc255440622adb0b1149b6e2fe20ca49d6dc274c2f652adb93b0829ca65b72a61062e48b6e10c61ee29e6dc59744942153d0adc8a4843c0d28db8bf1857cc2c161d6b0edc82c4c158608049dadc2b0c16252b5b8adc826e43db224a09eadc7f543bc52d5b85f58306c2fd60a1b162d4a56e13d6315b8f7d82fec2b5a1e6c972dc77ac2ff5365b8f7582fac183609eb0bf58286c2f0e2c5b8f2385c1c2cba1fe318308da8416c6156305f18de6e2a7a279b8ad18564a773738b10fa04ae6e13d617eb04ed82fac1a0e15b912cdc7d043b32153c94cdc781c2a79319b84f585e1a43371deb0fc34fa6e2f2a09850ac287c3a4d370a5d0f6582cac70a61dcc914dc54ec1a093c9b852a87e541449349b852e8567c595635ab1f0d82ff43ffa16dd059587cac195609d30be9828cc11661e7306198946e10021ed11f118560413c209309f0dc20042f2a089f17ce881743da21dd10ae882d3c130a25eb059587cac195609d30be9828cc11661e7306198f88c2b0209310eb085b844d460965061b497ae10020c010ec485e5414ba0cdf0ab28d2ac612609d304598202c3f5620ab051182cf42dba1e7d1b3585dac3ed608eb0be9820cc14660bd30bf9855cc2b020bb90ba48f88c118209310fa085b045f561d8f05f2875e26cd71d890bf18feac16260c9d048e85d242ce609730ee9820cc13960acb1035c5a343b993fab85c985f8a5f5717950f75857ac13d61deb051d874ec2df21d5505824d6ae14ba162b0a958274c10661f4b0f6582cac14d6168d051182cf42dba1e7d12718773259570cc312554d2ae12222a829255c76242ba224931855cf8c42fc520ab86288fb0c3ac209309b95c57442e91272b85c982c4a76570a5d0fa587b2c1656168d0b6e879f42f99252b84e98d1727257167d0fa94a4ae4096089f1015858c4116616b30f598274c10660a330f6582cac3ad6152b0b358922c669620ca9815c7d441451202b8ec485e542fc63f0b1ca58cd2c4e960a2310658274c11661e310eb08c62c54e609850ac285cac3e560b4f0ec78774c2fa6084304a8829e43c161e730bb582c4c2e9230cb854a8281241971f4b0f6582cac2d1a245293a5c7eac13a60b2b15394cd2e2f2a16c305a78261463161f111fce4e52e1002162b0a958274c10661ed30fa587b2c165616b3053585a343c62245306608330c2b0216a11c7182f3240970801052e82ff43ffa16dd0595832ac13a60a330459830cc2c621e3106608a62e3ec2158098c5c27d47ae6159f1f85858c411661eb304e9828cc3d960b2b0eb5859ac4917308b05118563448a5308b8bf18330c60153f0b8bf1879442aa221f310058330c5a16230b84e9875ac60152d0b840085f8c3c6608b30f18828442d42220b0a8e8763416260bcd05b58774c1395220b8ec485f8c153a17490ab9828cc11d6300b8a8e82c4a40171d890bf18a7cc193a0a9d0ba4829cc2ae609d3051987eac11d60a230fc182c4a53e7178d0ec68f3ca43e717e31bb9893cc153a151d0bc68763416260cc31e79c288c3f9a37ed0fd5493ce3b1217491d80829cc16c209d317b9c22cc3c6137738eb585dac13a617d3045982f4c74e53d738bca8263454e60b2b065589a8c13a60a3304b2822cc18660c371d39cc0943c612a7384008762414ba17e318a98c34c13a61e330a99822cc10161fab0f1883304606616c30fa18330c104616dd0f9e8eacc13961dd30ef982dac17720b130e9487e4c16f21d509d59c20043b122c33050885a8419422d3305e6874a42d1a1d511c998232c2d961dd3051982dcc3fe60c6905dc87e5416f12d338ec482a743a5239338ec485f8c2e921d5104b9855cc10660a330bf9823ac17720b131e19c5f9416f12c338bf18c09417a617d31419c5dac7c613033852e8288c167a16dd0f3e859f43b1217e319698272c2b961dd30419859cc16d616eb1d6982e4c3a520b131b69c5d24152a1f529d69c7624153a24489969c76242f9a082d0b4682a741596083304b98912261a70801052e8792c3e961ecb0eb585a3452a617cd1229879f42aea16a10b358e3943c6129539a2985f8a62a717e30b18822cc3d6609d3051987d2c3d961d6b0b3585a3448a6345386618f8c248a723bd052e4e14e3cfa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x296f85f887d8c5221216f840087624112a17150bd485d3c195e0bcd12eb859d41a1e158106018bf5a70df09f51bd78febc2e2a23769fd7c555476a233ae9bd7c7e54675e09d304598e85a675f08010ec482a2c3c961f4b0f6585a3475c20caf0fe2820943b4215a91bdd49abe2cf60c8c9d57c2e8c2a792aaf860082e2413e21df105148b93c3e8124af8539879cc13a617d3045982f4c405d2f2f848e8ae0414e616730f39825cc13a61dd30be9820cc11661f0b0bc5858ac155609ab0fd582ecc2d160b8b04a58272c17a60acb0b468d96c4f9e202f05c74a0be2c4616cd0406480be100209310f1887b4457e127cf843c8290c3c460a230b618c73c3f2a36cf064f8280c5fee237698e7c55542d2a3acf064f8db3e11da2b17062e4eb3e13ea2b17060085e5418ba17ad0f22820bc102a2d4f0fa087c8419ea1df10678855d4184a0bcd0b2c833446e213d4f8bc2832925a9f165d0b3889a5c2b120ba30ed18b0da429f162b107b854aa5c9f0a5b0aad8c69c13d60a1b0eda8f25a449f179504c482e6c3f3609eb0bf58291c4cee17bb1b50878541069378f8b59824c24f1f271706574ee3e666e153c95c7c200412622d370f1885e342b0216d11cc7c7b0c1445298f84ac8efda631f09a10ac04863e3a72162305fc87b0a6d1f09d30f6949a3e17d61f409d47c2b847ccd2a8f8400859cc3ce61dd30be985eac17a61ec304ac856043a3a23d69f87c30ac3d392f0f851587a726e1f08b30fd5878c42b9a16229987c796c2fd60beb06838979c44ae26fa9c87c20042c56152b04e9820cc3ae616b30634858c4194226549907cf0847301220f8b7987bcc3ba617d30ac58212c76ad280f84008de946d2e2d371f284bfde3f8a08250eac833c277ef23d70ac04afde736e0a2899fbc7e2c18963df78ee9820cc2b560a6b05218788a53ef0ced062e4c7de1256152b0e9585f4c10660a330f79829ac14960b390f11879e42aa934f78aa582e3417e938f786798336251ef0c450ff24c3de3b421580907bc274c10660a730b598ae042aa2093095bbc2aec6d0a168891bbceb84195d3d7784e9829ca5aef158904c4859c472ef1df10fa04a5de2ad6166298bbcd21c14b921779fc8821ca7cef1e0905848769415e126778ff18291c6a4e37e6993bc28a444ef3e270ac94f1de3b4a2076963bc5f8c3d961d6b05898330c193a1fcc903bc20043b120a5d0af482fa43d6e09770ba485c542ee217c496dbc274c680135b79a8b8cd4448c139b78bca87d8c132a17f10b524fade180217950b2e826142b7209b90f6c85b644b353cb78ee9820aa596f15811a5bc75643ee20c249c5bc5dc4104928b78b9d87aec2f0a08a49f9bc30042e2209110fa049cde171229c50bca4acde647617e2999bc7f8c188e09471ac34b4de3ca209309a9bc5a443e8e3e370b534a4de2a6208c7064b8f8de68520c1b1b2d898de143617071cc04a8de79ae17e2991bc7b2c3ad625670ee64b0de17360c5b1ffd827ac1436153d05238311c4b8d2fd79cb3874e447ae15550b8a8225419b123d78f0c854643fc92dd784d2857942aa925d78bca82fc43ec61e95056c85a943d7609bb04f5877ac13b60907112b8b79a79af162b0a958274c10661d6b05358ec5a61af25e7060d8d96c14361707112b49d5e547617869dabc7f942aa92b578b2e87f8c78ae2257172b827ac148e36a10ac98558c604e23fb183d4b95e2cba09db0bc3856e42bc61e9912a34895e4d02165c9e2bc7f8c3c0e0d0704f585fac2f0e1e471b508ee5c2b252f979b2d8979a6f2f1d5904ac85a52772f156304f14ae5e6e822b5a99cbc5e543aca1ef69ecbc7594123d2d978bca828dc3aca0ade9ccbc2e6c18b609eb050d8291c188e2ba09b4bcde943c6126978b3882e64138a15891b4282aea792f0c7b0bc38251c111a36a10b368778a612f3d1704004825e2ece1f110f734bc5e3cf60a1b0bed49c5e482e17949d8bc959c14452b178ae6878c2662f0bf115f348c5e2c4a08649e8bc22842d4217cc9a8bc76242fc617650fb285552622f165d0f038321c2a7a08f50afe4985e3ba6168a9d0bc57443c612a178fe185e7418f60afb0b5683232682f176318084905e17e21f631bf3827ac173617871ead8ed826fcf1efb05fd8ef9e2b5a156c95f3cab843d1133e78fb18c09a47cf1f631ef3cc09c5bcf179504c288e9a4bcf0c010688858443e8131e78fc3877ac15753ee785cd8316c13d60a1b05238311c6d4209e29173c5f8c14e6157304e9828cc3f5608eb1ab34c39e17b215f1179d4fd9e10020bd11c9d820b24ecf17e3059587cac13a617d30fd585dac6acf162312b3c330c16253967840082ce412720aa11f33c2f842b012e67840082ce43a72175905ac856042a320cce9e33c88d416712c67860082e2411620cb10f4487d9a60cf165d05cd8216c13d6081b0f0382f6c2a7a1ed904dc48e9e15b209b89ed3c597413b6302704f582d8c533529a78f7e854f2634f165d052d8796c2ab609eb0bf58286c2f0e0d0704a38d71a794f0a5d0b6e8280c165609d305554a29e3b3a0a289853c5e542aca2d5a9f93c26ec2d492f2786698564a6e4f0b150b0249c9e13d61efb05fd892ea664f178705f148c9e2b722c85047c4b49e2b4635278ab18564a4a4f1e071ffd827ac2da617870ef14f89e128e0a1b0aad4d89e180217950b2e85fa43fd21db705bb87ddc2dee09f70b5c85594604f09db13dd82f6a7f8f17950b2e87f543eaa1de30bc3827ac2a761e0717e0878126b8f153d12e3cda847cf539c784c6823a4528d31c799a885c3a438f0c011fa389a1c128609b50f4c856e4450215db0bed877ac14360b7b0f3d82334111a1751129a4fd1e3db20b63047a826e43cda09db19a3c27ac17f5234784a187a642b722c85067c4951e16c6153c9ca3c23d42a79294794238e21c2ba21d89199c8a61a6c8f33511f8382cac3e560cab04e985f4c146608b30f39830cc6e0d28478661876242fc61e1d0589875ac11d609d305198e1ec2ae615d112844b61e729616309ac3c564c6d42) (ReplayFast.packedGroup 6 0x9e9047b82ce416266a010579510469fc21d39057987bcc13a617d3053982acc3b1225090ec485ea43c614fe184008762414ba17e305be82fe4cdc20b39057985bcc13a61dd30539823cc2be61f4b0f6582eac3ad60c0b0ad587b0c1626095d37708ae042e2a08690bd4833642f426b60b770c76243a3a1d291f7f8290acdc31d89052e82af4c1c24ce112848200414e61e7304e985f4c13560bd338705338610021715066c823cc19e609d30ee9826ac2ba670e18ac087864664160e18400876242f4209a129b0821a45ee609d30fa587b2c17561ec335b0c2f342b1a168cb9b0c23b4193d53618ec48de5c17167d618ee9859cc4a116d618400829cc2ce61e7304e98774c2fa617b305d982e2c17a637970ac082f04af417e61852e890c42fc56e618be987caa9cc30d0910bb83172acc30801052e87eac18d6166b04e985f4c14661ed30b99829cc11e61f4b0f65875ac3de61eb3059c874e4668209e923d093e84c0c230aaa830dfe841001606184008315cff4309310f1885704631d4fa18bf18599c7c6157a18b0482f1415e147a18bf185d4c16a60a95064a87c549b4153a186768331ac74308010ec4874c4166216090bb35368610021d892cd0833641602170112845668610021d89052e823f42eb266a1375050686131228e10af887d02dd43161d0b46877342fa21e30b350c7a44126146a1843487a72f54308010ec48297413d216dd059585cac3e560cab0e8e8274c3ba617d3051982bcc1316178b05b9879cc18661d390aaa85d2447ae15812f90c26843b420c68a790c200414ba1fab06358274c2fa60b2b0f7985b7413d20b38a990c762414ba73813820875743a7a30852b1087eac10d60c6b05358274c3ba617d304198a1c42b161ef3062582ce42aaa1d19059487f92ac43080106008762417120a5d0bf18788c2c461583055e85e0c117a0cbd05a18254c3aa60ac3059c8317415e616f30f798287413a61dd30be987b4c14e6090b0545858cc11160ab304258555413ca0b290ba48883c11da17ad042282514170a68410ac08230410420c510f18833442b523c9b0b2c93504918256c10428907062b4e0ba7055687d3416ea7740bb60ca2143af556c18bca8d0a43dd60beb04f585fac14761e5b2a609b304ce821f4f36a085e3ad98317950fc79b504119d54c18b2e87f8c130616930f498e1243b1d48c18600859742a6a1d35059a87bbc2bde08cd05569dd063af62885049659d062cba34290af58306c3bd60a1b054385c1c2a7a3981047a82d8c2bf96d418f429d9029a830c010bca87a9c15de0a9f044f87c7c2d3e1e8f04a782c7c3d0a4141bb20827ac3dd646410fd087d02ec8308db051d9990618b209f8a320c30042cba1eeb0f7d82fec3c0e1f410ad6854f42dea5c4185b1875b2d8830b890b4482e6c2f3609eb0ef58296c16b638d0b420c756411e20a24b820c200414ba5e0104f482ce42de61ef30ee985f4c2b560ab30425831ac2aaa1e2321408290ae70308010ec4829741a02155d2740821ac18d60a6b0b358774c2fa608330519874cc3de60c4b0f5982ce42aaa09310a94859e43aa14e818f119f204167216f30f798774c2fa615ab05598212c148615552140c55e412617c818ec4942042aaa0b290f3c8290c2b561dab0ee9828cc19660b333840c75441261508186258cfdc106609791bc757c062fc6084b0635855542f261e22b380c29742fc64e01298087adc12ee1d5d3d0054c0614ba33412f009940413a60af30fd582ce4157a1e22b280c29742fc60b2b0eb582c4c6a2e35b7042582af42fa67e018f7982ce2bc030a5d1a908bf7a9c030a5d0bf187abc3bde155d3d00c2c4c5fbe6a0184e9875aa94030a5d0bf18237419ba09230a918748c1646172306898259c16de161f0eaf8237c12ba0b5d06098584c18be34ff048e8ae0414e6167304e98774c15e6098b0bc587eac45fe0b390e9c8588c2aaa2a8f17ef4fbfe16721d790f7982ee42fa615f906358588a45ff17ab0b79821ac431d34ff856f8f8dc193e08ed17bf4c3fe3f7216f8907fc58642bca164497bfc5874777e09d30bca8597413ea303f065782fc43ec632bf103f85a243faa1f55139b8296c2cb61e5b04f5877ac2fd6178704dd8341c13c61de30b5287af42dfa153c903fc30043d620c211adf87c847b7d3bbf8ec4858ac5fbe23bf8434831727b7f1ed30f25886fa6b7f0c010fa087bac13d60b1b0548486fe10021d750ac082034156a1d4b1e5b821b2657f165d05cd8ce7c7dce09eb0f5e87bec17f61e071c1f854f27e7f1d890b2e858743b3e305f0efe8e57c73022257064f8343c11da375f0bc48b77c18be303f065782fc43ec609891f7382e6c3d7a09eb0a9e87bec17f6383f857a8a0fe2b5a1d6c981fc5c54643e09d317efc2bcc2f1609ab0fd582ce42aaa1e230f3c8290a5bbf0a9d062e858ac3c56092b0a95874ac13a61dd30be9820cc14661ed3047987d2c3d96158b0ad587bcc14d60a4b0b46885bc3c4631f705214dd7e563e091d15c0829cc13a6154b0b1587eac505e0c5c92afc5c541049395f860082e243c0e0d070b83827ac2fd60a1b05cd8796c1836225f8ac48262413e21df1122fcdc7c1451385f8b7887f442ad1305f95f78da7c18bd3f9f8f618588a5f3f1f0b1bcfc274c14e6331e9dcfc300477c20b8899cfc597417360c5b04f58286c3c0e0a4706238da843bc623110bb1854f26d3f0c011b2d8a5bc195e271f064f82ab416ea0c8d0b3d8206c10b6309f8ac4826243be22aaf1b8fc31c43e81271f84768c47c563f231f198fc24745701231f8539859cc13a61dd30b15828ac3d3a0c5c988fc76242e2a321f04e98d87e1166162b1d0fc31743f521e30990fc20043b121ed305458792c104a0ba90478831742b021d75049582ad42fa60b4b0bfa4afbe10021d89179785e24153a386f064f823b418ba162b0f15824ac3a5609d30ee985f4c14661ed3047982a2c3e961ecb0ac587bcc16960a4b0b46885bc52de0caf041287f142b5208f10fe6856042d860ab50fac8300c1819)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b04fc828642a720b7d04d085fe419b16a298400859743d761e07065287c942ec616590a9e854e43a7a15c1064c590a63e222c6729988ce7c15326730a414d40a411da0a96a814c555cc053179539248279c2b4a0a1719cf87d8c2d121fd50faa8778c4eae0ca4b5e4c5e542f3a0c090ed285e943f4a0a17040b8279c2aae0a990ac282b1419760abb04f5877ac148e1f5b0aed82eec3f0e36a10b7482ae43bc61d25041a55b2614ba17e33f18854743c46162305c185e3412627b51045950b262fc608133c285732613821580b664d2824152e5f490fb692a242c56092b04e985f4c3da60a73043996a243ece15ed0aab57d262f2a578906768555c3ece724904f3968c4e62246d104988788c2c460c510ac1915243d0a17e7046182b0cfaa246113528515262f2a71490b4487f543eaa5088b8a4c59741736179b062d8e65c13d61deb050d8781c148e163b06238da8413f21de30bde8951ae49317950b2e856143e222c67299882e6c18b639970bde827ac14363da70f038291c188e09b90a9e8da843dfa1de2bfc4c565c155a085b05ba8206c4d5d57898bca85974f11209e70ac292a242c56092b0a958274c2fa608330f69829cc10e616b30535824c43c46155706288560cb5121f670f888b19ca6620b9b0bcd8e65c2f7a09eb0ef58c19c3fb6163b187f56a263b122685152252a263b1217e3062e87874123a366504e9822cc3f56370f0f188588c3f525a08bc44d8244e62246d10f18938242c4550898b2e9bfc43ac24eb10ef392824152e1f1104f3968c4e62246d104988788c2c460c510ac19142413d60bfb0f0387874dca21d3d0a9e823d4b88145098b2e8236c1476178704fc8778c17c617bd05b183164bc13153d3704c768c7ff54e098ec485f8c18ba091d0fd485734b4131d53118f85d22941308ed2c04831742c3a1e1d048e8d99413a6153304598552c12620c0d055a87542b013162b0495854ace01309d30be9820cc16560b4b05358b302dfe3165d163382e6c2f36085b062d8ce7c732e09eb0ef58206c14361fdb0a9d8781c2c760bdb0b3d8311c3bc669f12998826e4b3e317bd14d35a7c62cba09e72e78820446f4a0a970f6982f4c186609d30be9828cc3f56176b06558b0f42b2e0b7505b182234177a153ca178c5f8c628a0c5cae78c59749d6273110ef391b443c6209310f118588c19a20c510ac182d0c2df21fb93c1885c12bee31d6127588779cbce21f11045c8895c152e1e070476827ac1476557131b8c7eac14d609d30419878749ae3091d3ab8c54ac556955718f118588c2b0609f90628824c411660ab304e985f4c16560b4b1260579c613ce60912d189cc443d2e46d104988788c18a215833638827ac3c0e3981054b823b4d7220c5cb638c7f8c2f3a0b1b046d828ec19761d7b040382a4413f20d03068682c3418b20ccd0f629bec618a61f1ca7d8c555cb16209e705d285694102e0a1722d88b19cab620a911cc08781c120e09eb0ef5832ec137651b0aad8c2c6cb362171aa2d8c2e6c2f3659b184f5877ac3d760abb28d8c329411c61ec4a0d8c758410222c67190782a5a9d6308010ec48c5c4b96225d10eb585dac11d609d30be9828cc11660bd30ab98b1c2b96308010ec487eac2cd609d3051987b4c14e63770ac58c895c3c0e090704f5877ac17360cbb04dd8b19c3e7208b90f9282b14ce630a1704d28205af66317e30f118588c2e86272ab998c27845315533196338aa042b714331852e85f8c3c4616231ced87e0cd26217430ebe82c4cd40234f6b498c29742fc616dd3f3082cac3aa632dabf18c20043b121fab0b358274c14661ed3053987acc84615a31b98891b44946309310bc68788aa4630b830fc18bb42846309313218878c2b86308010ec48fc1c6d2e09313218cb4dc2aa22c50bc18c7bf4ec2158318b2e87f8c2c7a0a830b4187a0c130608570f378207c3cbe09dd0b898227c5f3a0aad04748d91c10bd4bd1848f8c71c16563f07179850f4612627dd185958274c11656dd18ba487e4c10d21554aae8c297419de2d811d6a85b72b3a3165f34e8c5d7c123e1f6f1b23547462b2615430b7c507462e0a34210b2357b462fc60b130521875ac13a609aab368c5674145146d18fd5831ac13a617d30f6987bcca5a30b392830874e285a309430a9e5f3462f2a16d505ea89cdca12209f8aa68c7f8c148e0b4717935e346180217950b6a82f544e6e0a5b0f2d827ac2fd60a3b05f59dd429ea30b150aaa5dd463e82175104fc59d4616ea4751855687c32f6a309d30595875ac5da14b51852e82bcc3f5663518e9c82df42c457d518bf18204c14263fab0f1187eac13a61d6b18555e54614ba17e30f118588cdca21e5d23088784c16a60cc329905b9462fc633f735288290c6a2e174304d59a80416256a51852e85b749e420b2b0f118274cc6217c518f158f7dc2a556c519cc0931461a0e395f0bf58796c4e6d44519d908e602f0a31d890bf182e4c3f261e2305358e8ec10660c4b0a9588efc2aa94f91a35087622ef231d8517fb55e46181a080d0bd087f042b015b919d4782002d7231d890bf19864413a61d6b32c88204c17261f931a2e8788c10d221a0b2c8c76242fc60b131b328754c2ea60b2910d08588ac3230a5d2f4885f8afd230b930f1157a4615e609ab0fd58788c2c460b9305218754c157a0b1317da8e59ae5230c030b4f54a462f2a08150b3282e6415895c91b988824c2d9231f990bca85e742ea2094305da827e4119a1e1510bd522462b4a16aeb848c7ea42e915091b7088296ac123162b38888c212fe233981064657c462f2a094f0f4287a3aee2317e3059585cac13a61dd314c385eac3aa61ec2b988c22cc4a423588b188c26ac148543119cc0833ec3bd60906b688c31743c3a091d1b328274c15e63bc10e9c8756473814911848e8c402e22309d30f698de92c2230c0104c4830842d115e11855682a32dc2309eb051d53846155a2f9cbb08c5b6c2a7617d90b825184614ba0abd0ec182ce4ca0209d305795484610020a5d0bf182e4c8822) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9305498559c3cae16df05f18c76c4e6d40858600859748a727ef92d828219c12be1e0f0be7993648ff15b0585c485974cc0a1fc9053387a9c2b4e0bc70b139d8142f0e084704f58206c3df60bfb05038781c17b6167b0ad6856e4137215992f02c54f4b97215d904935d81617c66e0920dc59816880a6ff90ae785b3c2bee27371b2d8296c634e2aaf04f587a6c173609db0f44856e43b321570a202c59743fc60a830b4187a0c13061e9304ee85c4c2b3e663904875bfe61802165d326c927e417ee47f9b1fc827ac3dd61e0720dc8211c10365b58b1fcc300413b617870adc82f8c83720999066285c1c3d120a1b0ef88306c3e8149f9939b8c69c14b60ba304f58cc9afdf30c010b2e85c3c19be0b670faf823bc145e2737052d8796c13d617eb04ed82fac1a0e6958be7cc300414ba165d363c85c3c19be16df0aab82d9c3ebe08ef0bcf85a7c145e395f313c82e6c2f36085b04f5877ac10361eeb054d8586c17b6167b1f5b8233cbcf2153d0e9e826d42b323ca70546822343d720a7d0556825842cbe1f410ee8859c42e423b2b06288274c78795e79860082e2411ea088d0646856d4155a1f411022877c43bb237110f34828c2c4f309890ac4827c43be23b9eb63cc59743fc65fb90f918228c2ace1e5706178578c2f0e0c4704f58286c3dd60c5b35ac57ee618020b890bca914e4ba721fc904148299c10821ec90f538569c178e162714b78249ca67215893f5c827ac13b6178724dc8ffec2da61da305f1526e62f2a165d20dc85f54aab141b9a86c85972fd73165d0b6d87bec17f60a070f038291c2b5a36a13d9c8211c10360bdb0b3d972e43dba15991728572e614ba165d0ff185e742a7a0c7d05b1823d4794e0c8d0f3682cf4155a0ba705ce8234c622e16590f6c8309c3ba216c31b708dc9af6731fe30ef182f8c2ac673398ed18564aa6730b9b326c827ac148e36a0ae9cda4e4101e0bf70f078243ce2b215f6a29cc2e24179217c9302c5a4e62cba1fe3391c82a0c2d061e8304c185a4c3d2609dd0b898567ccc73089f17ce82ab410be292b06688d26ae473165d0ff196b64d5b215cf0b679b0e672be365b3fec950e617360c5b1ccb827ac14360a4706238da84a0731de30ab1900e616c6379abfeccc27c18015fd985238791c128e09eb0bf58286c17360beb0aad9f762d7b35ed932ec9cf6613d60a5b0f0390564fbb30c0105c4826242b12167105388d092cbb30c0105cd8276c2f0e09890ac482f8c2ce20cc50fa0859843d715ed98b2e87bac183609eb050d85e1c2e0e7ad9ac7482f8ab5b317cf356cc5e542cba7f590bea99364d6b21eeb060d827ac143617870b8394362c9b3165d05cd8316c13d60a1b0f038311ca1b31de305f182d8c755d7f5986008597496b26b5905cd8216cceb309eb040d8781cb6b30bdb34ac5ad665aee0c00a5acc59743dd60c1b04f58286c173609db0bc385c1c2b1255598adc85664198a153d05b18578ad2b315b91130826e2e2b3395f1b2d9796482b30c5b050d913a2bcb309890ac4829c4555d7659852e85f8c1086178305898f29c3cfa4d99057585bac3ba6083304658572c40d56c59859587cac13a617d30b15879cc6bb578598b158274c2be61d6b067594166de320bb8b02cc215c102e1557163382e6c18b609eb050d8781c89d147998ec4829742fc615e52acc85b7414fa0a23042182c4c9b320a9512845366614ba0a7d1c955566614ba0b3d0f9e82de2f3330c0104ed8576c13d61deb0f758a2dc2c3609d90b9087d02dd330be504a8875e2ed333adb059555a663de20a28b34cc5e543fc61fd50faa89cdc9533165b0aad877ac1436174704a38bc9ab93309eb040d87bac17b62038aa4cc210c786564998a8f857b42bad78998bab857b42e1d68998663857b43acd7099852e85b7414860a7d05115fc662ece15ed04ab5bc6614ba67190bf15dc6616ae15ed04fb59c6662620a23042182cf4162616dd064a8e4aaa63355190ec458c6616561f2b04e985f4c2c5629873a8cc5dac85e155198ad4876a4721e1e30bc8cc5f8c10261f8311ed8788ae233169f0f76878dac233091d0b0e96fa2fc331fab1dda829aadc336e110a9d5386614ba17e32c0483174f83223b4bd0cc29742fc61e1d048e96064b0120c5d1b329f06613a6154b0fd583034101a1623065a875f43aa67e60ac0cc27b42dda1dd6a40cc20043b120a510f14856043d421e08aff4c274c2a961fab0406830342c461d7d065a9a4c2b7d308010ec493ac49512162b0f15824ac2a5609d30ee985f4c10660a730e99821cc2d6617490498878c42b521d5104e08782283d31fe30f5d8291c72220ca4a774c300417121d4105a0822c419620ab10b5887724179217c9042b8795c2f020c41046485b24e1d24a88aa74c3034197a1e22a274c5974732e58e98ed182e8c771d48e984d29c2a2e1d30a5d0b15824ac2a56290504e985f4c10661de7047982cac3ad61ef305a585acc14d61e230b11975a43b067b310b6e575a62f2a0a5d0bf182c4c158617430bf39a4c43d0a0abd065e83034152e15573d34827b43ece17a50fd28205c13ce08150f819cea2f4d308013c3487d9c3c626c690f818279c2a7215a504d083362d8d3179539d4990a4102a09e705d28205af0d317950bd287e94102e09e7040a87c0cd79140698eb599642ff531d7d040657ea610e65a88b7d4c274c2fa6092b11da55ea62fc61d6b146d8325416255ba9949d85e52d7531d250f7152ea63f5a0c0cb9d4c5e542cba179d27588779cd9924ca90aab972a43ece1da50bd287e94142e081704f38561415320ac5065d82aec13d61deb0f038291c3eb615db05dd87e1c6d4216e9055c820d42bb21d250a9e82e8c3dc55ca98af692824152d4ca98bca9af243ece60a905ea856142d1209e70ad29c2a62aae339f050b582a610021795052e920a494124a89054b858ac3c56092b0a958274c3ba617d304198555c11e61f730f7985acc14d61e3104988788c2c460c510ac1990a413ce0ba50ad28285c673e16890faa9a8a413d6) (ReplayFast.packedGroup 6 0x20311b23857bc155a43850b86515d6180256d52dda8331c2ece1dd70fb387b5c17ae20313c8a8d91c2fae0b75363a827ac148e558504238206c3e36167b0b8685884136a08910fd091902d8eb0c010bca8597416360c7b0bc385c34ab0a76050b10826d42c8e1e470b69822443bd617eb1ffd87e842ff615fb0a9e856b4b8815bb585c485e543fc64cb5067287b943a4e1e17068b821bc2f5e20311a1487bac2bd60c1b04f5877ac143636971b23824c462e20a3b063d85e1c19f617070668831bc18a20c8f20dc82ab416ea17d50b8685be42b060a4d051182d0c12594cb5860082e242f2a1fe334a2954d42a6208b1065882ac42d621f47054b880c46c8e3171299c8565c3bce168905ba820543faa76050bc387e1c13d61deb05fd8291c1576096d0f6282674e67155359a148325c180217950b2e8f8dc6cb635370e8f880c46c8e3171058f87a3ca86a09eb065d87eec3e0e17872ac29d8142c8e1e470b69877ac2fd63ffb0bfd822ec2bf615ad27ea550d61802165d0b9d87bec17f61e070523856b4ab0a1f870ef582aec10f6088727ead6f542dea0af50fa0854f4176a45d4adeac30042f2a165d040a9a7548baa153d05b1875b43be20bf10b8487d043f0a5290a2eac2e8c2f320943043e5a7561802165d0b1087d043f6a1fa10fde82ef43ada16c50fb187e12adab0c010bca859742fd20819060c87b1c19ce16e70edb829dc10ee168d1018876143bbe09ad1b23824c462e21e750f3b831443b720b37055682dd42bbe0815041f85f7c2e7e08bf0b5f876fc92aa09eb0f7d8291c2b5a5585061f87e1c108e0b7f0ef58206c12fe163b0b3d831fc3df2170d052687f7a92ab1795051d87be411f215830f428288c3e6e1e1d11185d956171277950ae385b9c3b6e0b770fbb85bdc16ae09f7065b9e15413d60b9b0bc395614128e0a1b0aad89cdcbf29785585c48296c148e27371b509ece4188e0a1b062d97e561312158904f88bc42ef2b165d0ff19a6543c7a1f2304518324c152615670f2b858dc185e16df0af185e1c188e09eb050d87bac14b60c5b2ccac9cdcfbb16995b48a914e4952a6695374a9ea543c6e0b672b0a5ba563fc61e9306338299cafc96695843395854106d7a95a94a8231cf0ca1766a54ac335c2c4e5614a94ac2e24c12a16910fe487a9c2b4e20312c4a827aca62a0aad1b2382e9ab12b0c7b1b2382e9ce12b0aad05ba83232c12b0c012b0a8331c3bae1ed705eb880c46cb67915298a827ac18f60a8d0646856d44a6953158b2e8781c148e36a120dc8211c1036167b054683234136a3946bc8ac2ab46c8e17d6b48ac30042cba15350e9a876bc15de1fef060f8547c139e43850446558568a725fe523f28759c12ae1f5f047785e7c2d3e0a2f10189ff94b02a273734e88296c2cbe09eb05ba831ec19195815b13c8216c1036167b06469a74416ea165ebff2c2ab4b3a15fe58ff185a4c9fcb1e93063395f963f2e58310acf51f962cba1fe328f287f9c144e15cf0be785b3c3b9e20311b2d95794ffb2395f2a1c557964e6e0a5b18d38d91c13d609b505e7831ecbc2151e585c487f8cc5ca1fed060e85e9c3b2e099f0f8f880c46d2e3647066887e7c155a0b751282878b2c5cb0b890ff19e194c8ca1d2704e48224c10de17af1018969942cba736504f587bac3df60bfb05038781cd6b215ad042d8206c2cf64e650a9e826d4151a36470556831bae6cb165d05cd831ec2f0e098935ac857ac3fd60c1b0ef58206c143617fb0b03877ec2e0e15ad2732854f4136a0ba30446859b42bc54e658bce82d8c11ea1e6d064682ab417395a658bca87f546c8e0c6f055682dd4191a0c7b0b3d827ac10361e070423906e2c8cb1795206285972f0cb17950f0b9ad143faa49f8b832c5e54c74a153104638339c3c2e17170ecb87e5c14ae09570f7385d9c192e1fe7104b855942bda43c4b1d2c5e54e04a1e3705ab858dc186e15d7041b8775c2eae1f670f6b82b1c17ae0cd70ab296064bd4a7ea5b4a28fcdabd4b0c0105c485e542cba1fe31b2d948942faa0ad504c29d8142f0e1f870423827ac3bd6081b0ecd8296c2e761efb05fd8781c130e0a470b0d82aec110e0bdb0b3d856b4a24a1eb93a92854f4136a0ba30546822342d8a087d04b087e14124a154d0b2187d043ec6156d1c1c93496514e1592ba92c2e242cba0b630eec827f42bb21e6d0eb6859a4101151258600859743fc61fc30b9c826642b321f410a9e87bd416c60c8d0f368c45c155a08d30be154896180217950b2e9e094ec0a36a10b698291c7ff609eb04ed9a562f04b0c010b2e85e1cceb20846b812c5e54ff8a60258eb2825942e1d7fc5bee285a443e8e1ec70e938229c2f4e0c670f3385a9c3ace1dc705139a2643e2243c5b1629ad12fb8b0c010b2e9c5142fd21fe90edb82ddc3eee16f70a9b821dc13ee0cb73b8c87c443d7209db2ec282f6add8b0c0105c485e5417221f9105e38589c3f8e1585054c82054464d52c5847491012c58b17950b2e87f5417aa2737052d8796c13d617eb04ed85e1c1a0e15b904dc8778cb3e20be2b062c5ef42a7940c5b5a287f544e6e0a5b0f2d8556c13d617eb050d85e1c1a0e7ad8b5a2d7f646d425ed939ec85974173617873eec82f8c3cb6155b05d18768c2fd60a1b06838ee3ad28b0beb1c0897b62e28b52852f229591415de1f110ffb579162cba76450f1e95912ec8b7a452b22c23a4cb096645b91c875a4cb097a45860082e242cba15350e9a82a9c112e1daf057787fbc183e151f0b2087f743fee09cf324c8223418f6167b0f3d827ac10360a1b052d85b6c148e085b042385f6c4e6e36a104c48562417c60a710662828a43de22e50a1c2c31ec2cf65d8584f58206c148e08472ac2cda84f6716585b14292a14dd0a7e8530c29da142e1e1f110b4f586163e3e1f110f075fa163d4e1f1105e35ba1613ce1f11054b5da16880a5685bd428203c17ee3e36bd42c7c444bce17af1b2d52a16161e1f11054f54a16b0327118b142c5e542cba1fe33e7c87f5417aa0ce90574902143e46))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd30be9820cc14661533045985ecc1316178b0fd58252c3ce60bf3066585dac2e1617cb06199ad743bae1d6535ee82e942b9e0cad2e189edd2d7bb17e3048e91334143a5ddd0aaa82a547c615ddd8bf1827943f260b130f29832b41802165d0ff18d96c6c8e31712e1896d7412620b1f0f4787f94530e0cd104e8831443aa2084505a18253cbe2208c10fa087e8410c2675d2e6ed2374f1ba09eb0ac39142410a61dbd04315e3763fc60a4713cd9190291bb1fe305f185e1c3f0e09eb0ef58291c8c821d470ac98790c2ca5675d8bca8235483a236a0adaec32b43c616b5d8fd298d742b620ced058458d764d0a44cca1aec578c16da33470bc35b576865a0cad3d8e8327c2d4e0baf06778227c10ee171f0bd787edc192e080f067685e5414ba519d053e825f42d3e1565048e85f8cc8ba08b30b5987acc13a608330519854ac2cd60c5d05119517617263664b22ec78c41262485d0b158da3c8539485d8ec485e542fc60c5d0fd48b60414e616730ab98274c3ba60a330bc587eac3c1608eb051182e4c2f1a0b1314c385d4c14f215791b2d85554100a1da504a7874bc130a1e95056c87d8cc239519d8ec4829742fc67e191a9a912746f6a1e31049890a7418ba3fb50fd48b604aba2231f059e8754c1445429d8400876242c56092b04e985f4c14e608733b8e512763b1217891d9c9a2763b121d2904985c2763b1208b30b15878c412620c5d0fd4874a45b01771d96c095c762b520ad12e6487822f63b08010ec487ff417fa0aed368e8320415021e910b339a8b2da3b08010ec4929b46682511d0b4087a043a620b310f049da6462ed511da50e9cfb2c23b0c01181382ae414421f410fd085a943d7609bb230ec27ac3bd617870b238ee82943b08010ec482974146a1635056e87abc1a0208810bfa8552c169609d30be982acc12561e310498831743f521d291a005ffb63b12162b0495854ac13a617d30419876cc10e616b30498878a47ced73ed84008762414ba656d04f4857a43bd21eb7048087c049eda162b0f15824ac2a5609d30ee985f4c10661db3053982a2c3c96096b0eb5833ac3a660c0b043982d2c2d661e3104989f3b42f1215b11f3b5f3b63b1217e30ba48f1dc3f5217a90ae8856a43cc64e610eba829542fea08b50ea89526416f20b13041187d4a9edb1d890bf183174123a23b51fda8274c11661e310fd485d242ce6231f0ee98754c2ea61f330f05820142fa1656d8ec485f8ccd9a0a490f098c5dc40960b2b0b95832ac13a61dd30519822cc2c560a2b0619831742c3a1e9d101796eb294db1795052e85f8c11ba0cdd04898344c18ae0af705b78237c18261613068782b7c2aca365b0b0e824743b126bad04e9822cc2c561e31062e87ea45702231f125796eb62b9a2986b5d6c200418021d890f69829cc17562b81225683174113a1fa905d4878c4156617d3043982d2cb5121e090bd2876943f5a0bb10417832bc2fea15810fb1831d43e4230270fa082664a55a72ad94ad85e1aa55b17950b2e8578cec0a1da305d185f547ff6153d0aec82ae2895b1e2b0a958ec143ba608330ad585acc14d60a430f188288c4a3609d10f615dcb62a966fa905a559cb662ee1f2b362c85f4c3ce6176b0ec485f8c123a39c4a196d64b4101e0d0f0efb8583c3b8e1ee7049b85fdc115a66ccac96c5e54dc5a0af705b78237c146e096512f38d96c15bd6e2d840087624195a4a2d064082a043d2216a73516d0f4462ed4a2db61685b5c3fae1d5704eb85d9ccd9a1dd6b616c5e5412ca682d06738785c3f2e25e71b2d8255ad05b7fcd0f74826dc2eee25e71b2d87bdaff9b334122e682d942b6e1eaf0f3782ebc4bce317705f587dbc165617eb34a28c18413a61e47056785e2c6d42351704d28d05c2c5d45cdb4e685edccd9a0876b4e6c979c3dd609eb0bc39bb34113e17af1b2d85a7add9b66cd0ad78207c5ab6091eb366c762440963177059587cac13a617d30459858ac3ce609313a6687ea411da0c5cba66c91243b1154cd85118204c148544cd840185ff418060c9f0b5387edc192e55d0b066c59743fc61e3d049e8248c3e4608a306518799c14ae1e57067b875bc143e155f2cc698134195a168504749b5363b12724d054f8300c62ee0b0f0b6f82cac3e560cab0af18274c2fa60a330bc3822cc2f661e730619827ac3dd625e70b1b82bb4d8b2424d10255c936861a16372e2699e32849b0931240c9c242b89b3351059587cac195609d30be9828cc11661e7306198c5c4b8620ced318c5813611d20cad2ec6858dc2d0a638d35c687e94cf1b16df05878578cda1a3f36b5c6dce349b1a3f36b9c6c2c3c19da7888b1c6c2a7c15da1e1d270c576362d0a430d22c6536363dd609eb0bc38578c2dbd458d854f9e6369d624a08acc6c5e543d4a1dd53f4685b7aa31b0d09152e82ea42e917e8d8bca8759414ca16e30ab2858dc155e1787058787da413d60a850ecd82fec195a308522468cad4a91a0a9f05769b442a91b488d1fda8297a891b0c03054f8d91c14be488d860082dd43cda1d6d0ace87e8410115f0d8b2e87f8cecaa1d612686928343c7a093d0f918228c2ace1e570b1b82a7c861b16df0af18d0a4da1b27410bc35343617121fe30ff6830742f4e08670ecb85e5c16ee1fef04cf87c7c106e20311a14857ac3bd636971b23833ec19a21f9f055682dd43c594a0d8bca97bd43ace09f70f1b8255c2a3e155705b3823bc2f3e169f0517880c43c2234293ff292f44d3a21eeb0af582fac3fd60c510b2f8da5c62e209eb0ef585fac10360b75066887e3c17361d5b063d833ec2ff61e5b0efd820542e1a6f75139b856b4189a61f504b685a242b3a3b9eb0fac2e2413e217091c6857bd6d5ea0cd70ae78589c2d9e0cb704e78205c3f9e3e36b57ac3004171277750b4885e4410a21fc904638299c3d4e15a710188d91c62e20ba7055682dd4deea08fb067d827ac3bd617870b2395612deeb092d05a18a61aeeeb165d0ff19edd4147a4fe4bdbac30042cba45750a9a874d4114e17170ed782bbc3dde) (ReplayFast.packedGroup 6 0x1555062e8588c153a0ba90f618342418e6083304f982ce4531e1d38ad09c200410e61ef305848342416721d3905e08c3dab8271d890bd9858ac48f174138bf09df8c57020a733db18274c2f660af304c585e2c3f562fdf058482ce42aaa2181147b5df8e100263e30be982f4c10e61ef30584834243a7209b1187b58f8e3b12084b06358588c3c460b29290885552abc708010bca87db4c1c61ea5056f8b65c3cca0a650417832bc85c6091d15c0829cc2ce61e7304e98774c2fa60af30b4582f4c696e3c670a8c8560285c717150bb88e2dc1516168b04e98774c2f660af30bc58574c2aaa22351e33831142c1160e3b7319398c2f2a1fe3056f9958c2cba1fe304769b0e4193d7b6385398274c15e60b3936b0874e2a6c71fa505d282b7c146e646504175b58e146e64650417883fc664165638fea89cdc14b6155b04f58286c2f0e094730b1c2f8c3bc6156313cd8c69adcc776632731c33b4146d7663856f9598e7c6e7360b331c5e541a1e57c3051b8259498c625e7060d8286c2e0e0adf112b9b18e13da365aa631d8e8c3eda686326119618c15bd78639caf8eb02b0c7395f112b5a18e2f2a165d0ff194e8c15be08ed064f8e57cde46365b3fec85f5417360c5b1ccb827ac14360a470623940e2a74762c5056f58e8ed0465a232e11876242f2a0adf04f699194105e70a304c2856142e9e0b8f0af29aa8c112a296f0657826942aaa178b05258274c14660a8b0e958e1e44abd6aa397cf9188cae4677c3064f8a5bc6cb67fd906578216c134a0b15040d859143f8a0bdb050c859643d7170a3ad9195c8cef866f23064f5fc8e17363b2132915bc8e72be365b32919ff62ae471d8905e991c8e2fa61e73128456c8e72be296f1b2d832bc134a65233fec82624193e1d713be18957c4c2e15d2b291c59741736085b062d8e65c13d6081b050d8291c17b60c471b50856e4137259f10ef15588e180222610b2e5188e3b127d610b455688eb8460adf04f69c88ec8ca3f3f04178269452de0caeae11c2b7c13da62c4a611c9cdc3cb617eb06838895c15bd78238559824ac743d6823856f8895c1a0e17eb0f2d89cdc13da395eafe1c20042d421d74a7e1d0684180177c3b99882002af8742430f52821543b4a17a5056f832bc105e0ced3c6187584b3861d89048e85d243ce617d305e98c0928b8716ed34a294892b3871d890bca87d8c3fc2302505b08327c3da615d30f8185bb413a61dd334a28c09c1166162b0fd5833cc3c16522516f3831743c4608d90ac285d3c3f521ff905c79130e14f21630bc61dd90c3ec640c328619150c193d50c38f8185bb4fd4940c38bca9150c193e1f030b769a514604e6b0329128b79c2faa15850ba7906e4171e17872e588860413d616230ecf85b0ca62a0aad062f5150e2c3a4943062e8ec14f8a149438ec482ea43f525b5d055985f4c10e60b4b25d487822ec871d892921824742e920a7304e98dc3c463d4a438fb185bb47bcd5243862e8de7c2c554243848e833b4b8871d893dc18c0942dc21ed305e98274c2fa61533045985e2c2c561fab0f39831743c462b810fd4821a42c6215550abc85e343aa17b838ec49d60c2e920a730f398274c2fa608b30bd982f4cdb070931213e96d72eb071d8938c1831749cc2152b0ad4820cc2d665b5cb8c1c762417521fa921de5060e2c56092b04e985f4c3da60a732fd455a0e3b1208690ed493982f50739a1040056a0e76a21554b541d1bf42c454a8384f387c0c2aad528385b387c0c178d4283a98182e22f90717950f7b85594126d4c838f4c85a6458c154838b0e831dac907165d0ff187c8c114615e2b441c59743fc61f2304518297c16ea435cbf81c8a848df95f038b15826b413a61dcabb81d4c5477220c8cb381c7e942e1d470384dc8576413b2259ab581c949c2f294b038bc397264108d5303852d87aec57ed430385c485e542cba1fe30f918228c154615670f2b9b00c155d59038bf182c4c3ad6176b04e985f4c3f561f2b19a892d443c4646113f305580e1802165d0e9a85cd4183e152f0fb1879b417f6461d0bfd5080e3e3e1f5f0f818783ad80715e30bc3827ac14b61ebb0514826544db55803bb2c8288ad007165d051e858f414ce65fcb001c597417465e08bffec30042cba17e90ff485adc67ce1eb8b3fec2d2c181947fd84ed82f6c13d6081b05238211c6d421ee2b1fec7d0419221eeb04f582c6adbfb16c518f38578aebfb08432e588288acbfb08572962517f614ba0a23053e8788ad3fb370f0f4e527f6100a160b04e9987f615561fab05018588abdfb228704005bbf62fc60c5d058e88512adfb158f10e38753a8dfb17e30ea987a72b5fb1d89152e874a445a20872a97ecd96c7e6e0cad0ee391274fef96cfd84008762466a20b2b04e9822cc195a5b5d0498826443a527f7ca87ec5d9c3f4a63a0a07edc5f43dcd7f7d840087624a2fa162b0495854ac13a617d3041987b4c14e60b2b043985acc2e923351065696d74126215a90568856043ca209c138be9da142eae0ced0f045c5f66cb63f36a8bec76249b7a7bbd25de85d2414e6157304e9828cc11661fab0475832b412620c511b2d931f2a4fb1da50bd28333a84fb0801068482c243d425cc8a63ecfcdc143a0c010676858747f6a42f106078283c14462987055682dd42b061651248887c843e8216210b8689c9419997bbd9b2d8fcdc68521756a5dec32b453ee53bd8ec487ea4db7943bdadae834244e0a0ab2b6decded4b6b94dbd8ec4820e4100617fd19a882cac2e561f2b0455832ac13a61dd30be9820cc14661533045985e2c3f56094b0bd5879cc17e60ccb0b8585f2c18661749050e832b46cb634290600876242f2a165d0ff18d91c62e25c312dae824c4530e0cd10bd487ea413a20c510ea882d0c18ba1ec304608794c3e821fa10430833b4bdea17d7046b87d5c108a0ba50f4285554ceba09e52e6e514f62f2a08e936ae820e4100617fd06019ca44193e16a705d7833bc113e08770b8f85ebc3f6e0c9719a882cac2e561f2b0455832ac13a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x272b0bf15eaae10020a5d0f74827a42bd20be904e382b9c136e0bb70abb85ddc19ee15390b798774c11161ef73855922ae19da1d56b855c5e543aca08ed0fdb97dcc116e0ba50bd682eb41289572b840082974c65609e90af487adc12ee15392995d5dcc8d15632bbf15924ac181233410fb782474a7e5752b852d8796c13d617eb05cd82fac68521e88a495ccd04c456412b0fd2878da825759733ef95f8ae2f2a091d231587a943aca334131159f7ca8c57518b37e5827b46682622b3ef987e94f431622b8bf18284c3c2616d70fd295c2a98570c0105c485e54120e0d070b83877ac2fd60a1b0bad8796c18360a290fa08265470bd6fcbb46596f2c3bda1d770b3785fbc2abe4e8aade5d0f2c16ca15b704d7829bc3ade7c8aa1e5df7cc174a15a532e587fbcf696798d0f8f5972e1802165d0fe19f32c2e821fe9060c876dc3eee16f705ee820f4196e16b73da587d8c17e20aa50f5d826ec13d61deb0b4385e1c2c8e0c832ac25f32ea9967e8b0ed79ed2cf31a17aeaa65c59743c7a7b4b054f96024951168cb99a095d2c9e965f4b3f45875bc8e961636afa5c56dc8e960b56a7a5c2d948e961ed6aba5c29bc106e474b8fd29f7caf6970b890bca87f8c1812514b0ef687fb4103a086705bb829bc12be0b5f3ef9856943e5e1f6305f8855b417f6758b0bfd5452efc961d6f0aaf94fcafc970c010b2e9be2c3fd20c190ae3856dc3b6e1d770fbb9f7cc174a15a5065b85adc3ec60bf1055287aec137615bb04f5877ac14360b9b0bc38596c13f616470ffd89cdcab0a09890f068a0fadf170b890bca87f8c9d160b65057285b942e4e166f04b79f7cc2b4a1e2f0fb182fc49ee61ebb04dd9d62e13d61deb05cd85e1c2bd609071a148e6047ab60988a8c5c245c172e4ee93ef95fa2e9d1609af0bf792fca9d175ff306048cd04f91653f2a345c5f8c15e61ef304e985f4c12560c6b062e951743c457c8b8ec485f8c3eca0b270f378292414261e1336855e22e9e16342932328e6043c0e0d0704f585fac17361e5b3785c9cdc9f854f0b860d898dcd289570b852e8d45c2f16084b06258274c2fa608330595994043de60a6b31a885b72da170a5d3a0582e94159e5f7305d79602418ba460b0fd5831ac13a617d3061582cac16961e9d06068203414ea0cb50b6e5182e2c465c0b0aa582d2c13a617d3061582acc3d3a15cd2dae5702e505e7f0312605302e1056086cba05cd45c610a178b06258317413a608330b0e830ac14d667010f4e9ffce3e861622aff9ccd0497e616d70fd28d45c2f16084b04e985f4c3da65a12a5f9df7cc3f4a53f38f0e85874cbe64a88bef9cc21418ba17e321649640c82e63664b2f9c200414ba17e30b15878ac1256152b18428e6c413a61dd30be9820cc174a15a53e28823cc3b961d6b0ad9820ac3de60a6b0f2e826b4162616230f1182b0c117a0abd065e854e410da0cd90500821c2d1e71e0705238e604574150f38bca87f544e6e31db04f157dce7c6e6c51323253dce3ec60bf1065255dce15e61ef304e985f4c3ad6092b06359bbf42c455373852e824ac2a5617d3041982d2c14d654e8bab9c2974d26216dd0b1189d84165559738bf18c21418ba0b1d20349640c82e709d30ea98d302bce70a5d0bf18237419ba09230a918748c1646172304898344c12ce0c570b2b82bdc16de161f0eaf8237c12ba0b5d06098584cccc608393ba99df4cd7661f6d056f93eccef6609ed3bf1828da9f6757b33bd9c7e94b76557b3bdd9827b4bd660a36bdd9df44cb76709ed051b5aece816663b30f529facc5b2d63b38ec482b7cb1661fa5051b824742e920a730b398274c3ba6162b051597f4cd3fa0c5ca8d9c296c148e4d251bf35face123a5eb38400876242e920a730f399ed8c13a617d317ef85ecc15e6098b0bc587eac17a62181059c874e42aaa23d70ff285604188a1da10b04562ce663e0a730f398274c2fa60bd337e9502ce3b1217892c1982b7c886646330fd282e942b4a0a370417832bc3ec60bf1289987624bf260c5d044e87ea4153a5b5d062f822cc657e40d304e9989e42d12207f064f544ce4e6e165b0f2d97e4c3bd617eb062e85fec2bf6089d1df3518cefa260a372ac985f4c17a66593064f8e6041a0e17070bf58286c3cb60c1b139b8d0a47e7d44338f529f44c5b2d5833b0199398ad0671f952b308588ca4221e22b019c2b7c2f2a1d652fe9d598c97a56fd3845982bcca5a177d38eb09cf4c3eda0adf0676828dc5b2e4bd3b6289cd82e7a74f533ee993c4c2fc20a36bee9c2b7c3b1217e1051b8de943da615d305e99cb4c13a61dd30be982154147208b30b1587eac3c1617ab05f9831742c461e230fd482a743d861ff92261876e2e5a71d890f698574c13a61dd30b1585a2c18ba089d054e82ea418be255f065787d8c17e240d304088327ac1a732bf04c45034e73020b7504838b96c16d94f53ab918de92eea755e32dc987a943f4a0ba50ad282b7c146e082f06579754c3ac24f1329b15754edca61d8934a9858ac2a56214f04e9820cc448a7c50b4a9c3174123a2b810539859cc13a61dd31b878bc3adca71d8904f694d8cd28a339f1a148327cbf260c5d044e87ea4153a5b5d05f887d8c11660ab30f598274c2fa60a3305a5859ac101a1623063a82d0c86ba207f0ed199a642d115f938b15854ac760a09d304199f1443da60bab2b4956e4ea6260a3720499724c15be2d9704f69a64c193e55930be982f4ccb255593bc1187622cb271ef305a582ce4c1261d38b4c9d8a4c13a61ed3054582eacf5260c5d0a958ec1410667c512b49c5acc14d6280f15c75ea4e3b12089d054e82ea49402255f13c758a4e11661fab25188eefab9270adf16cb827b4fe2609d30f85858ac13561fab062e8788cdac6370f25005824eaf220800a049c7584be257f13919c87622be274f1316cb9dc4a9e2709ed056f5dc4e15be646504179c4443e1609ab0fd5883fc66421e22a989c7624e82617892e215f44e10021d892b419704c13a61ed305d59684c2fa61d8b0425824ac18d6) (ReplayFast.packedGroup 6 0xceb0f7987d4c3efa1d38b6a3c20043b121795052e859743fc66f8704518328c2ace1e570aee91b4412625b5d0568827442c461e23062885ea42ba21f4f0ac18297cc4761e852dc385eb4175a0b75372882af416720af30b798883c13a61dd3042287b4c111615810ea28230413ca7f87a61d827acec816f87a07d9141c990e6b872368908ecf2a25b87ba7d85f8ad70f0ced29c352e1e2f2a1d651f1b54e1e10020c010ec485e5414ba46d1049896d742c461e23062885ea415a209d10ac1878742f5a0bad37289e5443a7a0abd2c7d8235c16721e85057985bcc441e09d30ee9821143da6088b0ac087514118209e520a05321e18021d8905c485e5414ba08b1065882ac42d621dc90bc083104119246d12dae8588c3c4617a904e885f9cf8761e1d0bd682eb43d0a1d65372882af4167216f311078774c11161d4504f297dc4e75145078bca9f81cb6ba09d1067685f9cf8761e850eb298deafc0f52fb05ba85e5419da4a07211d96d743aca717b04e887a14184d4a078bca9881c13aa46fab103c20043b120a5d0b2e85f8ca1f64ddb055691b4412625b5d0b118788c18a20cd10ad485ea415a20b430ac1878742f5a0bad2c819b94412a61d3d055e82ce415e616f311078274c3ba608450f698242c1516088b0ac087514128a08c104f282e14ec820a2504f58596411f61e070643919042a5a39810a9e829b42bf946fb8bca82f543d0a4a7b046b82744b6b952fb8bca933ec3d0a5b5d0ae8827442a9d4cfba87d963eae9f7081305c987e4cd06621a10f11563eea4761e1d13b38c3ecb6b950fb8bca87594e2f540fb8b2e87f8c150616830f418260c14ce085704ee85c4c2b3e2f9d2dae82ab42ba2085eb1bddc5ec3d2e2c672dae82e6c10b615d104f58206c2b2e1e070b3d82dd4155a7f10b8bdc3004171255bb303d82dd494f6179104288569c8da20aad0b1182d0c125a43111242529ee2cba395f1cc08d96cffb20b9b042d8316c732e09eb040d8286c148e167b06238da84111a1de305de8951ac0f70b890bca85974f176683b1caf8e6046cb67fd905cd8316c13d60a1b052d8291c188e0a291b508778c2c2a1f5105b190b44e29155bb860082e242f2a165d0fe185e743faa16d505749a2ecf1760a29052d8796c12b6533b04f585fac10360cf5047a828ec18f61d7b057d8201c17d60d070abd87d042a7a39810f46876d4d9222a50bc5dc2e9c2ba25b5cb45dc300417120b75299d828a4172217910fc8821442b4e46d105568588c3c460b430ac1824b42df26e11047d54cee2cba0a5b0f2d827ac2fd60c7b0bc38341c7302088d05f182ef4634d593b85c485e543fc60ce5057287b948da209312dae8588c3c460c51066882744168615830b2787a142df26e190582548ee19da17d6b11dc33b42c6d423b867682b1af8770ced0fb3570ee18023f0105c4530ee18021eeb05fd87d043be21d6cbc1dc262418e23976b41dc7a7c153a5f731caf878747302590314b782a54198616230fd5831ac13a617d30f69875cc3c961f4b0f6587bcc5cce3f670aba881aadbb70ced0f1b5376e19da0bd6baeddbb6cbdb555db8bf1939ac50e20b3904e9824643f564b510b118788c4302084339ad57b6e19da1f56b76dc5e54beb6168f0bc78763cab3622010fe38323c3bce08ed0f479fd6c3eaa0bd5139b8596c12b61deb040d91b44b6ba1d3b061d8588c19a209d10bdc82d0c160a1f0ebfaddb96cc6b55f5b8bf1939ac50e20b3904e9824643f564b510b1188604faa2735bbf3082d4cbc01635b8b2e87f8c3f1e3e371caf8e6046cb67fd905cd8316c732e7d5104f58286cb2060a4706238794c6d425e5ba01c8778adcb717950eb28599418ca1f8f27359366c16721d390667824643c323a10b12dc30042cba17410bf487fa410320c190ae385b9c3b6e1f770b7b9816c833617950eb2827dac0b71d8928cd832dc174a731126cd82cdcab3617492dcd827ac8fd55b9b8a9d85e548da25b5d0b118334413a20b430f9b87a141a094d9b8b0c939ac1671559b8539855cc13a60a330fd5823ac2c4671ab0f115466e108a7e9b20cdc33b416ad7e9b860493a6c11da0876a74ddbc6c17e209f10b5b85694e6220b890bca87f8c13ee489b05148296c2ab609eb050d832ec128e7d512c818794c2b261da3050a85b1291371795060a829c4158a16bb0bf5878ecf7d56f1b84fb85e54ca361f550b6a82f544e6e0a5b0b2d827ac3bd64eb1051d826ec166e4f73047c85adc18a215a52e485946e2f2a491b060a829c456ee0ac4a48dd106c3b120b890ff18318c3ec615630b5b85694e62247eb04f58296c148e0a290ac9826a43b2617492c81859cc3ce61f150ee985f4c1766168b05859de428837179521f585adc2b4a731123f5827ac3df60bfb2235856b43ada1da3050a8fb9cc3d66dfca3f5c28ecf7d74eb12368824c4166e1e2306288560c585143eba14182a9413d609bb0add82e6c2f0e1deb050d8262413f616470ffd856b4a9d65584b0f5c7834131141eb8bca87d542daa4fb139d453bae2cba1fe30f038291c2a7a17a30ac956bae14b61e5b0aad827ac2fd60a1b0bc38341c128e74eab675c241c2c8e74eb9cc095612a9d71e0d0eb6593ae2f2a1f55139b8596c3cb61deb0bf5826ec11763d4ea075c5e542cba1fc335355bdae171217950ff187fb4103a08670bcb82ddc3fde095f05af87d7c106e17cf0f9787c7c3ec60bf10ab682fec2ff609eb0ef582e6c2f0e15eb04838d0a4d6b239810fea906e2bcd715811b4787eaa9cd70af30f798274c2fa60b2b0eb5831ac4ba16a6b8fea971aa94d70b890bca87f8c132a1595193b5f1ae19761ec4ae35c9cdc93f2165b0641877ac2dfa3f26a235c2e24a3661fe2ac35c59749ee609bb0add877ac143609fb048387fec152215ad0a9e87bd43ad967ab860085e547dce50f304c498444f35609eb0bc38278c11aa17d51b5096ea43c8e16a50bf5821844d1d79ab860087bac850608610fa05c6ae14ba17e3057992d4416720abd23558204c16a61d533d509b9428d57))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c30b9087a343d5a1f4d0bda5a83ee9ee16d70fb485a149fee0acf0bd28d45cd81f178b04e987b4c19da3025343b5103e142a15990b62878941069480f8bca87f8c8ffa1da30ac985654106a0b45045253fde8b861f6ebbfbc22f43c4557f78600859742cb209d90aec82b643e82153d0527874f43b321db53ebb8274c2f161fab1a8b85e943ede0acf05d1821f42b061e2328fbd17f4794d61f78adc8b79c13724577050c8293c2cb209d90aec82b3c110a24a10bd28d45c111e178b0fc58274c3ba67d77060585e0c16f174f7939b903daa9ef0c010b2e8296c3cb609eb0bf58276c17d60d072381856e281ef165d3abb87bac17d60c1b04f585fac143609db0bc38791c2e0e09b90aec854f43ede15ed11885f5de14ba0b2b19d0890842db975778fb7857b4caef339f27e1515de2cba15b904dc880e42b3215d91f90545de2f721e04b0bbc20042f2a09850ac28293c111e09312dae999de2ca216d10ac05e9de13b647fd04f593baa94ef1da504d285b5c3ede0acf0f88857b4c8c96c778bca82974130a158505278223c118617830b6e5a1de2f4a17b11a8b82c244e0a084aa03bd3c2c7e6e203925818276c604e09eb0eb185d8c9dd668f2addbccd04123a1e1d31db98464a50963b7852e9602418ba5fe91b325b6dea31a1d88a6dbc20e4eb6f1d890bf195cac3eda52b705a482d94164e09170f5b856dc135e0a6f0f37875bc14261e13311595c2c3d4a0ba50fb782b3cbee608ed05d754adef556334105c485e543fc6091d39eb87fb4103a0c1d04c98219c2f2e0b770ff78257c16be0ced041b9bcdc3aca1f5eb79bc7624a86e17cf05d29366cab3617490b0e8267c11da1f1f0faf938dc3e5e17153ea89640c2d3a74270b119e54416860cc30fcf82ab416ea162d047d833ec13d61deb063d8241cfe214e378bca82fc43ec6156d05fd85fec3ff609eb0ef58286c173615eb0f9d856ec6852178527b987d541311543784229af5c3b1215a52aed9566c2e9217150b0e9f54410020a5d110782ce43a720b590eac9a944157a0b192f358788ad7af08ed06769bdaae7af625b345387a9410aa1fa505d2856942c3a7ad6baebc5a94abaf1ff10fa05975e2cba1fc305f887d8c2d4a50f30ef185bf417460c82a0ebc7d8c9ee61ebb04dd827ac3bd6178704838e6043bc57ad7a75894b5ab5af4f73139d8ed8295af09eb0ead87aa2a5af1d8925ab85d2414e616730f39855cc13a61dd30be9828cc2a6608b3057987eac3e661f2b04758588c587a4f56afabc29747b2a17e2a7abc2004b6ba09310ea8828042b8217d10bfc854e296af0b890ff1826a43f3a5657057285b941a2e1daf0bb7878bc3dae08ef2c539d29c18de0bf10fb193dcc16ea09bb0add877ac143609fb0ffd8a0faacaf0c0105c49c15c168208b1065882ac42d621dc9042b8795c2f020c4104648555c3ece0a1720f585a2411da0b9b19cf91144152d7057a0b39d29c11da6aa724738588c3c460b430ac1828743c3a5e172dae824c419a20ad106289f65ceb2e48c105775f65e18020b890428907043d4d75978bca859743fc66a97234b87c8c1146178f0b6f87d3c155e0c2f28798205417e21e9536208ee7c3c2230e6a34bd03ec982e45670fc75aa5e100217950f4782a7c113e1d2f0b4f8573c129e0b1f2f8887d8c102a1e9505f88cafc962e09d30a9982bcc13561d510521823042b821d3d0a9c919042cb209eb0b5285a1c81d65ba8a58bc200414ba17e30f6982cac3ad615810589823042e8616dd0e9e9190413d60b1b051d85a1c13f240eb3620989e42e8a586aaf0bc200414ba17e30459832cc156609d30ee985f4c3ae608f30eb5856ac3de60b13052185d0c157a6ee6a60bc5e548ace48910b2f828bc102a0a5d0bf19aa9c119e0b7505f89239c2c461e2305c982874dbce09d3045982bcc13565b5d3b738290c15a215d30f2e82af43ba638f70a9c5b79e10020a5d0bf187b4c3ae608f30595875ac162617430b6e82af4edce0ab30be987bccddcf15392f9083362edcf08012dae824c419a20ad106288560411825ce736208ee7c3c220bd91b885739e2f2a273705748596cea565c3b0ef58222417b2151b0ab05239e10020a5d0bf187eac10d60c6b0b358274c3ba617d30519823cc3ad60ceb0e9987bcc3d665b5d04988787415a21d510589857042a720cd905be87df43ea54567afb982f3c199e1f6305ba92e1c17e264eb253d5059e2f2a0c370b1b8575c158e0bd7056b8335c3c6e1f57040a9e29c9e16426705569d29c2fad42678400829742fc653a70f1187eac10d60c6b0b358274c3ba617d30519823cc3ad60ceb0e9987bcc3d665b5d049882b4413a21d510ae0854e419b20b7d0fbe87d4c7c6153a7860082e242f2a15830fb196bac14521f5135538235c3d0a1e95050e95a9c9d4e1f410ada82e64199a09f90fbd8286c12754ea78ff882f642d4956a78f5d826ec13d61deb0bc39b3aad54f09d12dae822cca54f09d30539857cc2c161d6b0edc8b0ea994f219b05ad5d29e2ba25b5d0459894846c7978a784768775ab14f08ed0bd75a29e3b1273112aed9566c2e9209a93aed9609c2c3a0ced2dc38200418020a5d2c8182a5411da17ad05d68775c3d4e0a9f054b8227c15de169f2368824c4b6ba0ad104e88588c3c460c510ae897c44dca21583055e82c7c3a7a0b39057985bcc441e09d30ee9821143da6088b0ac087514118209e53b20827ac3dd6397723205d09e18d647470be987464fc0178278ba18588ab04f09f523e3968c48da209312dae8588c3c460c5106688574416861583050e923028f8f593b33a3968c410020c010ec485e5414ba17e32368824c4b6ba0ad104e88588c3c460c510668856a42f5215d136ed8560c2aae165f046782d9cb70e17ad05d682dd43d0a590337289e54412a61d3d055e82ce415e616f311078274c3ba608450f698242c1516088b0ac0825143a8a08c105c282794ec820a2504f585964de8f1eeb048d87d043be21560b3a3d68c4da8d4747852e87eac18d64f2104e985f4c2e86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d10f588233c3d2a0ad904c2932fc7e6e1f4116f3856d413323b410aed532fe2bd60beb0ef585fac3a76083b28bb562fe180217950b2e87f8cfa7e1e3d0f918228c15460c930557830bc2dda6483218185e1c182a3fb504f59b7f4a83e1eeb04cc9575afa7f4d3f0ff785bb4ac054d3fa54482e243fc67a3f060e9f8646f6a3fb50b0e8288cb6ba09310fcf8267c2b060cd1062882dd4155a1e2d3b6087d32f47f5c3f2def9c8fc947f16ed297e5c8fe10020a5d0af4877a43e024f6cae1fc20042f2a0a5d04c2920fc2bd21de90eae87d7493fa1736a41fc20043b1253bd0ba4829cc13a637b51fda8bf142c3a48df2dae824c4ccee2986adefc7624b9be45c3045b94ef42dda1f630ba48c09c14e609b904e99f8642bb20a230ac1820043b121fe3045999dbcb6ba0931048e85e342e923fb517e28a61c463e16510f29856043e4216d1246f9cebc6d421593366f9737e8b86527cb66fdd37c9486084eba6fc5e543b460a1522bb8594c2bb61deb0ea35237e2f2a17d504c28313c2a9e16ed0fb182dd4e55a1de2bbafda67cf33e1fb7057782a7c3e3e169f0ae7874bc95121795052e87d8cc8be465f22bb8b79c2b0a094f0f47972c4ebfa3171051182cf42dba097d372f8274c123a3664b72fc22ccb6ba09310b68829e49ed9465f852e8597413b647fd04f582e8c3c0e7e1911da854f4144609d3063e82cf415560a02b22fc200418021795052e9f8646f6a3fb517e288ed42c3a091d051196d74126209d329de82cf4530e709d2ae885944463e0c7d0ac08794c3e4216d13d3b8253c15b20985055c82664c7f9459fbf0c8588af33f4a8905fe9ffbad33f4a1d06775267e14ba162b0495854ac13a617d3041987b4c14e6087305a585aac2d660a6b0b118288c167a429f0bae9bfbc1405429f852e9327c3eba7fef05015327e10021d89344e96d741262571d0ba45627e153a2508b44fde7bcd63e741f284fc20043b120a5d0af4877a43e0216853ac1824742e920a7304e9858ac9ed96b1f84008297415ba0d01044085a14eb060a230ec49b87c18ba5afd1a0085d2413a6167323b7822cc3ba63fb50498828ac3d3a157937b75b87e2c567fed16db5d87e3cca15f720c188ed42f6209d30bd982c22943f781f362c9e07c16561f2b04e985f4c2f661e7336db5d07e2d0a796eaa0fc5e54161e156534415e07e10720a8519a89d6da903f0c0d040685f0417421580a00fc2a148bdd7fef8b429cfb2bfdf16850b115bfbe10020a5d051a858d42fe967ef8f2d89bec2fd60d071d605afbeb72265eea5f7c7c0c80ed73efa6288895aa7df09db05f58341c75823eb6aef7c76246d2e37a50fd4957be48920930b2f7c22b48bdf0c0326db5e7be3f560c6b05358274c2fa608330539821cc2a566db7062e5bbbe18065b9132c95dbbe137256230adc59bbe2c56418304e987b4c44696aef8539879cc13a617d30bd982f4c446a0b08ae77d8b14de456cefbbe196d7299df09eb0f038895aa9df4a7b0fea94cec4e6d78ef866087542b1df08010ec48297415021e9104c885b74fba21630afb7c2e1412896f6f8bf18204c2ea65a831b3259dbe6c3e1d88a3b7c29cc13a615330459824c42c3a1d50a9b7c762416561f2b04e985f4c1166178b0f3996d742aaa17a90ba45e5beb5fa7b82acb7c76242a3a1d1d38b7df9842d3a1748b0b7c32b4fcdd416f911a9684afcdf08e91a8b9d6dce222178abb37ceb045e423f36b337c274c2a965c0abd37c5974a9ee6a0f05d7822b4b19e165904ec8576415b20a4f04429cebcf75e16d70fb4987dc3ede09db05ed827ac10361e070423854f43a7a7d7704e985e2c6a2e17a5326782b3af75f273704749cb3cfb5e1f6eb9d7c30042cba0a4715cd8791afb5f17950b2e87f8c6d426fcf24579dabc2b7209db0eed827ac2fd61e070bdd854f4106a15950e928564c2b4647fcbb57c5e542cba24a1215787664a45e153d0a928781c106a09eb0edd50abe180217950b2e87d043dd609eb046d876ec2f0e0a59041a85ef4d75148af860085e543aaa4b2f0fa087bac450209eb12508236c14b21d3d3ebb8274c2f164fcf1a8b52cbe171217950b2e978bc2e4a1ef1051482454d25e1d990a9e8781c13d615870bc388b6ad25f165d0adc8276c8d9e47fd04f582ef453355e2f8ff1948bc2b7209db04f585cec3d7617850652907a419c60a532617548be1802165d0ecc854842a7a3c210544530be1802165d0adc8276c2bb60bdb04f5877ac10361e0704438216c2a7a087d0e9082a22df9f301132bb53f3e1712165d0b0e87ebceb9e1eeb1140827ac3b3217bd0f4d82e6c2f0e1ee30b9282a2419521570bae7c30043fc631610fa0856e4176a09db0aed827ac3bd6173b0f5d8221c2f0a46cf0652907a419c60a53043e51b3e171217250f8487bc4a99e7998b967c59749606457704ed827ac3c0e0a470a9e9933c3edd54cf8b54828a2c99f36a105d187d8c3dc558cf8bca859743fc609b904ed8576c3bb60bdb04f5877ac2fd6081b0f7587f6c2e761ebb04bd8781c148e0b470b0d82d6c2c760abb043d82dec3d0e1d470bdd85bec10b608473b47823a42d0a564f0fb78da84901e1d630bb18564c2a7a4eeb22075593e159e178522c785b5c9f861f6f060082e242f2a1fe31b509013c516e0aa523fe875542b2a09950f84857c42b260a290fa08314c3d520b512ec75013e171217950b2e87f8c3ac6176306718564c2a7a6d8f0eaa82c94132a0a89051482aa42ca616432ec7c58743f5d6d8f85c485e54106a1f25048a95a628b1f0aed0ff085e946a2e178b04258312c13a617d3041987b4c10e616b336c15da3e2f2a1d690fea87d542daa27370b6b85a1415da1fe10fb79123c159e17850bd287c946a2e1d711b828212a891f4b0f054c87d8c1712165d0ff18778c2d4a47fd053482e8c3b460a290a9e8564c2e520c6d0669823e42b861fb8a587c30041712165d0ff187f0c2f3a1f630ef1822942d4a47fd0fa2829a4174608c50ed1828a42a7a15930ea187ca42e521ff106368334c3e82) (ReplayFast.packedGroup 6 0x158905cd85e6c3f3609eb0ef585fac3dd60a5b0b9d825ec148e0b5b0b1d82aec16f60c070ec385eec6d429321058f87a35ee42c0a16850c75543c2a161526928893b81430b890bca820d59e420a290eca8253d5e431dd1173d73c863ea20a1d0f547dc8618020b890bca8597413e21df105f8828a43e821f850b0a87d443d526c91294885c742a7a086305b18fb9b26430b890bca87f8c6f4a1ed305e9830cc13a617d3051987eac2ed60cab0f118588cbeae094f7490827c4145216150fa887aa4106a171d17dd7a486171217956890820d502421d95181574486171217950eaa85854cda2224ec090c2e242f2a1fe3041a87654172a0a29362085c742b25f621852e85f8c2c56152b04e9820cc16561d6b05358788ca4621622cd10c5e5412ca1585591089cdc661e169ed910c5a7c661e9221ac319fc8c131215894110c3004171209f10ef88d96c48bdec218476ab0862c3acc21e210858acb012b42184e987b4cef8594218fa885d442ae1a421841cabf0388430a5d062e87874123a63b71b328274c2a9609ab0fd58788c2c460a43217887974197a0b6b05fa8774c2d9a094b2fe167f0618028bc10b2e6bf06eb6e08ed35f787b4c17a6930104e985f4c2c567518e3e0cd96cffb187c1afab8588bf783162b0a958274c10660b2b0eb5829ac58798bc18ade8548418b1b3c18efe914f3a7836e6119a864f062cb215fcf1e0c27c4b875a3c1853588144457583c18f6982cac66a29dc0eee0c7db4b76d9dc1911a9d6dbdb8317e30f6982f4c13a617d30fd585dadc08195c18edb9fff3cb8309993aeb697062a7a159304e195343f383fec105f78757c3a9e1e1d42c085f8c3ce615730be9828cc17a608eb181282c4c1586e100ff60c29742fc69d41046e8257416ba161305c785d3cbce6eac10539879cc13a617d3045982f4c604a202f33b788c7bd5838981062e82874113abcc104e9822cc2f660aab050187f84cede5723264f6f3063da6160b18129d07c10aa0a550bd28769415be082f0657ba304140616ab0f5585f4c10660ab306399327bd18308010ec482e243fc6091d0ba4826a413a20ba90fb19b3bc19660ab30ee985f4c3ee60c0b043982d2c3c121eb105d887eb42b0208990bfa85e842c0a0b43041187de418a2e34104f58756c2f0e24510f71828a43b464a98f1a0c2e2414b654d105148768c48a24ca70f7167507008291411f4d82a3daa8285817d2085f8baa8317e342a0829cc13a61fab3f48615062fc60b930f1187eac18d6166b04e985f4c14661ed3043987acdfd019141cf2093ac46fa2302542c087b4c108609d31e506790610020a5d0bf1828d4126a0d010aae85d743c9ea04104fab2905e482fa418539855cc13a60a330fd5823adc081ca4184219f8643c45f241d42083175888217a5103a8762411661773040587f2c3cd661fd044c8268da8821d29374c877e42c61d4418ec485d24cede0a090436711063b12910104e9822cc3f5687815bc08788b508317e30b15854ac13a608330eb5829adc083cc8105896810619de1fe134cf6010614badd810aae85d755f021fe1250e6be074f02092b0be985aac1405b7818abc82f942c6209d10ba469e0614062075055561e063b1217e3045985e2c2aaa08690ba985d2416261d2905b5858c43ba61dd1051593e4387031d470b298564bfb030c8d1393831ebbb03c5810539879cc2ae609d30be9828cc2c560bd304758c09485e2e100e2c0c78750b031d890bf1a260418babe8105898ddcc3f522508c4c0c58ac1256152b04e985f4c10661ed3043985acdfd033025264f6fa0775021d88ef40c76242fc6741f181287b4c17a609d30be985e2c2c561e730bb583175b5020b135d40c5a744a11da818ec485f8c163a6dd0d540c200414ba098104f4877a417d209c7067b87c043aba1f5d7b80bb20414061fe13ff77b2076e02eb017a4073206110a0ac30b117d2062fc61fb72ff7b020416261d936980874dc3dee7c830b768d96c7e6e908122e185a8c116e17a50ef28591321031ef73e4185bb456adc081856185cdc3dee7c830b768d96c7e6e091d1e3b88f9c156df7018efea6c036e0317950bf187c14130a15850b118788c2e6e1d3704218ed6b3603b6017580c5a143fc25b5d0b1182034139a1d74e980c3214a93193018ec4829742fc61ed30ae982f4c13a61dd30be98552c2c5609ab0fd58252c3ce6176b062e8308c17260b130b4e832742e921d1d052187974197ac901afe182fd312030801052e828d42c6a0bf4c880d0b2480d1e101b44f87a942caa08550fd285e943b4a499f062e82874113a96010efe9167b6c031ef70f8187edb2c03165d0ff1b4804187a0a3d0b1e85a4c14ce08570bbb8207cf33e7e190b0e94b142c45d201ec0082fdc2a6e0937058787fdc13ce0bc70bfb8783c2e1e15f73ccf8203c2dda7e191fda858742c460a0f060794bf5f0030b7505569dc0bb0030c010b2e9effc2e821ee90bf487fa42dce1db70bdb82ddc2dee16b704fb9e67c123a1f63043b85bb4604e0ab9241f92a22f7ff0c0105c493bfc3c82154105c88214410520ca70ab382d9c124e1f633ccf87a9c2dda7e191fda8587414460ba70ad38560c16ea0aad18ad8a0943e994eff85c487f8cf2fe0c29067282b942dca0d170ad7876bc2ede08ef0f1785b3cf33e0a5d0b2e85ebc3ec616ed3ebf82e8cfc323fb511da858742c460a2306378274c10de0b3d05ba82aac155a0a0318ad831f413d6153d063d85c1c191a0a1b060d8fcdafaff6dfd0af185e1c13d61eeb0f5d8781cac4608a4bcbfc3004171217953a3f82d0411620cb1055885ac42f921f170f2b8555c142e08173ccf82a5c2dda1f632b53855b4154a0ca505fd857643aaa09eb30019f1aae8ff0a5d3baf827d490fe155d0bae881d4c3f9487f8400830043b121795052e82474b17e1ef70a8f85abc145e4a8929de85d2414e61e7304e985f4cfc3237b517e2858743c3a164b0fe5879ac17960a232dae824c4530e179f04d682cf419a20c510b28821e4134615810f5a821b43e42))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ed37f79dcb413adfed1860085974ca4692210ac48262414b6165b18d3877c413d61deb0f6e87d0413b61edb7d68c54845ca1bad18bf1829cc2ae609d3051985e2c11d62dd70f8a82c4ba5a3c4d10ec464b462fc608ed18bb87cacd8b217d3064e8a0cbb9a31d890bf198dc43c4616236c688210c19860b130eb58274c2c56c4d1ac4f8317309a3161905227e34618ba1e1d159b763463c46084311737a346108617e50bbc72346162a2dd6c468c7d8c17e209890ab68cd1c1735e0d186008781c2e0e09eb050d831ec18363cb10f867bd462e92af518ec4829742fc69351054e87eac3c3a09d3159d8792c3e961ecb0eb5833ac2f52168d05898330c3ea61dcd0bbe97bf3a6a3783b0ac464d463c4617830f118588c10860cc30fa19f983baa30b7572a887c33daa30c010f7582fec570a1f40faa8c7a6c173615710ac4655462c3a086ef2a8c2e2418f6167b04f58206c14b6085b133666546c2c61fe2f4a8cb49c17c5a951c8a885e5392a30a5d0bf185b74fcc2417305956454612ca7862f0a8c77c5c781a1518676b494382a31ed305e9830cc13a617d30519ace43dca31e075728c5f6d9ca30c010b2e826e4990615b8eb28c57452ca315330459b26434ca31ed305e9830cc13a617d3051987eac2ed60cab6528c788d4dc21622f928c5e2c420a0c4ae928c5875edc19251a94187a9bc4a3162b1ebba260384a31fab4428609462c561e2b0495854ac13a61dd30be9820cc14e60a8b0f25875ac1816088b05a585aac2d660a6b55406e1463f52c990ec28c29754f221d5d64286a146661ebf90e428d8dc510a31e230b11b01442fc608130ea99f14418b9c0518bf182e4cbda1ff91939bafe4613da9220efc8c76242e9209d164c86be462bda788ae7c8c28ec2c7609eb0ef58781c2bb622570adc69e46c6e2b1910b1161e4619f22c29040aa5083b723165d0ff185a0c3d0609830b89a7643e72360250bca6ce463f56176b06558b0f3c72309db05ed827ac10361eeb052d8216cde159d918acf9384410bdad918400858c4126208a10be86d6463b12174964c894c6415a21f594cc885554144a5f6f0ff26664614aa899178c8855139323d4910400626463b0a2316f8c8c26941709b1918ec485f8c3c3a091d734890bc41626162b0a958754c16a609d3041997c0c3da60a730eb985acdc922e890f348c20043b121d6b04758274c146615330459858ac2ae60c5d2544af2442e92e8910fd482b0456a1a2918fd5829ac13a608333ab86f24618ba091d1b32826b413a60bcb0fd585f4cea321622ea48c58c4f1de1e30f248c5d24a6320c690568be246100215810560827041261e891fff08274c3ad61e1d5a08829ac10664d70c848c20043b1217950e9882cc42e621f310fcb8295c3c0217010fc4821242bce83110bb387da42c3a09577ff08274c3c3a1d6b5a08831ac2fa60873048487a943f4a1da50bd287b9c182e1fe70ac292fbb06230c095088879542c3affe104e9878742e661d6b5a08821ac18d60a6b0b358774c2fa608330519874cc1266152b0f598754418ba2b370b18824c42fa20a11051c95ea342230a5d0bf1823a42c3affe104e985ccc2be60b2b0eb5876e43c3a0b135a08821ac18d60a6b0b358774c2fa608330519874cc1116158b04998312c2a561eb30ea8831742c620931159b85d4c2fa20a110aaa95ea466221fe5061c85b743d460944da08c29743c4616232178878acf8a21dd3065e822f49815d811840087625fdc21d31059887cc43f2e0a570f0087e24192e15e70476823a56fc1ffe18f0ea57837fc30a5d066185d0c2dba5fc3065a82fd31fc316237bf0cb0f48df9b7e1d4f085d9c2c3aa3e10f73bef8410225808fdf0c78752bc209d30eb590bc42c46086b0b358774c14661d330f598754465a1a3e18bca8561412cad5e112f387bac183609eb050d85e1c2e0e0957112b8c29babc3b9e104ab6578614ba1fcb04d587eac3c4699e105216e786661e2737491066786117a0cbd04366a7863fc21e090bd9821cc18e609d30be9820cc16560c6b0ba58f503fdc3e6e10b0ebbb83bdc317d305e99bbbbddc308e94b708775c19daf6e197e282474604a5be8cb70c23b59841e6e18474aeb834dc30a5d291885f8b0dc30b9b26779fc8b75c317954e70875849b6efce1044f82a7c101e096512f38306c143617070b4f8895cf509fce1847685874b012c420ce70eb385d8421e8ed670c5e55d842089f054fa6884101e75b70b4f8759521c25f111bd287b4c17a60c3304e985f4c14661fab0bb5832ada1c387c10f11643863b1217950b0e8747dc8c21fd50faa82ba44e6e0ce9052d8596c3cb637a50bb0827ac3bd617eb0f698574c17a61fd3061987a6c17361d7b0b438561c2f0e1d3b04dd85fec17d615fb06838274c3ba617d30419828cc2b5a08b3057987eac3e66168b0bb585c2c19561e230b118b0f4beae158305a182c7c129eba610f44ad984f9a278d10628a50842dea08310b1882114cbae1d6d0b8285f442f521d850e978318c2cb215a90b126d9861802165d0a9087d042ae216f50bcc8951c3ad9ba618600859743fc61df105f89e344b8761d2f050c82e643f3209210590856941272153d18d38596416c60afd0b828278c3cda0c2d05168218c18a60b4cf230c30042f2a165d0ff18e57d8542c5a104f8877c4773eeba1052d8796c12b6155b04f585fac10360a1b0f4d828ec3b7615870bc382fac187609474a1087d046d4215216dd0878542b2615630ef18278c3d7a0862edd0c5e556b421fe2f5d0c3004171217950ff1a0884145216150fa8831c43e821eeb05f5827ac2fd608db051d876ec10761e474fe08da856b4308f904fc820d43f72154317dd716861712179504c482e6c2f361f9b04f5877ac2fd60a5b05238336c2c7617bb1b50a4a84106a0d154d50828a43ea20c7105388573c174a37a50f6982f4c13a617d304d587eacbe021e2305218560c3a7a6640cd50c2e242f2a09690eca899dc129e1d9376e08de9325430b890bcab42843fc5c2a185c485e543fc6) (ReplayFast.packedGroup 6 0xa650fb1823a414baa7090aaa827b417e209e56c088cafc2bca1fe74cc48262513121d61044c8203411fa1d38ccc4c7f8ca1e627370ed1889db131309890b44984443ac20a71059c930accf561ee7112b9800b7d130c5d062a87d4b3d1317e30b11bea24fcc20b130eb582dac13a61dd30b15828ad1e1208e9062e7ea262e8608e93ab976a2614ba17e30aa582d2c13a617d30595875ac18d616dd3c1382c4b45130a5d0f2e832d43c3ab4890ea582d2c3ba617d30415831acefee086cda44c5f8c17ea0c0d44448788c2c4639db0bc1bff8413a61e4b0595875ad7fc20b12c444c5f8c3f560a6b04e9820cc3c960b2b0eb5833ac2a560b135ff0bdc25f1a21d74d784c7e4c2fc5cf09853a87a731e131f43237e7dc2618aa085d0fa975c2612a6157d3f3079c26903e0800d384c20043b121d310598824242ecddb09852d8796ccfde09eb0bf594fbc3e1df3098f7687c45f212e39116f378c26100216c10660875e30613178b04259c0241895dd098ff18591d8701ed09847d833ec13d61deb05cd8596c4e6e0988ca84c7c44155a1eed05babf605f213a9511d608ca844e6d99098fd5bff842c469351217882dac3ba60a2b237e644278ae20c5cf084c75d417e9a1098b2e830f413badb90ff04c75ac11d609d30519858ac2ae6d2d0e704c5a1590118e09860085974186a15350e9a82cd4114e171705db8307c3c3e1ddd0b42ba8262a3e17950eb2827b560121d69139b8296c195a09eb063dad025e8121eef5328b0dc518120aef6604c7c0c11198c09bbe195b23e813098d42046d0263bfa088d057799b3462ee34113be1610277012c80905776e026111a1f0323a8b0dc582a215eee404e5b849d62f0099b969df0b60130cad74f8877f411d2d3f10af7858743dde9ff1496882bbb3fe30b890ff18223418f60a7b0b3db954413d61deb040d8291cf0aa0b7b0ec38216c108e36a10ac48ef7417c60aa904318214c1199d3f185c4858743ddef5f1057782234155a0a7b72a88f9d43bd608a9055482dec1699f5f18ec482ff462ee1ffd059587cac13a617d30b15879cc11da8171062e7a7c62c3a1eef047482e254de2162b0a958a415f78209d30419a9e442bde1ed30535823b43c460aef0ac182ab5a1e2c3716ea882aa43e063e74d378c78742fc694f10589875ac2ed608eb04e985f4c14661533045987eac17a615730f118560c3b120a1d048e85d2599e20aef04769df0cc76dccf1e87882ab42bde93510ae8b264329e317e370788274c3f561e230b118560c19861d530af78317411da0a1d057782ab5a1e31f0d139287533c1e31d89052e829cc3c961f4b0f6582cac3ad60ceb0b46bedc415de9b710af78327419865efd0ee6824742efa36d2fdb8c23b58842637112e866dc6155a1f0d6ea8829ec2cf61deb040d82dec10b63bdd050e82d3386e31ff741b8cde94eb6dfd7184ce8558c3cd9dd718ff38579509a1ed718bd9821cc13a617d30595875ac18d6ca50cab8c30ac16561d6b7bf0715c63b120c494f38822cc3d6609d30519830ac1656166b1b1e9aa0b62e317953c68833a417325c3ad0b8c762570a21748c0b8c24743c3a716edf38c788cd8ee1622cf38c20043b121e9104c8858c31ce31d890bf1823942c2e8270cb38c76242e9234010ab98274c1466162b047590bc334e30c010ac48f9d41736085b0ada827ac103692718f75859ec3e821f750646609c6f4de1df6fe38d65bc18b9bc718f0e8247416260a950ba46b1c62bb215fce638cde949b6d8c71f3708775be8e317e30b0cb9cc45bae0bb90f8ab4c04162584718b8a8b75bf0e30c010b2e85fa43fd20819060c8339c2b6e17b70ebb82bdd6f621f6d57d8857b410ee08ad6258879544062dee10f396bec616ae1f69559885bb410edb7b18bcab9ec43aca9db0f3d8c5e557b621d690b6a82f54195aa15126db82d5c6f4a27370f698dcb414b609d3059b827ac3f560a3b0f118560c19f1bdb1fc58b36c53b630b570fb4832b542a1cdb1cb58bdac42f2a08e90656936dc6f4a1ed305e9830cc6e5a09d30be9828cc166e1fab0bb5832ac2c461e2305a18560cbeaea6e10f9b829dc3d0a09050a9d827ac3d360b9b051da1e442b11f6b18eb0823a4195a75b6cb58c5e541a2a1d550baa823a4195a75b71bd287b4c17a60c331b968274c2fa60a33059b854cc11661fab0bb597c04195616230f11bb70416861583537087cdc19f2091d051db264413d60cd1114d712c6115ad73152107e2c63caa1fa50ad282d5c2d6e179506569d6dc3ac208111bd2821dc3da60bd306198274c2fa60a330fd585dac195616230f1197d5cb5ae1e950f9b75cc6115a372d35f779cc6162a1e59166871cc63ac260ccc398ccd443f4a4a1f0655890444469eb31c7f083173566308ad06089007b16631d89043482a54112a17a9062e858ac2a5609d3041987b2c17560a6b05e68fe7b5a6332370bf1734c758621f694518b18c42d0a1d890bf1a68c5b8624623651883174726a161d048e82275e46209ef0b7785d2416ea0aad0f3988c7c191afd810be99bdbc2aa61753063d875c4161615e504f58761462b60825049787d8c123dc6318b42a68c594620a036d18c5f84eb059a3185559bea42d55aa3184a98288b94631fa50501628c62dda091ef918c76242fc6393511da85874123a09d30ba48a61c3aa6231eee18c58ac13a6091d1a006b0c613aea8316418630c62cba1fe363e0929ec17360c5b1ccb823d413d60a1b0a9e8291c188e15a3177d6a0c67b2e1794e418c247c2f2a15ed5818f7f443faa2737052d8556c13d60a1b0bc38251d32a1dfd18b2e9b0e43fc5efd18bca827d41806091f0bfb8559411d208ed45e885a15e7a20a8f0ac289bed4082ff9104eb7af463fc6302774a88f69b17a3168568e87cf47a3a285d11b2d85e5411dad9d104eb99194c58a1ecf1caf8a5bc125efed104c28793c162a2dd70bc58292c13a60a330e958f6d30ba31f6d04f68275db3a3c9d111da8274c2a96b1d0e4e8c24ac2fa60b4b58e8c7f84dfddd1d18eb0acf043eda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81198ec48b8d42fc5be198ec4858ac2a5609d30419829cc2d6617490ae88b61bac33165d063d859ec3cf609eb040d8286c3b361efb05fd8781c148e08470bed856b46d420be30adc826e4ea4a60c4e10cc77f43e06766f680ca2063b8330a730f39855cc13a617d3051987eac3e5608eb6528650661002d81904e9822cc1016163171848f143b0330b2b0eb58c8b44ba23e217184620663c6e09570fb4a8543a0330c092942be423c0331d890bf182d942eca1f65047282c9c2c2e1eb70adb87abc3cde156f0eb7832b575d2dbe90efebefa43e061f6efdf4c2ebc11dacb68edf4e0fa4175e1f6f0476b2da417fa31770595832ac13a60a330459830cd85d183e98bca827d5ddd20bd50bea85d54130a158505278223c11d29ae90aaa929dc2c5e1f6f060085bb46cb61f6319cf8fcdc604e1de33581b1f042f0e1f870b6b827ac3bd617a50f5d8221c159e57f772e087ae3ddd31f6f0b768d96c7e6e45c3473882b3c2c5e4a772e7785b5c3ed26c0f0aaa6eba62f2a15650fb766ba62f161f8b06258274c3ba6083305958302c14d6be712acc8ce8385d308e93be19cfb4c2ee16d704f69b0b46cb68e7131628e57dfda1b4e98474876242fc60c5d048e858743c3a63193f3085d4c2d3a9b6978748229c2e2e1748f874c762521d258ef0ba4643a610021d890bca854c43a620b3104638339c3c2e1d970fcb8295c12ae156550b485d9c13da2f9704f699194c58a1fe714b78b75c182d9b698ec48771c3dce1748e5b4c762522521ea50b2a8795410aa0a5576b4855243a9291095eb4c54ac106616b34f387b5a610021d8958d4854c43a620b310f9887924129208c706738785c2e2e1d970fcb8295c2e02084960b485d9da2d21fe152d4745a618d617d30439a85a63fc21e08e0b4c5e542cba17e30604a51a42b4a0ba504ab8305c3fce09ed05f887d8c2c3ad81114828317532121e1d044e8274c6fce0b2b0eb5827ac4ba20b137c6882e6c2f0eb7c90f298265d4512998964a885a24c2220c7d0538930ac2a7a0ba304f187b54cf5594698f73adea43ac225e752d48306c3f560c6b0535859ac143609d30be9820cc146617070f2582d2c2a561eb30406831743c621ecd0b2e875d418fa153d04ab82c0cd8c5b7a98b0ea6ea42c46095704f6b6044520a0c5d4c848274d2ae19ba98fd5831ac14d609d30be9820cc3ad61e8b0625854ac12ae09ed6c08be344132ecda916eb87f9ce7de6464e6d4c305c10ca0bf10fb18cafc108a64eb04c4696a614ba17e30f118588c7f56c9a90f2e94dcc4bb6f4c8e4d4c2974eae6da893fd46c6a7115233410ec4a1aa54d520a49052e9df0c3da615d306198274c3ba60a330b1587eac14560cab062eb1aa42c45a6a9f804ab0838d538f090b6e61aa63b120a5d0bf1b62a414921e134e5487eac18d60a6b04e985f4c10660c2b059582d2c2a5616dd0406b3c2418b99ca9852e8588d89520c5d0b15824ac13a617d3059582d2cff5216dce254d99bc14ba0c2b05958eb43b15317e331b88788c1726091d31db622a63b120a5d0bf187975aa52537319a083175de52178376148788c11ca5cb0f794c762414ba17e37e70829243c26f3290f118588c197a0c0d0aa582d2c13a617d30f69830ac15661e9d0ae69b3bbe65308010fd5831ac13a617d30f69830ac1696080d060687a742cea16b50ac06b4a61802165d0a9a8225c135ee248ea94f94a568421faaf294c29743c461623065e9df0c3da615d304e98774c2a96162b04a582fd418ba16cd2fe1644a63b1217e305f68762414ba17e347e482d942eca1f650a9382c9c2c2e09170adb826bc14de1e6f0eb7829243c261f6f4a148321411d215550bc58312c149609d30419828cc16560a6b0e958788c2c460c5d0bc185b743e863f0ef614c29742f061e231890831ac2d7a17d333fe650a62f2a088f0b42a40a42dae1d654c149f9bc3bed98298bca85614661e27375428823a43ac283090aaa640a63ed215550bc58212c13a617d30f69821cc16967a830584b9c241a118fc98b42b6f23ef9309ed186b6df262fc61fab05358274c10661d6b0a9582c4c2aa60c5cede4c20043b121795052e85f8d26920c634b64826443b221f470f638749c114e17a706338799c16021d677f6487875b5129ac965248588c3b4e1fab05358274c10660b2b0eb5854ac2dba0b130bbe8554c14c6080d062e8789c3ac21d690fb48299575920cc6ff64c29743cba1e1d0bf1b5b242c460953058982dac3ba62976eb64c32d51c9196c9840087625a1921d310f98823a55591bac984f682fc4c1a59ac9852eb5c242fc5aac9852e85f8d71921e230b1190cc412a6157d6e648760c108616dd1290b0943b99317e305899f9843ad6178304e9a5783e9930a5d0bf18feac16267e610eb5832f413a6154b06066e3262fc61fab05358274c10661d6b0a95831742aa63e30e864f9d25be921fab05358274c106642c920348de43be930a5d0f118588c8662157d53c88a4142f06084364a883173ce930a5d0bf182da440623edb0f39855cc12a6157d0be9828cc74761f2b04758d6543c459349852ebd125f4921e5d065aa85242c3aa94972a48788c3b0617835aa4b15254f21b549fde088b9c4062d2d0f2a4c7ead98926370e2a4c80c414e6167304e98774c2a96094b64806a526b0120c0d0aa58274c14e60b2b0eb5880c5f6e1a149840082c05d492162b0495bef0413a617d30f2582d2dc2118e498fd5831ac13a617d30f2582d2c17ea1d750f0e8b1dbf4931e1d0b0ea31255492ea498474a4423549329053e287292614ba2c7713b38274c2dba1fab3ff9789261802165d0e9a82cd4154e1fef060f8787c3bbaea090aeb731267aee2030c624c23a59c11f4498400876242a621d31059885cc43e62164904638339c3c2e17170ecb87e5c14ae1e010b808212412aea2890f0e85e5414ba17e36d44a7a243f56086b0635829ac13a61dd30be9820cc15160b2b0eb5833ac3ee608730f798312c2a5616dd0589831f43ca617435f4482274566e175304cb82094182e) (ReplayFast.packedGroup 6 0x8330595875ac19d60a6b048e878746cca6f18e07ce85443bae17952942b6045e4a287791caf8895c6cb6296f739cbfb443a5e2dd704c282c54129d8779939b98b143cb634a1112b66de672be22571b2dbfb4396f30aed49bc62de6115af3798476a4de366f31f6d2942a4de796d21dfd05fe87ff462ee0b2b0f958274c2fa617b30bc5858ac3ce6b4e8fabcc27d4195ae178eabcfeb443e8195798b2e85dd43eea153d5cbc89e443c0db9798600859742b6a09b510506a5e63fc60ba30acc87b8c10fa1d630b218564bc2f3c219047485875ecf18179867685d9bfcf31d890ba4a8a446cca1fa90f118274c2f1a3c3cfb3cc20043b12a7b90e9887cc4109216974bdcb5ee504f2fc795e3c8302412ae90910f0e8a41418ba990904e9875ac566ef63904cb609e7b8f2fc798676af1e738f21766ee3cf31e538f30957763cd8b1521721794e63cc5d9c12ae365b0bcabb464e12a1e1d04cbabee5f1a21d6b05b585dac3ed609d30ee985f4c106617b30fd58272c3e560acb538485a342f4a1fe729128261417ce1dd11a5d6bee62fc6162b401c8274c193a2ddaebdcc5bb412ad97b984ab85bb481f9a7b9db1ca854531720acd60a8ae2e43eda8bb90f889eef4dbb58bb9f95ca2ae58b720bd70fab9b76c6cb6cdb904ed82f6c13d6081b05238211c6d42ebd0e6dcc59742b7209b915cbb39443d3227070f7e9ac0b8b73d9b9139b98b14cfde1f8eecdcc2e242f2a5cef1caf87e3c4df6b1195d5c87bac17d609eb0bf582e6c13b60a3b041d826242b722b9704f8877c449421fb90514823d42c2a3bdd064682234542e1e4d0b7c6eae618020b89672882f6c1036085b112f62ae75e423e9af95cc20043b1237d149a893ac43f56086b0b358274c3ba60a330af982cac18161eb3425c859442d8216310ee88574417726e990ba4612e6645a3e23135d6e2e74f22a3c149a8662e70e72a7910fb6a9ce43e221795605c98b1521735cef1caf85f551861c0b98bca87e3c2f3e165f0ac289bece12a2737063d879ec72be09eb050d87bad5ca1e739b1629c8e34e736ddb3ddeab8e30e734eb179288df446e5a1d61699c7ace618f61e7b04f58286c3dd61e07771c74ce63b1217952942ab8e4123a1749549cb64e42f3e165f04679c255e6120985063d879ec2d5e09eb050da11c43dd61e070bed9dbbc145dd939b1629c8e508e28f98d49cc20045162089504e887eac2cd6637104e9828cc3f3a1d730f59831a42c620ca115f87b8e62fb63eb6d71cc2f5c2fae1e377b1cfb464e129b639c54c830243e228238f31cc76242c56152b0e958274c10660a330b99829cc2d660a4b16eb85c54162a174904a8ab643c47317e30f4e91bf4a9998239faeca10e59bb21e1d0ec485f8c123af83904e98a61c19860b130475828cc2ae6d6510ba4610e71fb27064fc1cc76242fc60a730f2587d2c3ad60ceb159d85d242d1a0b130bd482f455a624d990aba600e614ba162b151b8274c10460b3d0fa585a344d358fd98ec4ae4642bcacdd9062e824743c3ad1d90ba4829cc2ce61e7304b9855cc13a61dd30be9820cc14661e3304598202c3f5609cb057582f4c3e5617f30565823ac2d1ab098e6ecc7874123a8118faece65643eda706575ac85794123a1e1d0ec4ac764113a366504e985e2de3b217495d68abe63e3b39f990ec46c76761b2d1d9852e85f8c175a17ad4d6c8274c2be6090b0595875ac19d60b13054a93664794e1f3d42ac8222c19161dd30be9821ac14166f1905dc9566335b30a5d04598202c3e161fab466c8f29c3e7a559942ac8342c1616170b0ee985f4c10660aeb05f985dac11565058c66cc20042fc645fd4c6c8774c15d6b959058985dac2fa60bd30585b236331b308010ae98342d91b3855904bc85c6464a1b0d98ec485d2414e616730f39855cd75a209d30ee985f4c146608b30f8587eac3e660aeb058587cac11d60b85378c82eb42f5a154556c8825e43e3251f6f5acc76242fc6091d0f0eb75642e920a730ab98274c14662987047582c4c1586ad58eeaceb56413a252a74b286b5667d36db09139ba48842f3e165f0fc78233ce12a2f1715cb615662a8af1910ea26e566152a4d98ecacc269414499959f2a4ba164c632c9598ec4829742fc6d459562c858ac3c56092b0a95874ac13a61dd30be9820cc14661ed30539823cc12160a8b0675874cc1116158b0ad587a2c2d660a4b048e85d25bf22a17164c882b442f52f8910f0e82c4ce1324d99059e87cf42e7aaa315ac87716610021ec10ee0824c358b30c5d2178824743c3a29db14c3751663ad608eb04e9828cc2a6608b30b15855cc18ba091d50b87a1663b12c7990eb5823ac13a60a330bc5858ac2ae60c5d294282274123a70650ba4a7e6610d22dd757cce6a64c58a8f99e3e08216c673e081b059785cbc2cf67094e3cce4e642c561e2b04e98774ce0ca0a730595833ac1816091d0f0e8d995b23193998400876242f2a0a5d0bf18317485e2089d050e824743c3a0a231b3282c4c2b060b3d04e98794c2d3a1753045987c2c2f1657230ba4859cc3ce61dd30be98782c16161f2b0b6e94a14e0ca097d0af28b75c170a9a992e7785f5415aa48df0b02820142da20a79063c8560412620ac10aa285a8c17c6219b6e8466a662f3e165f0b5782fc52a118a99cc8c82f5c3c6e528538329eef5da3270950bebbf267ba32ef190539859cc3ce609730ab98274c3ba617d30419828cc3c6608b3040587eac13960aeb05e987cac2fe60acb047585a34738eb0998af2880bc3f3a17e3378c8787417720b1371848330c612e0a10f78cc20043b121f9d048e878742e9215d1159d8274c3c661533045987eacb6ba163164c883304142216a1618c82dac3ed61dd304198272c15963cc0e18cc5f8c16260cc3054a9600bba33fe095c8cbe343da3317950b2e87f8c18f6167b6b0c827ac103617d50f038291c108e503905f16e466123abe18ec8cde1648f3199198676b7603d233178b05258274c14661d2b11da6c46618f61e7b04f58286c3dd6ee50e08cf5864e129)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6a58405a0a941815c6a59b968de949b35faa58400876243a6217316eb87aa96c8ca4f0b1cc08781c1a0e09eb0bf582e6c3cb65994d152c7c2c111682a584e98774c16561d6b043589ac3d94b1e7369e08df43994b15270b0b87abc11d2d4a59a8b85e2c13a60b2b19a8985bb094b1e550fd285694174acf256052b4295be4a88a58b1785b5d5f220acee852da264198e1e273c458289b814b17670ff38305cfe32788aef92ebc9466a2163918b86bc966e5acc70e792c275c3d9eaf9104976dc962f16084b04e985f4c16563351460261c96151a0c8d04daa55e3b64b252119a866c9649261d88f592c2e8c10b2087ce592c76242f2a17e3041c855943e06e0c56ae28263417da08010ec485e542fc60cad7d1287c1417aa17d50baa85614130a81250f48826442b2215490b3385f1c104e08e94f38822cc196609d30ee98582c3ad60c0b111dba34416258125f00c823a42ddaec794b12b4315da3270957ae2833b5d58a08e747fc6589614ba0cdd062b828dc19dafec0fd12c7625384a15490b33823a42d0a9e71045985acc13a608330eb5854ac2ddafc25763c94e83f84bec797c68bd8e43b4d9c25852e85a15c03208e977e28237419ba0c5704ae82d74bce60a03055585aac3d5609d30be9820cc3da60a730559824ac18e6c0250fb6857b5fd020a36e012f7f15a5a20c5f763cbd8e3bf8b0ced763c828dbdf8b0801052e85bb5a78ae179049a82c5c1a0208810aae85d75138a93f9763cb4315da3245c3384a87b3c13de17b16e68ba243a78b0801052e8260411ce1d5d0faea2715d8f2d0c54d188280db0a2dcd1608cbd7162cee09ef7abc757162f2acac50f8285614130a33410656823a5638ac00564e285bb50d89c9c58fb6a271619daec797e626c71610021d890bf187a44132215910aa48599c134e17c70413858c4188608b306598274c3ba6160b0eb58302c447632b10bbc61b17c032c005763cbf314a906eac5f0bc82c5d3a81cac5ce6282cb42d0ac00519a0a8b142c3a09a6d162f8065dff2548370bc7f316198e1fd70b6bb4313398b1d897a6282d242a4e1685677c7d317518a33410474b0015318a16852a41858742dde09a70b4ba9ee3318b172d0f9687a7b518bb0c50b7682dd5ac320c8cd862c57b5d8f1d0c584eb8755deaf1e0c585c487f8c3bda17ed0ff682074183a17a70ecb855dc14de0bef0eaf857242ddafb45041b87da4195a87458b42a6463f68b0c09047485a142f2a0cad4ea282f542b0a09850ac78753dfa8af251391ca234591a21f2efea2dc8e511a2b8f90f97675162c3a099f78a287e7c155a0c01384a82dd418f61e7b04f58286c3dd60a9b047d8781ddaa217db0f16876047d6e0c30f8a2c76259c8ab8b94f2287eac13a60a730fce87874123a372b159d679162c4693510b6195bf39c8bfc993fe2639163ebeba44fb22c76f43a85b64586008241c2e0e1deb050d85fec1836397704b66e9163b1217e3440282fb43ede1ef7048f82b7c12ae1d670a8f8337c2dbe15570b8782a1411d2fd850f5299c0c174a48910f1b828bda08a1dfd18e38300c16561f2b06558274c2fa60a330459879cc1866dd8504c6832b4a50a6994e822c30042f2add8504c6832b5560a75b70b2f8de9410221ed305e9830cc6e5a169f04e985f4c1466a7910fc787eac2ed60cab0fb68788da1c215830467b0e1415d20ce958b8876043eea08310af89739b870b0bf17a02989e3fb0b930576c2b76162f3e1f2d74827b61618021d890bf182635160a0cad3048831743eda0a1d55828597c155a96850efe8c71c7e0e4bd105958c5c43a5209d3430294dbc2a660af304c5833443f261d5136ed8230447ae1e3905ba9c2542cb20c7b04f59bd1b2d0b1795052e859742fc688193adb8de943da60bd306198dcb413a617d3051987e3c15e6098b0bc5826ac3f56176b06558788c2c46d0e10ac182e4c14860b43046782c4c3a7a0abd0f428794c16a6091d049c855550c0a165904f287f9416ea0cd10422a5c14e12a47511eb0856d419fab70504f58561cd9821fa30fa885935840ae1517684824b36e0b1efb0ad6930eb2e0b1795063d829ec13d61deb0a9d8761c2e0a1fa3046ab7423560b69d160a8a0dc3160b169f3948b12c3660b1d895e3885f8b260b81050656ba4152a0a31c7040182cac2e5609d30ee9826ac3f560a2b1f838d91c62e2e238ca82dd6dc6f4a1ed30ae9b054413a61dd30fd5828acd505e905d3028c71d920b0b2b0f95832ac13a617d30519822cc3ce60c332e18604163b1217890fd4832b58c0a179f53028c71c16560cab04e9828cc11660c331b4b698174ca28370e302c26350c0bea0518e38fc1c1656317179027a816eb6e37a50f698dcb5e40b09d34b286c8163b120cd10ad485c142cb2d958e102c5e543baa0b556e848d0842e099c058b2d877ac2a35ac058bca85994fbb18c0585e9905bbe80b0b9b042d827ac10361efb05fd859ec2b5a165d05ba99d443ada709504de833f47ac18805841c8555da009b0058b42b97e3a00b16857002640172df2169ef002ea7e415bee3f8e002c58743b3d8005852f82ab4173dbff98b2e87f8c1506a108f7fcc58742dddaff99f6189a8c50a58ff9d1e08fed42c561e2b0495854ac13a61dd30be9820cc14e60a8b0f25875ac1816088b05a585aac2d66aa80e9fce38242bad93f98efeb34c3c7f317950f7b8247c3ede09570baf8759c2a3e0cdf0b6fbd5e43d4a09650f1b87da419dae5f98656b7a034bf31d890bf1829cc3ad60ceb1b3285d2572b20b12d4fcc5e5415be1d670bafb3be43dee091f0b4f8547c19be16df597cbbbe5bdf3169f0456adbe3ddf30aed04b2878db9df309af700c63be618ba1d1d7f3c6dbe6123e93790b4f65be615da1e36f37cecbe43ac28b790b4f8325c11d20cad7be48775d42a21dfd36ae87db5bb01b2f98474832b5e6f2169f064bb03e43bfadcf94c8c8775bb9f30c09567cacde4c589acf98bca94a15ce72365b14b78e57dfda21d2f04c285614129e1e8f5c7cc2c545bae178b0625aa3e613a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fc30ac4830bc155e1eb104d2b9754c6e2cdd5062e824743c3a161d408c82e7ce12a0a5ee6eac58ac13a60b2b0b0eae465cc72c958f2eafd3542fc60c5d488090b2413a6178b0fd58588c3aa60b130b0eaf245321284716a2c647561072ccd4f0eac27d41806cb68e0eac75859daa0839200f9d6dc153e1dfd0af69b5339dab9155254263b561002f955716a83404110217f70542a4b5419de091f726a87585e5aa09d7708087e95b462e154f96ac5e543aca15ed1f1b64b571caa17e2f16aef35413eacb690601bf3562d0a9154de6ac5a15b9abbd554e6af6355c9aa080f666aeb55519abd4d52b957d356520af62153c875357f3ca2f2d53c8793562f2ad1150f52879943aca0a657b4a763563ac2df550407ac35542a2ddc1786ad2e1c2eadb0d58bca877f581aa4a3f0f529d87b81ab17950bab9e2643aca52fcefaac5e54eb6e3351423285ff410061dfd059587cacd8b209d30be98202c2f16162b0f3982fcc2ed658197e38acf04d9fa1ea50f328759414cada81066b82b5cd262f47114c36f557748a170f0eb0bb556eb6ead5599a882cac3e560cab362c8274c2fa60a330459879cc18665deefcaac20e42d0aa1555d228247d22aadef970bc87c443d4ab0050f1b6455613ea9378f0aad6bf52ce1a1558bca85595dcaa1f03552a8fcdc2dda365af72ac5f8dcdf20cef472afa9551202154b05a58274c2fa61d6b0495831ac18ba1e230b118754c4e55ea558efebbf4354ab09f565927295610020a5d04c087ba413d215e90ef48271c11ce0ae704db82edc2aee1777067b87c042d0a8c55e02a87db510aa09375c2a87584eb6eb3c10f7b92e1c9155b855c722922ac2f2a1d650476ad0543f6d8855e82aa391411daf994e82ad22ac2f2a09657be487bdb80abb995049bbde543ac21ef70bca855942d0af7c942ca8755bef2b1795472285595f32a168562ca8755d1b2a0bd50bea85614130a1d370b9b827b472be225735ec8a5bc116e0ab7058a8b75c2f160a4b04e9828cc2c161d6b0e9590bc410098d9584f6a1de57f2209ed1cafa6de444ae54f6e2cac7f850b2b825127b67e657964a1fb6dccac20e4150a0cad474a8755dfd2a1ea50ad282e943dee0ab7045babe443f6e81958408997bbfd2bec6519cb8300c3dee1fb70af6b3a56970ed114c74ac7e9538c9f695fa4a87f5c2eae0cd716cb82b5c2dae176704eb8331c150a0cad3048be795b3ca0c5d464a85ff466a20b2b0f95b645413a617d314c39dc442a6608b30f3985dacddfadf90c64afc6954f21f4958ec485f8dc92a0bed4c4a792562a4e16170f57855bc3bee0a855b928d45b312b1d89052e85f8d4e2a08dd0e9185c8c2cce0c570687832bc105e0a85065682475de2ada310ba47bc56100216730f399abbc3ba617d30ed885a2c17a62cb6d38ac2005e62a0a810ee382a14195abd69062eb15c42ffa08032c777cc562d0a0801052e832b51a2a0b170680822042aba175d0bfba4fe5b46217e1370f92a231a2b08010ec4b7a043c021f890f73a9c258a2ba865780a85ecdb64aed70ec8ac2cac3e5609d30be98202c2f160bf30bb5bd1c3a22b3341630a85fdc126e1dc70f73877dc1a1e16ed570a87da5ac29ae158656a58542d0ad6150676b7a03ac2beda50bab658562caaeda54c8c85d5b8c2b0a5d0bf182a15682a08dd066e8344c2cce0c570656bc8562dda161d0ecf823a4bce61dfd29b1ab695d3ca0a37062f833b4cdde0c5d054e95c8c446a796eda0ac32b5a4ca92650474820043b129f657fb2aff942c921e010fc485bb42c3aeda5780ac5d9c2fc250fd0fd9821cc3ba617d30e9982acce101bfe58400bcf94150216ed0bcaa79c4116616b30f598274c10660a330595875ac2a56166b19a88b0f5d4921da7067682dd4a9de0cc6f9f2c200414ba8de50680822042aba175d0b76bb69413ae17e10676a4fe5b462dc312544637973f4a58196cf2be795db4a1f570beb82f5d9dcae9e4fcf2e9815920a3350ecf2cd91d82a2cc70f4f2c59743fc60aad05baa1c9418f6167b04f58206c3df60bfb0f038291c108e15ad1b509a3cdfae25e5ae772c5e543fc61dfd06818580c73024db753028781c120e0d0705838de9417ae09eb0ef585fac10361ed305e9830cd82a20c7b0aa3833ec2ff61e470efd8274c2fa60a330beb856b4cea236a10fd585dac19560aad05ba856d572f216230f11b4385fae20b430ac18235c2b261e8504188785455620c4d0b268594c3b467640ffb2c549c2c2e1eaf6a5267d963f4a15a505d2b3c95a14ac0a573b285b5d64ca0acef3b2c5e554aca1dfd1cc0936dc120e1deb04ddb15954c0a37a50fb687b4c17a60c3360a88274c2fa60a3322b387eac2ed60cab056b82f5c2faed0e105568235c3d2a1f6305ba93a9dc1a1a565d732b1597f2caa60553c87e596100633510b1c8d91c1656172b0f95832acd8b209d30ee985f4c146608b304d587eaccede0a2b0f39830ccb862e238d732c7db55b4a0cd74b328cd4475aaba64cb32d36dd4c0a37a505ebb0545f00217d6dd32ccd4416560cab04e9828cc11660c332e189825364cb15ed75527499758ca92658b638239c3d6e08e95e32a76943aadbc658fd2833b538cb17e1284f7b196a6560938d632e1295fb4a0c090fb4be1942a4e16170f578d45c76a283c0c232e1cc542a1f8658400b81943d02a86540bca9c2350cb17b304398274c2fa60b2b0eb5831ac4d61e065840087625bf4a0a810f488264453b9dfa5d7d2a7e9742a20ced43986be9610020a5d0b1a878d41a0208810aae85d75d74a0be506769f86527f216236d18a59c3d74b17e30676a4fe5d2327e190aaa8788c2c468b3105a98210d364a0b12fed2f32959b4a09d74ed2c57b5db4b6c5156d2ec0c42f29cda5f652a8a95cd4aa5a50bb39fc65d54afaa4d2d2f4694b032d9a50663baa94144dd9a59018bc69466a20cab0519830cd1d49f1a59b968de94abb5d1a58af285865ed4a203163528cd4416561f2b04e985f4c2f16176b5982855531d4b37a518b87da9610021d890f48856443af1) (ReplayFast.packedGroup 6 0x4db7040182caca6de317104e982794166e08b304d587ead2ca2093157848290c19a209d106288288c3e6e0b430f4283414dc3208f8cd26c59743fc6a575492682a0c2d261e93042baa7d3249b0b890bca87f8deb1a0c29057287b941a2e17af0437ab6d43dae1f6d0eb2bde35b3ca781f26db8200c18de0b2b29b78c5c43bfa09d30647826ac3f56965157848290c19a209d105118593c16861e850582854ec3a7609eb0ef5831ec2bd63429479a7de362f2a0bf70f8187c459b1a5b5d045985acc13a608330625bce35d71b16cf391c87f5417aa6ff8f9c6e76342c9e25d7759c878bd1e6a1715063785554153a1de5159d67636112a15550af29aa9b9b1b15d104e8a2ad3eb1b581905c485e543fc6c68d060e85e5c3e3e099f041b8759516ead9e53c0f936dc10061f9f059587cac1956536f18b8877f4155a09d30be9828cc116609ab0fd5a59443ce60c3305baabc249a1a0a430668bb0338d1b0801060087624171217957efa822c419620ab10b5885e04188208c90fb382a5c3d2e1d654e86b6794f03e4db70bfe8200c2b2e0b2b0b9587cac11560cab29b78c5c4155a09d30ee985f4c10660a33041f822cc1356965104a58332c2f960c3305baabc24148615a90568be2442aea168d04d68560413be1edf0bef830fdb8b2093f05bf854fc12fe1d3f053f82cfc177e1f3f065f85afc3d7e1dbf05ef821fc18fe1e7f0fef875fc149a1f7f051f833fc3bfe09ff0b7f674362f2a09e725419ba148a722c67042d9fc8c10360ad50ac2859ece7521de747ec9c2542b2d990d860082e242f2a09410aa082e442f221f91042887f2410520a670ab387a9c2b4e0ac76006875942bda92515b0682f1bec1b0ced3ac16d836158e7e854a3a828743c3a1f9d6606822cc3d6609d30519859adc41a74a70b1182e9c16860b75055689213c41b0a5d52fcbe0e4794e0ba7059e82dd4155aec0d924282d0c1445cc0d8bca859743c6278bb04e882dd4155a2485384a8309c3b860c7b053d879ec130a09eb0ef58286c3c0e0b7b0bed854f4169a1fbd0adc700362f2a17e30ff1b6794f03e4db705d382cac3e56536f18b882dd4155a09d30be9827943f8e6f750a99822cc3ce6176b047d833ed5e12df910589827ac3bd60c270f29828ec2c8e1e8528e87f7d62f2ad9f5476a87db419daa4f50ab28799414ca1d65066b82b5c2eae17153c0f94dbc3bca0a1d60fa767d62cba1fe30541aa7d613bab1f4e4fac27d411da65ef49bc6c7d6113edb913a53b67943bfa52c4e0fac2e242f2a17e3476a823b549ea09d50aea82d5419aa15650f32829943aca0cd7056b85d5cf03e4db72c8182cac2e56317104e98774cd54e15330459a5944530e168b046b824c4168609535902831443aa2153b0e9d8230413d61deb0f4d8756c2cb609711c68693d610020c017dba820e5b3ca781f1842936dc165631710efe8274c2a6608b30579a594412620cd10ea8823042b821e390b2ca1dd567821dd7058f8d96c3e8216f50ef88dc442ac29c05139b61dd6a2fad114fdbaf8dd5eaf2f0d5688a66dd62acaeb75fabcb9be356eb1fef0b0fac5d316eb1f1f30c2b80d366eb0ac73f429bb1326eb1f01462a78dd62f2a080f0ab2b55d306eb08397cf27f5d73aea0cad0474a3b533aebad7506768275b5aeb091f0476833bc3e22aa54dabac23b5c3a9d575844fb9be4101de5758476a45534aeb0c010b2e830d42a6a1d35059a82a9c2e2e08970ed787fbc11d2b175c13a87db5e4ea0839753a82bbc19daf9e50f77b67942bde0aad4d3a877f466a23f070b8682cac62e20c7b04e9827ac116608fb0f1883344dee99a75e53a936dbd4eb0aed200fb29d62bae1d6147047c9d63feec2750604823b415de1f1169fc709d619da15d6c13af31d5d86a15d748eaa4555876a1f110577731d7d86aad28c63ac59743fc61f230451a00d328eb0c0105c485504172217910428820a414ce1567066487a9d24a2ec350563857b53f6ac6b55c5c82874c6e216230f1182d0c2b067d96cfdac58751f6a15a6d7dac5e542b0a3b3ac7dac7f8c2f3a63716e8c82e9c155a709505ba8921418f60a7b0b3d82d0c13d61deb040d8288c16f60c0704238560cd1e66fb10fa670ed722aa0bc7058787fdc121e09e70f07b73535b6b0b890ff1830a42e4e0d170ed7825bc2ede0ac90f89afad599aa0bf6dcdae3355b36b33511f8382cac3e566c5918b88274c2fa629870a99822cc2c561e730bb59bbf542e1beb58bca820e42aca91550bd787c0dad6a1f115b5ae1d143dadd6b5f61a87b5c2bdad2b55d5a71ad6f232f6216e0ca3be3756b63710b0e821bd4f22b8b91458a2ad618de7095759c8593ba56b17950b2e85e742c3a086f31d282115ba320c6f0556a3cd5596b0a7b0b3d879ec3bd6081b050d8266c16f60c070f438761c108e17db0f8eac2d43faa0bd505f1856e42f7a0862d85ac30042f2a165d0fe1a69c42ae215b514ba85484199a15b90bea85615ec8a0be2c79ac2ab50e49f7358477adcd7f66ad73585b385b7c2aae0cdf0faf8547dc5a9fb3585b385b7c2aae0cdf0faf8547df2a9cb358aeba60d3166b0c010bca859742e8217e90ff4820642b8e16e70edb82ddc3eee16f70fc082f75986aac35041ca455410eeec3505ab8259413ee1f030af687ae4604e09db0aed82f6c2fb609eb0ef58206c14360a5b05238266c2c76087b0ec38216c108e1e7b139b8da841312158905f1a68d4ab0a166d04318323598121d935aa4821d4155a1e76cd1ac2e243fc655850b36832dc10c615710646b302410a608a90b0e821d458520aad059ba70d71fb21e76f61ac30250e89ac35e66a854db986b1d615a1abb5542a6db435841ca455410ee1f1143a282d5b886b0a977c1a610d6ce5ad834fc1ac227c153e9034ec1ac27d596d198358b1b87d9c186e08377caa620d6161e090f04f38783dc5a990358f8fa3b53c06b095f2101b83143c1d80358bca85b7c3acac1d548ea82c3d22aa0a9f0af687c0c2bc650f30bc38211c188e09eb040d8286c3dd60a5b0b3d8316d580a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17950eb2aaa743eda15ed70ea8325b553bb575064b8a4dda229f29d8bca87b9c12caeb74c94ec5e54181209577e4ea6dd43dcdfc9de28a943f3793b1d897b36b99b5613ae49d6a4e854dcf03e47230f95752762f2a156504fb792762f2ab89d0ab282594dbb6f734dc4ee6275fcda170ecc4ec5e543aca874544b685d5b113b17950ab282d9b613b0c0105c4a90743c8209410aa082e443f2208510fe4820a414ce156705c0833243d92896d45d682f1c1812b41d05b3b27d43d4e92513f42858742f2a15a7750e82e9d463a15850fe393ac51fb27144d18ec59752a3a4eb15790acdd43f8e0c270422bd875e23a3da77a8ec27ac13721e0717e065476e28a8fd9042287f1dec3a3da704dcbc47413d61e070523b78746d42961cf88ec5e54147615870bc3bd5443faa16d505f185be42a860862ef0ec59743df60bfb05038781c2b5a5e04fb0ec7a641286cf911614658762cba167b0f3d8206c143608470bed8778d5f6a2546f50ec7f8c16ea70950556831ec14f6167b04f5877ac10361efb05fd8291c16f608470ad6bf5c42b2668f304298314c3e99b41d8fb6a4075ee6a15ed0f53690777fda1f6d459aa95d5ee6aadb5700ea4075886a15ed74b6b35b51daa87450fb364076cbde9154f00ec7f8c19261e574a568302518e9bfed860082e242cba1fe37ef6878f4127a1f2304518324c15261e5744b6a52b42dbe0b0f0604a31d4a1e608ed054f92a143e0615e30bc38311c13d60a1b0f758296c18b6225efef6c762417121fe35576830a419ca1ee5068b876dc3b5e096f056487c4de2da0bf70477b27d55b6a17af067687c0c3dae56850b0e85e5410dee6ed27588323c2b0a2347588ca3cd418deaf214f76c593c572e268704ed823d416c609eb6604856d56e09e6edb32282115f5dafc9906377ebb62f2a165d0bce9c254155aacb4d576c30043b120b890b2e87f8d2eda17e90ff4820642dce0b770fbb87e05166a896d0476833b42a6e087704fb82d5c3e061f114ae087ae413b615db05ed8c09c13d61deb040d8558c14b60a473c2a8266c2c76085b042389cdc2b2636a1065b856243b260be30ab88214c2c5208a9161485d2575a20b36cbb6e95d5d2da896d5db68555c19be816cddb6c2e25e6da08570b648279d93ea161d6d667cdb62cba1fe35cb682a0c2d061e8304c1827742e26090f64fab55d43e06161d46b6735b70e8a0c36c6b6da00c2b3edb9150a893ac45f3afbc1455c830dc3e22aff8dcb6e3b5593ea0ced7dba7a5b712da1f5f64faa733312db1d8978b6de07c16561f2b04e985f4c11661e732af7605b7d6ea170eff36c76241072781f26db87cac97a217d30f3989123ecdb1d8904d485e2584dae66d861a8329c3e2e17b70ad782fbc103e0a1f7ebaa3b543eda17950476833b4123e0cef04eb875959d29c26d860082e242f2aadad0f20825042a820b910bc887e4410a21fc904148299c2ace0b81066482d9d50daa06d0f5287595ec1a0ac6d436c7db4cede09d305959e07d22aa1ea70af6a2eb340dbc9f50b0e87a9c2b4e8bad0604a64351f5a1dfd26dba49431f5bf3ad3f42b9eb4cb0a4eb1376279eb62f2a084504d28249c52de1f63198b87f542ae21de310cd8266b175b874505637ceb61072781f26db85ff41006d9b5600682cac2e561f2b0455832ac19da8f4cd6d6c59743fc6e4ad0f1e824f43e4608a3064982a4c3caee9ad50d685b7c2f2a1d654a567a6b63edaf73533b78274c1656781f48aa82a7c2bda94acd0d6c3005655a0b0f6cf2997bcf03e837526db8297c153e0b2b18b882e7c3bfa6d4d05568274c2dbe153304599920c1262178704238754413d6081b0460a49c3655b0c0105c485b7d93ea0a9f0f819920d8e6217870623827ac14361eeb052d8316c145294ad2879b4d43295b87450b1b792b617121fe36666a95d5aa5a0c29057285b941a2e096f047785e555b6a1f6d7056875956d69e0ade99682fdccbde781f41ba936dc2ffa0803059585cac3e5608ab0655877f413a61dd30be9820cc146608b30fd58252c3ce60bf3066585c2c2f960c330676a67352499d32d841c823b42f2a17af0f81833b42c3a9a4d0f6b87c451a5a1e2f04d2bae331a5b179520eb87f54b5add52dcc9687db5ee6a676f04e982cacf03e91550b76b10d3325b17957d1687a942baa0cd57096bd83593ea161d4d26784b76e6a8e450faf85e542aae9e2d04b29b76b3c5b170f26dba2c14dbb64bd11a1482c443c220c89062887bac143a4ad72e1d7e8b62f2adbcd5b9aa391419da08ed36ed858743ebe15570b4f82c443c22179f2e1d87c446852170f558287bac2bd6781f26db85ff4100686050b2f827ac3bd60b2b0b9587cac11560cab18b8877f497a27fe506688274416ea0c7b067d8274c3ba617d30419828cc3f1e0c510b86822cc3f56094b0f3982fcc1996170b0be5830cc2c2a09b525069bdd4108a0a4d366076f3793ea161d6366ba73412be1e0f3c0f936dc2ffa0803059585cac3e5608ab0655877f5b36a09d30ee985f4c10660a330676822cc3f56094b0f3982fcc1996170b0be5830cdeb1a99cd85d297c33d39b0c0105c4aeb359d9a08b1065882ac413ce0a973c0f936dc62e21dfd6cda8779c19da7c3b3014bd6339d9bfdf56e6a833b5f6ea781f26db85ff41006bf4ce366c20e5399adacd5d66c215db3e9dacd860082e25799a0c097e66822c419620ab10b5885e04188208c9054ba74343d2dfccdfabcb8dd3799b87450fb3bedd3399b179745baa1d14106dcccd8600859742fd21fe9040c85b9c3b6e0b770fbba2cd43eda17950676823b413ee0b570b0e821dc3aca0a7765a6820e4f03e4db70bfe8200d629abf4d859585cac3e5608ab0655877f51e9b0ba504e98774c2fa608330519822cc3f56094b0f3982fcc1996170b0be5830ccbe19cb4d85c487f8c2a6e1f030f8887ae413b615db05ed85f6c604e09eb0ef58206c14361563052d8291cf0aa163b042d8211c3cf60a290ac98da84196e0be3384a8ef7410a61e7716149d29d1fb20b36d8a6c5e54f03e) (ReplayFast.packedGroup 6 0x17a70f3385a9c2d0ae37d7ffe8771dbdfaaa5547227fff610721d6771beb7bf5c9a9effd8ec4b37f410720a8552babf7f567fa08490bb387e954e1217b304398274c2fa60c2b0595875ac12560c6b19a8bacc367fbe37d6b9aa1194158e16370fb3820dd39a9fdfdf1be8329c162e1f1705f78287d1da9cdfdf1bea17f4186a0ca7058b87c5c17de0a1f7caa85fdb0bfb168552babbbf5e3fa08c705e3adcd5113adefd4a3a7c7f62f2ae37d4f7eafbf42a621d97052bb85e42aca0956df7ee64659669defd8eb0a68f33dfb1ee7441a7bbf63d4e0c97621a73bf613ea8efd99a0823b5d5fabafd747e85fdc126e1ee70ee3877dd0869bafd8f74856dc2f6efcd4f57ec2a15c5fa1ee90f638339c2b6e17b7423282d5bc5fbe37d667e830d43e4e0ca7058b87c5c3d5e0bef050fa4b5399fb0801052eb8df5c3aa09e90af4877a42d8e09c7047382b9c3d6e0bb74c7ec55ddbb39e8fd841cbbdf561fa0aed0563b1df361fb0a5d71beaddf4186a0add0f938329c162e1f1705f78287dfae9ef7d8a938245c135e0a6f0b42b80636efb080173be832054ef9e77de52aa9df62d0a9378e3bec5e55c6fa0aed48028331c2c6e15d70eab8275c2dae1f67041b855942d0ae6f8f1bec59743fc60c3d051e858f4150616830f418260c2d261e9306338299c3f2e08570bbb879bc103e1e5f046f827742e260cad0b42823a512fab17ce4beeacc596f1897dd51e8300dcae9b17d844fa85f51c8a1d61651e685f7bcfaa1510efeaf2747e0ec67cef3ec5e54186e1d650af6af2743ac2967d1bd28fc1d84f9967d848787c0d0cfac67d8b0e9a00b0cfbc27d653e85875b722f27d795ca2ae44d45ca7dfb10bef05b721f27dedc88567de5722f9d455c8fb0c50a5c27de0a8a99457ff1fc7d8400a8af5f0fa15310ecb8780568facb3d0ff0ab2f368fb1795041c85f8410221767064b87595a229f87d8bcab4af4107217e104088de943da60bd306198274c2fa60a33057985e2c13561fab0bb5832ad8f7a09170b2b82a5c3ece581941bab67943aca41b116339fe243d2dc7bd8bf1baef41a261d5f064f8b65de429ebbd85c487f8c66a216230f1182d0c2b06d9bd0bf687fb4103a0c1d053787c7c106e581941bab6794133e1f9f055682dd42c5ad0f1047d856d413d6b645063d8e6051e69d9bde4de82ebc6a2e1ea5688a726f62f2a165d0ff19606506ead9e512e8a31c5a22a1ea50f32875943eae17d7066b82f5d9dca0b75384a831ec13d61efb05fd8781c190e0a470ad6bf5c42b261d930521874f43a32153d049c82d8d2781d2bde59e827843fc2e4bcd15ec30042cba15350e9a82cd42e2e089704d7aadd3597b1d89725e854c43c921d97062bbca742ecde4bdbbe187b4c17a60c3304e985f4c146615330459826cc2f161fcb0b15879cc1956e0bcc85ee1b8458cde0bdf51e8762414ba17e30a9182c8c1a261d5f2f39828dc5b2e1dfd0efa857d418ba161d048e95c8c10daa171043487ac410e209ed198b8b75c195dcb3df19ebf4f42cae161f064faa9541a1de33d8a9885c5c192eaa550f737f4f61802165d5a9e854d43a6a0b35044b826bc3fdeb174da9ec2e242f2ace3d0be48245c152e09e72541855955c7a1f670af68b19cc0b2339f4370923a4142e158504c28779c2fce15e5058a855542f160c4b547cbc9435c7b0c094c8c738f7ec7a0a6f42ce7d8f62f2aa63d0ab2b2c943e3eeb74d31ec5e543c1e080f688a875950e8a1756cd1eccd059479ea3d98bbaa8f611dad834e51ec20043b1297dd064082a042d2215490fa387b1c3a4e08a70bd38319c2cce1e670b0082c053ce208b3065982acc3d6609d30ee985f4c146608f30f2582cac3ee61ef305a5859ad7fba16a70eb385e55bfba16ed0ee385595964a766f38be6ff7662ee3d40efeecf7e466a23141398885a9c3d4a1fa505d285695a14997dd8bca829742fc6db9d046e83374124615230e9185c8c1a260967062b8595c15ee0b6f0b0f8757c11be095d05ae8304c2c265e730efeae77410720c03064f82b7d4bba1d650af692e1d8c29a5dd851b824743f4a0ced3dc16e7761a1e0adf0bca85595af3a0a37048eabb7414060aab0b5587aac13a617d3041987b4c14e60ab30639833b4993daedd8ec4827d415da741f7128929b410aa0a550bd28769418ba082f065782274143a161d0ecf87d8d79ba57230ba48ece4463e0a730f18880bc2b9a09d314c36f37610021d890bca826a4cede1fa9054e82ea413a65b5d062f87b4c2be6160b05d5832cc15661eb30ee985f4c14661f730605856ac10e60b4b0b35878243d620bb10fd685604113217f50f90831d42f428f9d043cba1742e9e160505a18208c3ef20c5151aea6d7540bace5d22bb66d762f2a17550faa823542b2a995d22bb827acf4ee0c87563868d76180217950ff1bc5742eaa1f55046a8565532ba09eb0f7587bec17f60a470fa0856b42b260a210bb68768c2a4a47fd055c665763ab61787122887b8c3b464a6af8aec30042f2aa05d5e2e827ac16361f070bc383244144216217b2e857641572ce5d85ea85f55f381f65d8b2eb29742c8e1e470ef585fac2d360cfb0683830c43a5a153d0a9682135d649ca5d8b2e87f8c6d42a9790f71854f43b4609070ac9877ac2e8e0cd2de2ec2e242f2a0a9b052d823ec148e0b470618828a43a5a36a10669854b4182a084d2a688768dba12219b0f717a1761802179504c287a5415b2a05d22bb82ae4144263fcd02ec59743fc609db23fe827ac15c60ba30ed18781c148ea5c0c7cec76e414861ff91cc775e761812fb9d04fa827b5678262c539117ee76193e1f11659276e7610020a5d4ece826043dd209e90af4877a4138e08e7057387adc136e0bb70abb85dddbb3b0cf749ba67677c33a0b6505938585c122e15b70f57826bc14de1e6f0eb7be6750b3bcef90efb7e676cbde781f05d782cac13a61f6f0bc58d45c3d4a1fa50ad282e951149e19d840087625793a1e810a988231c19ce1e170b8b8765c3f2e0a570f0087e25253a1767794e820e412ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe37d5e31b05455cc6ca6358b1bb98c3f8e6ec56cb1bd874108a1e0704f5bc473b2c7165d71beabc843f8e0c277b0e8951c7f8db1638b2eb8df5dcc6af210fe39bb14184ef61d04228f69dea3af550f731c24753e05ae63f1be82955cf5ab37549a8a7c0c6fa21fab0b358254413a60a334a0c857cc16561eb355c182ee394c7179571be82f551572098514b7a7c0de4a20c27049382f949ea1bc638bcab8df4c50a8fd94a8e856143f8d8c63f1beba873e8c7ac4349216d18f70c608a705db826bc2fde161f0b42832b54ae9b863852e85f8dc6faffa3046e83374124609130b3385a1411d20cad4d1e87585f8fa8e44ffd1e168c2d0a0cad0474b948db7460801052eb8df4130209e90af4877a42d8e08e7057387adc12ee98fcedd1e68f43ac28e4549d187c9c162e1eaf0ef7b580c13ad93a3c722b568d0746334166d160e8fc6fa1e67066385a9d347aaa550bf08771b9b47f5a30eb7a410beb479dc3052bb8c8bab4715310fa38245c172ed6030fb36168e1812f1a30fa382b9c3e2e0b970f2b85a1411d2c522f8d1f068d1c8a1d610b42832b411d29a3ce0d1c5e542cba1fe30eb2afc8c3e4608a306498799c14ae0cf70eb78287c2abe17dd0b4285e5411d20cad4d1ea31d43ac21f6d2879a928c107208111bd28fc1d30869e230f6982f4c186615a505d28274c2fa60a3305578ae443f56176b0655b43843e9e1e9518736928e18020b0f492187c0cc906178704238311c13d6081b050d87bac14b616db05ed8316c13124fc30ac4877c5aaf1bf238b42b3c8c12ee08e90656ac10b9e47a3235b918cd05f645b723d691823a4195a9a3d040887585e4860ceefd91c32b43b12e3230aa4823a5347a1d617921ab10c2d4e1dc76a91a4553c64708e94e9168c8e3bda17a705f785a1411d20cad4e91e76743ac29042d691f8df43e4e0b170f57877bd2a45d5238fb6b810b2a47fd750bfb7948e115acefcd291ee48d3c45c5238656a76743ac28842dc91c300417120b910bc8832b5b3ca83754ece8fc1c6f4a1ed304e987eac2c461e2305a18560c143a7d96cf11c5e542cba1fe371beb570c195ad9e541baa770d4aea9d9d0af687585f0fa3f071bd285d85736a1f2304518328c3cae15dd052f82e7d000af1a50f698574c17a61fd30619820fc2f1e09d30ee985f4c10660a3304c585e2c3f56094b0f398332c2ed617cb06558588c3c46168d68708560c3e9e1e850ec485f8c135a097505ba830fc2fbe09bf048e85d25d40a17a90aaa97c043b5a0bad04f287f941626163f04228254c3c7e1fff0bff82ffc2bfe1eff057f823fc2efe157f0b3f87efc2f7e15bf0fef82afc17be15b50b269fe1b3b87e37d0656a95d53b3ad6030eb0858ddf0f9d5c3c722832b58a05e5c38600859742e821ee90bf487fa410321ec70ae38339c2dce15b70bdb82ddc2dee1f81052082f74107ab6c30a9b827ddf0e233510655828cc18660cad1bd2a68f36d8708396521827d5a93a1795426182cdc2b0a0b8971be832b5347a8b350eb087db4197209db0aed82f6c13d61deb040d8296c148e099b042d8211c13eed6030f818da8416ae27370ac49ece42ae20ca91dee88c9b098717950656a68f5166a1d610fb6bd50c17aa17d504c287cdd41860b575501827db41870c0904fbb8df43e061eb918138276c2bb60bdb0bed827ac3bd6081b050d82a6c11f609870523821ec10b608470f3d826243f86e37d4ae09ece42ac60a6d0b36827c4162a0cb705e18323598120c3116eb821d43f1a1d2d7928826353869f5438ec4b8df4197209db0aed82f6c2fb609eb0ef58206c14360a5b05238266c10f61d87042d8211c3cf609f76b0187c0c6d420b571b1382f8c4e6e158904c4a5704f672166d065b855c410c60c8d6604858a43b2608755d6882634155a17490f3ba3f655ea1ca43843b822b5cae9f243f1be827d554aad114c921f510db886bc430f5382a7c3e3ed574de21c22b56b05dc438bd7be10c115ac97cd621c2a15e886f0430b537d10fc886f043064b7510e15de08ad52ba7910f0886ab310bd7a610b088798437c21c5ebc115ac58304776610e195a81950f5382a7d1087904347227c10e115ab574d821c5b1c3d6eca54c821f8df5cf05e04385c4b8df41072a7830a9882f243e8e0ae7048b87c5c172e8e450656b580dab061f0573c1ff1f53b39a783c9c182d943a4e1e1704db856bc2cdeb38304776ae0e10021dd1425c833042c61b3838656b580d8b059383f1bea391554aae37d0b42832b5347a334177beb600d1b06cc037e3e6360e2d4e08ed587e6d60e11daa77ceac1c2e25c6fa17c9485e8279b8b070b890bca87f8c18520ce5057287b942e4e0d170ed785dbc15921f130f6b8759570061f6d5a41877f42d0af48305fb9d6dc11da179571be85ebc730237a50f038241c3da60bd306198dcb413d61deb04e985f4c14660c8f051d874ec11661fab0bb5832ac3c46162368708560c1686164f0f4285be4160a0c510668858c3e9071f032c536d20f2906098d4aa86520e10def8830bd785a1411daadb4fc41f8df413ea8f0305fb87c442d0a091d7376b8df55e0608457d76831bd3e060c8f5790a2ae5623223474f7667c0e3b1237d177a86bc0e2f2ae37d75c663c0e3b12179571be820e4150ac503428185e25b3ca9d9d06378de947e0e8f350f698574c17a60c331b96829ec13a61dd30be9828cc191e1deb045987eac3e66176b0655858ec3c46d0e10ac18593d5b221e85062885be38a071d614ece6140e2f2ae37d6cf2a767418de37a51f83a3cd43da60bd31b96ba81418f609d30be98323c19a209eb0a99822cc3f561e730a9d8588dbf220b43140c8593bac070c09550182a1574061db70ad7833b55b69ba03cfd2830d42f6e0ced7efe6a80fc6fadc034101830d4194e1f170bdb856bc143ea4030bfb6080f88061db70676ae00bb807cefd0576aebf42b5eb802e601f8df4186a0ca70f8b85edc2b5e0a1f5201e75d5fbf9c4038676a600c2d0a8b34dc01c5a155b69d8038b63b29533007effd0b4887d1c114e) (ReplayFast.packedGroup 3 0x3eb8c11d20cad7b71823bdf5c60b650e938785c136e1db70ad7859bc16dec582fb71feb8c16ca1d270f0b826dc2cde0b6f6b01823bbf5c7aae30ebb82bdc2d0a08e972e16ab8e18020b895a31879042a82169105c885e443f22085104148231c138e0b27065387e9c12ce156705c0833243d9216850474832b5347a1d61747187a9d1dfaf4630408bce43d1c709f5571e82b1c16ce179571be875942bdaa363041c8fc1c6f4aa6056cf2a948c3da60bd306198dcb42b4e0ba705d28274c2fa60a330fe3a318c2c4e1fab0bb5832ac730208150f11b43843c0e15830613827ac3d0a0a3b0b7c68d8e178e52835eb1858742b4dbd6384c6a318c174e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 93, 97, 106, 113, 120, 128, 144, 212, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h85, h86, h93, h97, h106, h113, h120, h128, h144, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(59,false,false),(7,false,true),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(59,false,false),(7,false,true),(21,false,true),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136283269) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782145159))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698143899) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160357)))))) (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 95119232770189))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65424633258007) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 100617327796375)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 119311039013061) (leaf 128107668906181)))) (.fork (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688525) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609573945543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 51132995625029)))))) (.fork (.fork (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 46734814781461) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 1761367) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 65426781003799) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804653084887) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240))))) (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129856716849) (leaf 62129722695761)) (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 141304224768221))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4456913))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4588009) (.fork (leaf 4440557) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4555259)) (.fork (leaf 4407807) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 1925235)) (.fork (leaf 9329221763) (.fork (leaf 10939883651) (leaf 7147429601283)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 24740957888517) (leaf 17043571204103))) (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044590043146) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 118208171532423)) (.fork (leaf 31337759301653) (.fork (leaf 1946378259) (leaf 1812094987)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 122606218076303) (leaf 88255274414891845003001860))) (.fork (leaf 127005338427527) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 29140480991253) (leaf 64324987412517)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 94300641405253634983526424) (leaf 1564735))) (.fork (leaf 35738356146207) (.fork (leaf 55530505150469) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 40136939708425)) (.fork (leaf 119310502125765) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100949364644900102929432590) (leaf 52232641470535))) (.fork (leaf 122610110881943) (.fork (leaf 119311441764553) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 108807751456828358694338600) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 140204578693311) (leaf 4210951))) (.fork (leaf 4260127) (.fork (leaf 4292909) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4555177)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4538825) (leaf 4407783))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 136349643374616)) (.fork (leaf 1925283) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 15772008494))) (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1078007a1fdd07ee03ee86f760bdc03dd0eee8377017770cee04ee807743db81dbb036e0d6e82b7405b839bbc19b809ba08dd006e0fae83d76075c1b5d05ae80d70757706ae02ae8257402b83cbb072e032e8697414b804bbe1c5c0c5d022e8217001743f3b07ce03ce86e741738073b8767036740b3a099c019d87a703a740d3a1a9c0a9de029c1c9d064e812702274013b0f8e078e81c743638163b80c7074741a3a051c091d8047078741c3a061c1a1df828700874383a0c1c041d040ec00383fda0fed03f60df6e0bec03ed0ef6837b017b619ec09ed00f687bb03bb781bb06bb415da02ec1ced0676c09d811da00ed0fb607b6e076c1b6d05b680db075b60d6c056d04b6805b079b7c1cd80cda1a6d05360136871b60c6c046d0436801b07eb707d603d686eb41758075b0ed606d6816b41358035bc3d581d5a06ad0d560556c0558395a0cad02560456e00ac1f2d079681cb06cb60b2c032d0e96834b014b7f04960096878b41c580c5a1a2d828b008b4385a0c2c042dc1058005a1fcd07e603e6c3798179a03cd0ee606e6f02e60ce68273403983d9a0ecd81b306b34159a02cc1ccdc1998099a08cd00660fa6c1e980e9a1b4d05a601a6f8753035340a9a094c014d0f26c1c980c9a1a4d05260126e1c4c0c4d02268213001361f8c0f8d03c686e302e3780e3076341b1a058c098d00c6c3d181d1a068d0d460546e028c1c8d0646812302236008c1f0d078681c306c37e0b0c030d0e86834301434121b00860f06838340c18341b828300834381a0c0c040d8203000343fea0ff407f5e1bf40bf501fa877d037d40beb0cfa04fa807d43de81deb81bd06bd415ea02f41cf5833d013d411ea00f41f75f07ba03ba86dd416e806ea1d75835d015d412ea01741e75c1ce80cea1a75053a013ac38e818ea0475043a003af0fda07da81ed43768176b01da0eda836d40b68136b806d07ad41d6a06b41ab582ad00ad4396a0cb404b5fe08b400b50f9a83cd01cd4366b059a019a874d41a680a6b824d004d43c6a0e340635868d028d4046a1c340c35e04340835001a87f503f540fab0dea05ea80f543ba81bab81750675413aa01d41ed583b501b5435aa0ad402d5f0e6a066a8135411a801aa1f5583d501d5436aa0b540355c3aa81aaa055504aa00aac3ca81caa06550d2a052af012a0e2a8315408a810aa005587e503e540f2a1b940b95c07283b2a0d9502ca04cac03283d2a0e95034a0d4afc1528052a1c95064a024a8225600941f15078a81c506c57058a018a874541a280a2b048a008a878541c280c2bc3428142a02150e0a060a81056081400150ff283f901f970df205f280f943bc81bcb02f20cf28279403c83dcbe0ee406e50d7282b900b9439cb067202728239401c83ecb83d901d9436ca0b6403658759035940aca09640165e1e640e65033286990299602641c65063281190219700320fd283e940f48374b05d201d2876941b480b4bf8269006943d4a0ea406a50d52c1548054a1ca506520252e08a400a50f9283c901c961b240b250192874903497814902494024a1e240e250312c3448144a02250e120612e04240825001287f103f1607c41bc505e280f107717c1b880b8a09c500e20f6283b1606c41ac5056280b107317066202628231401883e8b07a203a286d141688068bc3a881a8a054504a200a2879160e4406450d228291009170e220622811141088008b0fc207c281e143708170bf01c20ec2836140b08130a018587a103a140d0a1a840a85c0508390a0c8502420442c01083e0a0f0503820d82f05820182874141a080a0a09058041078141c0a06041a05c1408040a1c0506020202c1008000a1ff907fc03fcf86fe02fe407f21df80df902fcc33f013f201f90f7c077ce06f81af9057c80be073e60cf804f9047c803e07de783de01de436f20b780379875e035e40af209780179c3cf01cf206790d3c053cc04f038f20c79023c043cff801e07ee41f7207b81bb905dcc07703b720db902dc04dce01b81eb9075c81ae06ae60ab802b90e5c832e012e7822e002e43e720f3807390d9cc167006721d39069c029ce093801390f1c838e018e61a380a39011c870e030e7c0870107200390fec07ec81f661bd80bd901ec87760376702ec0cec8276403b03db3076c036c86b6415b005b3c39b019b204d9046c006c87d660f5807590dac82d600d670eac06ac8156412b002b30f2c072c8196434b014b3f012c0e2c8316408b010b2005987e603e640f321b980b99c07303b320d9902cc04ccc03303d320e99034c0d4cf054c014c87264193009320899802607c641e3207181b19c163006321d19068c028cc123002321e19070c030cf86860286404321c180c19020cc103000321fe907f403f4e1be80be901f4877a037a605e819e904f4807a07ba783ba01ba435d20ae802e9873a033a409d208e800e9c3ed01ed207690db405b4c06d03ad20d6902b404b4fe01681e690734819a069a414d301340e34831a408d010d3801a07ea41f5207a81ba982ea00ea43b520da805a9e09a801a90f5483aa01aa4355305540154872a419500953822a002a43e520f28072986ca02ca406521d280d29f02940494804a43c501c520629868a028a404521c280c29c0850105200290fe407e4c0f9037920bc901e40ee4f06e402e486724139003921ec983b201b2435920ac802c9c3990199204c904640064c3e901e9207490da405a4fc06903a920d4902a404a4805261e480e49032486920292701240e24831240890109300240fc483e240f103713c171007121d8906c402c48262601881e89074481a206a270544014487224191009130444004487c241e100e13e1b080b0901848742034240a1304840084878241c100c1386820282404121c080c0981020202400121ff00ff1e07f01bf105f880fc077c60df005f10cf8827c007c70f78077881bc435e015e301780e78833c409e011e3fc01e03ee20f7103b80db882dc603701d7106b8815c025c700b80f38839c40ce034e305380138871c418e008e3c10e000e21fb107d803d886ec60bb003b10ed8836c016c704d800d887ac41d600d630d58055880ac439601963e04b008b1005887cc03cc40e630d98059880cc43a601a63814c024c402621e300e31818c068c4146202301c31e0c3004310418800c07f441fa303e80de882f4407a03ba383740174433a209d001d187b403b440da21ad00ad1f80b40734419a204d008d10068c3ea01ea207510da805a8e03501d5106a881540254601501e51072881940694782940094438a20c5004510428c00a03f220f9103c80dc8e0b9003910ec8836401646099001910f4883a401a47c3520152202910e48064881246089000910f8883c401c470d88058880c443a201a2302880488804443c201c23c0c2034220a1101080e08c18200822081100080ff0e0fe007e10df082f800f861de00de102f0867802787f00f00f7083b840dc035c20ae180b80738419c204e008e1c01c03ec20f6103b00db0c16c006c21d6106b002b0f04b000b0879841cc00cc21a6182980098438c20c600461c10c000c21fa107d003d0c3740174203a10ed006d0f81680268403421ea00ea10350c3540154202a10e500650e04a008a1005087c803c8607201b21059080c807487834801484124201201e2183880188434420a200221c38401842042104100010c3f801f8207c10de005e0fc07803b820dc102e004e0807061ec00ec1036086b002b0701600e60833040980118300600fa083d040e803683c168006821d4106a002a08250601401e4107208190069070520012087104188008830420002087e041f000f03e1b800b8101c08760036040b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4105c38ed4463330c07044b8e3a27d3317030579833cc1a6617b30fc14aa661a063e5105be821c42e6216de9a4cc200444320a4105c087b2c105609cb061582a6c11b60c7b0f5d898643da623290faf8b9c46232348105a8831c2623309590bec82c7c102a36198b9987c924c330d1d1c8487d7c3bb23480910cc30043e06212905c387e1c180e090704038225c3c4e0ce706208fba42c3a1e1d068e85b7c3ebe084d1a408e3a43f9a0c050611887a614f21e429f74c30043e0620e90faf8d2045ce238e9060287a8414f21fcd06118790a71d31f0306718238c3c8520e9840085c0c42d22fa90f69831ec2cf609cb0be587b2c15b60b8112b4c2b34199a1ff50b4687e0a42d30801045d87aec13960c2b048d8236c3b760c7b041582b3413a60b810660877d43fea17410f828344a5f5308010b8187c0c465208db066d82b6c13961dcb0be587b2c19560b1b0b1587cac2cf60b811da88274c2fea28a90fc18588c3d261e430af782f0c715317b90ffc4a2a62e061f0304a18330c14260c130f21879442b4629110ffc48ca61002170305668333458520b2305c087fd43f0521299c848cf227c5317030f8e85cc419be15ef060987a4c3f0522298f8e8c60278531e2d06764b0a62e061ecb04158272c185608db063d87aec199a1ed304e982c8c11861f8299e4c20043d3a348917c48b32410e22e710faf8dd242fea0b810f65820ac13960c2b046d831ec3d763cc99ef887b4a59931e3104988d9242bde16df1864c2c6c3b2609cb17a4c31ec3da53749840082d34159a08db066d8272c3b961ecb058d87b6c2c560bdb05c08d9243b62264904384d9262ba23cd09324c26447f121ff90f138241c182e38490b6f89126125a3e109c24c314c2ffa096d066882a727f13095914884be2618020d39045085ee410e215ef173887d7c43120acd046d8272c19560b1b1bc848626100217f504fa82e0419be1ecb0f8e8272c2dbe0c7b0ec987b4a69130c0106208201c140e1e070b838301c2c0e09070f838251c144e08e70f0b8791c3ece0cc70f4b8b8227213161d0f0e824742dbe3181066f4b826100222f105c087b2c2b96082b04e58772c185608db063d85c6c3d761ed304e98a7c41a723df10faf824f45ce20c711d98821c27be3170305668333417ea0b230fc14a7c62e061f03060287fe417861e430b118238c3f062ba10faf48bc63e0617fd15b8883c43ff20bc30f218238c76e120f18f8185ff42b461e4306718edc611ba0b3c95b8c2814180a0959069c89ac418e21db10ae88bec45ce21f5f0bfa82b325ce31703044e832742dbe0cdf1f28824ec2e7609cb0fe5822ec3cf628718f698274c2d260c130fc14bec62e061f03046d82b6c139617cb058d822ec2cf60c450f69857bc2e621fb90b6f8790c2d2609430fc149ac613222cb10faf85fd4159a3731066d4b2c6127a313111988272c16363b3104388f9441a7637318ee5858ac52213b318ae88f4c4188a15ee9198c28ac52213d318494834c417720cc90b34833a4105131318f8187bd4101a0cdf064e8c6043f9a1fa306a64c8c610020863100882e0414822b910faf8df8411760cbb04e58772c1456093b055585c6c76a228d11ae8858747ca135d18600831c410e209910ae88f3441882080706038289c140a09591488820344ea13cd18f18824c42bde16df1c68c764c2c8928d1865a8234c16063e510ede831c44ea30cd1066f4ed4618020b870fc38c944180e090705628201c3c4e15ef0620885462f720c049f28c2274193a16df066f8e94616fa1dbd0b014c94618020b870fc38301c120e08070f1383104180a17b9069c857bc6f230c4505228764c10612b918b818347414c609630fc1822ec19760abb04e58772c2f960a2b046d8776c1556171b04ed85fd43e9a0a8d049685b7c10623e1105028301412b20d3914888264466223b118af782b1418893311860085cc42f721db1062082e1c72230c0704034a446158217f10aec82c7a7c230c0105138789c180e0907040387e1c188209310438876c43e3a0991066f8c0463b7a0aac9008c20ac18561ebb1bf0c5c0c18c61e630fc14af8612520b5105e0876c45bc308090698859a24bc30d3905dc82994173d31e18600824a4144e1e2704938301c120e0b07040387d1c3f0e17471d20893861452162906208202416a23f618b348bd862c321db09bb0c25642bb23b618b9282c7a56c31e290b79822f4197a090296b0c20042e060a110b088b4043d8a29211cd082e043d960bcb04158272c2f960c2b04f585fac11b60c7b0bb587aec6a423321068e87d8c3da609d319d08ae8611860acc99d0c5c0c3f0617230f7c827e42fca09d89cd0c20042e060a110b088b40452420b810f6582f2c105609cb0be5830ac11b60c7b0bb587aec6a420d1d0fb187b4c13a60a13199087e0c16460ccc9990c78a42de617f30ff982ea26a431e290bdf87d7c17512921840085c0c16ea177504af830fc6802364104e58236a64430c0117e0858a4168e1747048382c1c3f0e0ae7063887b0414592fc1860085b042b823bc1863889304145933c18494831c410e208d10b18859a24b830c011960828a4168e1747048382c1c3f0e0ae7043883284185932c1860087c842d422cc18438830b449831f871c60c241c19cd28c1860082e1c128e08710f90828a26e8308070f038301c120e0b8704a38331c145216290494831c410e20ce90b0c859a27c830c9d0f06828b26c830d1d0fb18233274830c0104948789c124e0907058387e1c2e8e0a290b1487c8414921db10674859a26f0317510b04858a43e06094706a38301c2c0e089705438790c2e1a0bc098c0c3004125208710638824c416623a818ba88234465030c411140c59a43c0e2c8184838331a69031f0305c387e1c180e0907044b8789c140a1ff90ad18338c3c852b018600824a419220a910ed84b40610021e290f37835bc19de0b8105d482f2c5c0317cb0bb54d8063e0617a50ad28570c3c4a1e4305d382c1c2d2d34018400878a43d960d6b05c082cfc1751) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c2d94c68300412520c530bfe87fe4144e16270f138301c2c0e0907040387a1c3e8e1ea705438271c3f0e0c1716668310459923ecd8ed8821c45a9a1f510668859a4153a0a491e66c27b413412ccd8600824a418a617fd05a88af843b620c710ae085cc41a620a9d0b3482eb4469b1f5504f44f5363eaa178496a6c24a43b6208c50fa887f542cd1314d8af78e63412520b510eec87fe4144e16270f138301c2c0e09070fa382c9c194e1f870482826143b6216850ff1857443eaa09d30b34831ec166209cb0b6f89636163638d09cc6cd234531b09590aec8ea34163d3e8d8fc18ba36102a0b33194649a36139608ba9d46c2054551b17331946c2bcc3e4a3c8d86bd8772c2d35348d860087fe4144e16270f138301c2c0e0907040387a1c3e8e1dc705938225c12ae0ca70fc38305c188209051664876c4641a08709706c200417021f611d06c7b2c13961e2a9906c24a43e061ef3062985ff43ea20cd10b3482a74149209a10f2687bb43c860b19061a85ad416160b130f424b7d610020c010b818218c14c60963060287e0c144e16270f13822ec19760abb0f5d8301c2c0e090704e58772c2f960c2b040387d1c164e0ca70fc38305c3bb6093b063d85c6c107609db04158a1d4188217c11d9c82e04128238750b6f82df41a061603065a876f46c920cdf0668876c270eb096d12244a1d610020a4105c087a34576a15ef0562877647d692bb585a88314c2ffa0c710ed8857442e6216df054e82df42e5a3c289f5ac24a42bde090505a8826142d0a1db10ff187d542da616690ec982cc42dbd28b58f828221412260a509f9ac5c0c7baa086305318258c3f060cbb0ee582aac2e36099b189a8e4d6180a293597bc8c552626b0d391d1a85f042f723b7904188ec42746b1f0318aa8b354140a24351d3c857ba686b0bd90f21490d610021f0305628cee4188a08310b1082f642bb21e43058f831e460aa0b9e9eeac809467292dd5920a831126bab08730679497562e062b550fc187a6c780a09cb0af7831ec12f60bb90f6982e7c1a460be506794b35618020929044b82a5c3d2e0c07048387c1c170e0947066385c1c68a92b558b818250c3f063c050af782ee4173e1fb305f28599262ab0c0104948289c3c4e092706038241c160e08070fa387e1c2e8e34558620828a42c5216c116b24c15613ca0a64902ac289c18093f9584038be56180e0a269bcac221413a60d1b0ee5829ea672b0c010b8187c0c1a0a31e11ab28a394662a1dd905ec8576418821e43058f8201c2c460c0704a3858a411e208151bb082a6c2d3609cb0ee5822ec14f60d7b0fc18ec5613a62b158fa182bca662b08010f81828143ff20d390ad18790c12863be5045d832ec13961dcb046d82aac2e36099b180a857bc188a33b9120ac20c412421fc106664c056754a0bb9051482e7c19120be512f04ef962e061f831e02857bc754a25e50644828a24bcb0bb905cf82f944bc233a51f72c7a6c5dcb09cb04bd4db9612520b510404876c4130a161904a2859a4120a0ac7058387c9a51cb0c0104948225c152e1e9706038241c3e0e0b8704a38331c2e0e24e096b2c20247ec13565862982b143e6a15ef1d92828143ff21fb905dc82e7c754a0a290b148322411e225e10f4d8266c13961dcb04f582a6c12f60cbb1ad28301c2b2e0ae319d2c5c0c12861f830fd9833ca6b4b0c010f818201c112e0c410f21829042c1209430f6c8ed82754b0c010f818251c1a8e0b4706038581c120e08070fa38225c150e1f8706208790c3b862be09d92c30042e061f030eec82f642bb20c41058f8201c2e0e0c070f838251c3d2e16290f21823c42c463761054d85a6c13961dcb045d835ec15e60b330fc14809612521f030be08bde44e8a37450562857bc2f721e310ffc830143b620bd90fa882a14518a0c0704a3828a41492166904638331c2c0e090704d382a5c2e8a38c58b518790a518b09290fa387a9c7e8b16690fea82d126e8b2cc9142249d161802092905c387e1c180e09070fa382d1c14521629064482a8412920a49047887fe4173e1669060482c7c13ca3761043982a6c3cca09cb0f4d4a1163e0608710ed882644500a2d050ffc8301417860801066882a142bb20cdf058f8921418f60a7b0f3d8272c3b961fcb0f6585a6c2e760b810ede85fc4160608b51bb0492162e061f0304e987b4c18260c930fc18588c3d261e430af78325c2e8a160704d34b416180217030f81834e4154217b9053c828a42bde094706038225c3c8609431102c7e0c780b1e930f698291418f609cb058d4a016100208bb065d82aec3d7609cb0ee585f2c18561ddb063d85c6c13b6082b0f6982e0419263af90b6f824b43e3a0cdf0efa8c04275f30c530bfe825b476f21d930ffc857bc19a20a85054e85d143fce3f79860387a9a5ef30a271d2089de6180e1f469dbcc34e42f7233b90af748de618021f030562857bc63c23279062085c1c3e0e1e971c7482814180a3a7985ec87ee43c853279849485ee43c620c050ed88e3a43ea20897054b8301c120e0947066389ee614523bb98524859a2577328710b814cee6158a1d9305224f6e618020b870fc38d204180e090704038225c168e1e271c74828a42c520c0504e082a8418813cb98600858741a3a39091ba087d7c170e0c07044b8e3a4644225c106204ece664623499056285b14196a1f350af78c0e43c3a091d068e8e4242dbe0cdf0faf82e1c3f0e0cd11a408301c120e1dd9044b8789c662238e906024c0e664b22fd90faf4ff664ad2170297ecc20041802295915ac8272c3d960b81052085fd4159a0cdb056d8772c2f96162b0f9582cec16060d030ede8337c3ca20cd11fc48bd64170e1f8706038241c100e1e271c54831025eb30c710f8e82df42dbd3b59851387fe256b308db0edd831ec159a3df104fa82fd41a260cd294acc200411761ebb04e5830ac11b6082b056685fd4170132599fcc82bcc7d321733045d82c7c139615d9049d8d20455313f998400825ec16f609cb0be587b2c19560b1b059d82e045532) (ReplayFast.packedGroup 6 0x348105028289c2c4e0c070b038201c3e8e0ca7062082d443b620d3104a28d3b245e735731a79857ba59e715d91a404d3ce6fc20cbb0ee582aac2e36099b19dc831142dbe15d1044e821c4170e348106038225c4869357385dc82e7c17ca37e1065d8772c133608730b324d9ce1802092906028289c3c4e0c0704838201c3e8e1f871ed98df84117609cb049d8f94410e20c710f18834c467670c4106a8859a27b6715ef0f3183004456609cb049d8df847ca20cbb0438831c43b96171b1b248cace16a20c409159c5c0c163608bb0fc18788c12460a449459c5c0c3ebe0d1d1e618253c19323f5313e9857bc52660a6304b187e0c117609cb062d8c4ca526721331899c585415692133840085c0c18b6165b0f2d8272c2f961fcb0f65822ec15b61e7b0f698274c3d261f83046182b345fa7086106b082e024fa725d305b1858547fc533d38f3d82ad43f961e5a96e9c59a41a6228c492e9c20041a720bb905cf87794156a0c5b0b2d8272c2f961ecb0f4d859ac15b60a6504c482e041ac20bc904608b28c15993f538f8182b142d8a1f350af78b28c7fc60d390bdc87ee4177226ad05cf8b04c14820b511ac982e1c2f0e1f8706038581c120e089705438329c3c4e1e4305028250c13861dc30bc282f041aaa08f114d682c7c139609eb054d87b642e493593849487c0c18a617fd0ed8831c42e620d3104a28a44c180e1f470b738225c2cd20b2d0f2187d542d0a0ca7055385a9c2c0e09070f838589c102e16870ef382814153a09c30ee182f042dd2166c9489c24a43e060a27045382814130a168504e187d543c861669164082a5a58270c010f81831042e0e1f070f4b8b6b43c853fe395b18cf8c3ff227e384ac8576457c72a8d058f4cf8e18020929062985ff4144e1e2706038241c100e1e870fa387a9c3f0e0c170620878c43b62087116a6833443ea20a9d0b34827b413420c890ba482e7c10e60cf31f728799256c70929062985ff43bb20b510ffc8289c2c4e1e2706038581c120e1f4705438329c3f0e0c170ed8831c42e620d31054e859a43eaa17850bd682f0411e20d091bd1c2c7c4f47173304528f23415e533a38ee5835ea47471f030f21888b44b4535a3860382e1a4b4709290f818790c4d5a0c97054b878c42c0e09070ed88269c198e1f5105428fd1259470801060085c0c18a617fd04318298c12c61f83045d832ec3d7609cb0ee5830ac18d6093b04cd820ac160615bd156183014144e16270f138301c2c0e0907040387a1c3e8e1ea704e387e1c182e35c3062085f043c620b810ed8821c45a9a0d61066887724153a0c891e664d70e10020929052082d4417021db10430834c417921669047888d32558725e105dc82e24173d3cc385648fcd4495a0d3905b18b50a51870c7b04e94c30e2e062b430fc185c6c3b960cba93a1c5f643fb222ac95a1c5c0c780a33b9143e87e0a5a870c0104948c674440609590eec82f642bb20b1f11418588c3f720a79063c857bc18820b9f04038781c13ca0c07048382e1c128e1fe706638857419a21f510b348fa0c2ba216190622820a4163608f104e582a6c2e493e838b818314c2ffa0871054e825b450fa3e8c9141c200418021f03062985ff44d5a1e430be085ee411420879044b8ece42bde0b9f06038b83413ca0b870ff3859042e4a08710ed882a6c19a209cb054e832ac1636096d1901c20c41889220386008e4f413220cd105a887d4419be35fd11fe82e1c180e0807062085ee42bde3c0517be48ff6577a15ef1e028fbf26bfb0c010f818568c14f20a051fca831027dfb0c5317be8301c144e159718be8281410e215d1062285c6c3e361dcb0be582b8c1976159b15aa4bdf6180217030f818201c112e0c410f218250c3f060cbb143e8e5f63b96171b1dbc4c5f62e060c530bfe87f9c153a096d143e87e0c2bea0c1304e9829ec3b961dbd05ed87ab250fb0801045d832ec13961dcb046d82aac2e362dd495dec300412521703062985ff43f0a17b90fdc82ee418820b9f04038781c180e0907051387f9c2b2e0cc705f28281415c6166904a1834c4535a25d504388272c19760a9d063d825ec3b96096d0f69833cc3f760d2305c94e4f659ba3a3d0ed8885742bde1fb904a2834c472393a3d849487c0c3de617fd05c385e1c3f0e0c070b038241c3e8e1dc705938225c12ae0a8706538789c122e0a050ad18790c3b8609c305e085e14130a1fc90404878242d6a08d50482859a4167a0b0b04a28beb259bb0c010f818a1742bde215d05c385e1c3f0e0c070b038241c100e0b27044b8329c3c4e0c4104828281414f2098504e18790a42bb1db1063885744188a0b1b0b8d8272c3b960c7b065d87b4c13a63e291c2ec764c2dbd285d860087c0c18a617b90fdc83104100e0c0705c38289c114e15970ed88281415c6094504e182612633b0c01049487c0c18a60ac50f9a857bc2f721fb905dc82e7c4d5a38ed069882514723a0c4104038781c180e090705138229c2b2e0cc7050282b8c2cd209c30fa88f532723b0b5113768d074140a0a270b138789c180e1607048387d1c150e09c7060b8b332683b1f0311f68301c190e1ec7045387f9c130a2ccd04e18331c3c860907054b48fb612521f030fa38225c2cd21e430faa8770c2d0a2be105538241c2d0d26ed849482e1c2f0e0c070b0387d1c194e34ed8b3487d542d0938ed8600824a43e061ef30bfe8deb418820b510ed882e1c2f0e1f8706038581c120e1f470ee38225c12ae0a8706538789c122e1e4305028770c13860bc10bc287f2410121e090b5a823542cd20b3d05858beb613fa0b189bd6c314c100e0c0705138565c140a0ae316d6c250c535a09cb04bd8d752535b17030f4d822ec2cca2ead8fd987e0a6d5b1dbd058149ab618021f030eec82f64455b0c411e56c790c595b17070f8387a5a495b2df5191682b142bde298d1f96c300412520c530bfe87fe4144e16270f138301c2c0e0907040387a1c3e8e1ea705438271c3f0e0c171666831043c623ecc9916cb0b46299222d85c38301c112d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9e982bc30043e0628c104388301c3f0e089704838790c168e0ce70ee1828a42d4217cc9ccbc3004125208251edc8f2e471d20897054b8b354180e09070bc08251c198e237905148b3241492292b0ed84825e554e17c11d8b879bc104a39349d8bc24a43e061ec514f382e7c12920a2904a382d1c2e8e0c07048382c1c3d0e1f470ee38319c3e2e08970fc382b9c3c863e41066f824742ec62cc904d082134189a23e70b3487d443f8a1db099f3c7ce4780923e78f7985ff417aa0b190b728232c3bf929e78b818579464ce0a2906448839c2cc60d630fc1832ec3b96099b053282ce42bde0bc512e0858745acd20e798b382ce42bde0bc512e085874193a089d066f8911c2dbd2d678b8187e0c117609cb049d8f94262cf0801053287a6c133609cb0ee585fac2b96255a9933c7c0c128e0b470ba38301c120e0b070fa387a9c112e1f8705738790c7c820943066f824742ec62cc914ad8d69e2e060b39065c857bc3f060bc5045d8272c5a9a0c7b064987b4a554f0c010f8187f14526a2cd506028790c3cde09430f6282854768e0c4105208c8841a1a161d064e8227419be16df0bb18946c16a226c705cf8d71c128e0d4705a385d1c180e1607048382c1c130e15a7063385d9c150e1f870573876c4105a0d4d05a4858e41782361b0b04832c42c4a0bd50fb24d71e560e3c1b0fa38231c180e1607047387d9c1a9a082c9363c2004718e0a6514d68272c3c5617eb04fc8208411c138c7840085c0c197208b90fc182e043d7627478615820aa768f080705038781c6e820c070b038241c2c3a0c9d044e8251c114e08e70fb38331c19be16df0514858a41912284705cf85d8c488f251b1c23c21cc3cc92847849487c0c7836164906a6859a4105a0ce905748308c3f8617849ec3c30242c1232809ac3c20042e061e9b04cd8566c13961dcb0be585fac197616ab0f8d8cee4188a0a45041887f043d2609f91443c358c3f053087869c87f1443961e6f0f62828542ec625069583c24a4145216290b24820242cd1350784a3828a24a0f0c010f81883ac129e339b05c385e1c3f0e084706038581c120e0b0704038591c3e8e1dc7041382c9c2b4e0c670bb385b9c17ce08970b2b82a1c148e0ca704f385c5c168e0ce704b38b6ec2c3a1e1d048e85b7c19be24fb0ad187e8c3f9a090d06208a56c12f20b9e927dc30043e061e430f068beec127a0d3d14ad82e7c44f61781055087a8410521fcd04e18a5ec19a21e6c94bdc24a43de617fd0b74859a41112097d05ea85d541b160974913dc300418820b7905a8877542e623edb05e0825643c722be297ddc30043e060a29129d82a8413860bc3189585de25b770c010f818bcec2b462dcb04e182f0c3b862abb05148c4ac15421778955dc30041252093d14ad82e7c69b60c4105bc82d443baa0bc116f08fb6a5e77253b1a1d825642df217eb060d88cee13961fcb045d85dec7d31253b8600824a43e060a290b1482a84188232210ae082024113a082d0b3487e8c3c920d4c9a1dc30043e06093d17388a56c173e34db062082d4447b60ba30fd18f96c3f9923db8f818790c16f20d0d0eea87f3417820d4d0b988fb6e12521ef30fe485824101216250b3483394163208cb04b94d36e100217030f8185f0412f216790f21857bc12863c050fc1822ec3d7609cb061585fac1056255b84fc8faac2df1295b84398c56e2cca3ee506794f96e18020929062087b04121a15c1066f834b410520c8913cd879e4173e0cc90532834c41232251b060e85b7a4f370d790482859244dd9339b860087c0c7212226b1a758afac13f216f9170d8210c3f46289b06388942c100e37410603834f41ace08e70fe687b0419a2088c944dc2004193a089d066f85b7c47560821128d82994173e1e790af78c3246771351b84e5831ea4a371e9b04cd8272c3b960c7b065d8aee25c372e711a0d4d86e128e0d4706038581c3e8e0a8715f04f06e1692093d05144d06e1252087106388942c140e1e070b038241c184e0cc71c9582de257d717030bf58206c139617cb045d859ec73d71ed304e98ebac3f060c13066f8dbae193a26eb8668831c275d716930f4985b7c2bde3ceb844e8b3ae2e6208709a75c7c0c2b46216b12b582f0c3c8520eb840083264156a0c5b0b2d8272c2f961ecb040d827e45ad71fa104b082e024ad71f0310b58790c13863a6a90b5c7a5c59aa1f0705e685c1c4a153a6b8f818790c3b8634aa9135c30042f8208a1043883274113a0cdf0b6f88eac2df217eb040d8272c2f9608bb0b3d8aee24757080117558aee411761ebb04e5830ac2fd6082b1e554faae3c820b809755c200418f6167b04e585f2c3d96081b1e55c2e043c8209f89a55c24a45456080705038781c180e160704838251c114e0c27066385de416f2312b05e6821c418e2392b86988a4ae3ea216689895c24a4145216290b24859a419d23a2b857485e1254570c01128583104179a2bcb060387d1c104e0b791d528af84145216290b438db94120e0aa695e5c251c114e0a291b72858a25b971f0306298790c2dc629cb844b8301c2b2d21cb860087c0c7fe63b8b05fc8568c71d23481044b87a5c72120c070f8385c1c5096234b0562857bc2f720c4105a8876c41a620945148948d2e4a160c9d044e82f3419be16df1a258304c13a60c7b0f3d8272c3f960b1b0f2d8ede4156a2cd5064c8253a6897368b10858b354129d284b8b0a82f944a16094f05cf82f3410f22cd49dc5cc02c5d160815058f857645e152d8b84e5824ea6b1709cb0fe5822ec3cf62bb898c5c790c14f21dd906204ba2e4fc62f0a9b45c5c0c2f722cc90af7821c4780a089d0fc185b7c72fa0cba9c45c7c1c2e0d288b8fec85f6441171e43053c831025e17348105028e424144e0c0704038b9c44a153d0b8f2d8274c3f961e7a9285c300410e20c7104508caca42171703064c82ad418b6165b0f2d8272c2f961fcb045d82dec3cf6240b8fc1833cc1a461ed29805c300477e609289ff9c30041252086311798efce158a15ef0bdc87ee44d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b50fa25c806177a0c0aa900c322c18156201843f832744a7d7c018481833f41ada16ad0eed8272c437d64018f1485bcc1ad608fb060587ef412060cfd06b682ea4195a0b690bed87a2c3f960bfa95ffc2df4120533ff8f70828042dc13dff847e8340a5bff17a105c04d7fe2e0616f30b498264c14a61f83060585d0c3f7a1eac937fc20042de61e2b0f558776c3d620ae1051089dfc12061fbd0f968302c19da0cfb0ee5820ea4eff1e290b8185bcc19fa0d6d05d485dac11d617cb061582aec3df61f83060585d0c3f7a0cac933fc78a42de62fbf047e833f417520d6b04758272c18560c7b0f7d881fe2da6161306054befe120608ad0f9685b4c2dda213f063d48efe11f60afb04e585f2c3d560bcb1b4f87ac2637f16550442486fe667e0b029f5fc792414512ebf8400878a43ba217d113b74aafe2de609930fb68302c18fa09029a5fc764c16fa16ec9c5fcbe543d4d28bf8b8185bcc3da609d30b498264c60bd273f8f1482c0c567f0d6905e44ccfe3c5216f306b5823ec6a7f262f05d4494fe48de0cd1192f4a4fe3e861f82989fcb7bc3ff1213f84e587f6a7c7f0c0104948239c15ce0c0705838201c3e8e174713dc83102687f0c01049485ff4100e1f470ee387c5c188216690b5083134109a1dfd058c48f7e3c5216f305818340c2f7a0bbd14efc7df42efa2e5e90efc3004121a16c11b6fc28b42c523adf857382c1c2e8d32df9917833fa45bf09cb0fe585cec69bf266f058182ef451bf2f9f06814c37e11ce20df9c88831027ebf0b7d06814bd7e1276173b04e587f2c117608fb0f3d8847a7abf16f104744b57e3c5216f3133782c0c1a060bbd10afc33f411fa2e5f85d48302c11d60c2b0f7d4a97e5ad60800992fcdc7c3f8a359e9e2fc2ea458bf2e01055d4d17e4cde3f9f05d44e17e3d261593182fc7e0c10260c0a9fcfc7df41a052f9f8f1485bcc1ad608fb15cfcd1bc1751339f840082e842cc20b8096cfceee41881359f9d0f8fbbc545e0a6d0fa38301c3dcd3e9f8f7389de4545d369f8400829843b420b80954fc78a42de61ecb05e58272c2f96093b0bb582bec4cde0b0306818bc7e58de0ba89b8fc583418da09e70ef38581c3e0e17870b538f3bc3f6a1e7506c24a47e2d3209990b344847e6fc2314e9f0fc5f2c15f60c0a9b0fc2ef44c3f1e4b06054e87e18e217870b038329c13ce17171d374d07e1752241f8b7882f22703f16f31bf08274c3da63fef8579833cc3e160c4b06054efbe10020bc90ee4827c415120b8096f7c329c2c0e162692f7c24ec139608bb11c78cdba43df17cb0b354fbbe2ffa15991517825f43e8e0c07058b4cbbe3c4e0c049177c9704619d3cef8fe2831c259df0c090b144d3be2c320a289277c24342fb20d0905e04c3be18020a05060285f6410f20c4093b7c2ea41b220b8095b7c5ef411d1336f8b8182cec2e7617cb0fe58206c3cf609f90afc8274c3da617231b37c330c3f05266f8bde82c0a74df17fd0636829b4791e160d04be4b1be177a346f857e8302a48df0c010f088778410220c4104038301c2f8e08a7066887f14130a0d8506aa824e25b5f0c010494858743c3a091d068e833fc1afe087f15978a8bc19a21fc519178778410223acf062087ec4100e0b310603859a4114e3c8e9797c27c41791372f851985e924e5f0ba9067882f22565f0c010fa38231c198e0c070b038241c3dce17e70f038e33c7c5f0c410498821341039262f863e8302a745f0d890ee44a8be6f9e09289917c24a4779e093104268207417ce17e706038581c170e08c718c08df3e3d3215990b344ef3e180209291d678c6043d3215991b6b859a43e8e0cc706038241c3dce1e0706368243418813acf860082e1c2f0e0c070b038201c13ce0c411c67c24342ea20c6c9867c30046e82322106204bd3e3bb20a049ba7c2ef43d15274f8b8185bcc3d26159311a7c7e0c18160abb1aa7c5f2c15f5254f8f1487c6411320ba898a7c5c0c2de609d30f698284c3c263a4f8fc182a4c1815324f8fca83564489e0ab49627cde3c1309344f84f4859a2489f0c5b0b2d8272c2f9608bb040d88e3c2df1378f8bda82e124f1f0af31dc7cba3c2cf52b8f93468316a671f0cfd05d448e3e2e06166314434b63e3b960bda9ac7cb62c1175258f849d8d62c2e75298f85aa827a2631f0c3905e04863e16760cf31747c5f2c16f5368f8f3d87f2c2e753a8f8be582cea551f1f7d05d44ca3e2df20c210afc4f23e3eaa0d849647c20941409348f8f1485bcc192a0a950b4a87a54126e0b370ffb8303c145e1e2f04af8357c3bbe0bdf0bef832a4610e209704318e65c3cde1ec5146b8285418021f0319fb828a4128e0d4706038581c100e08970543831043c860b5105e18770c178208f11b3b4cfde180209290f81832247d6e2c770b14823c454ee0c0705c38229c6cee0c4105038781c2e0e1607048387c1c134e0cc70f4b8790c128609c305e18b9dc173e26770af782f146e820c9d044e8337c2dbe251b05328d69c2c3215b11d15859a25cef1fc518954d9de2c1237a2933bc2ce46b0e0a64953bc3004100e213705208310258ef0c01049487c0c128e0d4705a38301c2c0e0907040387d1c112e0a870fc3831043c860b5105e18770c178208090b3487f145ec13eb784008300412521f030b0e8247419be34370500894dc128e0d471d6b8301c2c0e1619040387d1c112e0a871b6b831042cd21e4304868202417860bc0929bc84dc180e0b870fe28e422426f0c010f818201c3e8e089706208790c560e094305cf8e31c52b53437860087c0c3f8a39091ba08b354170e17870fc3831043c860c070b038241c1482094304e182f0c3e8e0ca705a38c4ac173e38c718b34db5e18023a8104944eb5e1802094705a38301c120e08070fc38310416a20bb0946bc5f04142a2d570b0e878742dbe093104268c15c44ae0bc512ab857ba5aaf2cc90fe28855a4aaf0c8904a482e7c1672316690abcc15c193a089d04e68337c2dbe251b122b8895e145209a104a38301c3d0d2457864482524708e) (ReplayFast.packedGroup 6 0xbcf06059f5442ec615cf057087714122250d104c88c6fce6a27621209082ea43cd216690b4c9e382a1a31e290b5682db41ada1e330f45834d4146a1e55062a823cc17521ff1050c85b743cb973518f14834a4b5c20c50a1a8c214419097d518f8a85d8c2b9d6d51a1f099a44f2a175518f8a85d8c1add6551856b87c5417ad79518b8185bccb8a20d830ee982f4c2fa616770bc79b942bca356910b145b9469fc2080115ff824ec1a7609cb0ee587b2c2c760a3b3928da444a3c20800b128c30e42c126c510b145714688a22bfeb628c2d1c6c367451848387e1aa8a30ad7048882f5a88a317030b79824ec1a760b3b0b9d87cec13961dcb0be587f2c185608fb0f9582f6c147615fb0695876ac3cf6095b2770957842da659e128888264c1ac6174305a1832b43d5a162d05b68302cce821e550b2a93a4410020c51363087ac42e020ae0a748c20041a820b5cab48c837c128d66918400834d4b1220d0129488798ca2222bfea948c20042e0616f30ee985f4c101a0b7d0481834ec3b960bdb051d98782b1237fe1384893f84abc170918f1485c0c2de663110ad4859dc9dc21ddb05ed85f6ccfc209cb0ee587f2c168608fb053d82fecc0216311b180820042e0616f305e985f4c2f1e2bff049d8272c3d96163b3488c2e0492230b7d04c682f72a2231703049d85cec13961fcb045d879eca7c176118b79831ec14f609cb0ee5823ec2bf61e8b06055c846d8220cad05ed8772c1a762b612ab05b0462de6162d39409558413960d3b0b9d823ec3b961fcb0afd879ecc0231e8b2008d3d842da57fe184af82f7cc6016fe193468df829fc30bdb0ee5834ec57fd67e18b818776c17b609cb0ee5822ec14f653e18fc185a4c2da543e184e9879ec3f96173b15ff537862f1e3320baf0c7ccc3f0555e1840085c0c16ea1f750656567863c5216f3064a82a54156951e18406987863d5a0d4106ae5fb8612ae0b0aaf70c22cc18aa08a4a770c20043c520b11044885ab28dc30cb90f9c85752b5c317d10f585ab86e5c21626a570c771496c172e18b0387e9aa5c30d6b2c709f38285c32cd51c745f3862de60d6b04758272c18560c7b0f7d9bd8289c30b7d35b05e3861a621db0ac70c272c2c2628c2a470c2a8c2d721eb90aea5838615b21ec2a070c340c11fa5180afb0cd46c11f56f618f6993d8613260c0abbb0c20042bf216f906109ed8616c20b80adb0ca97c2bf16b618ede8240a96c30bb906025cd8618021f030bdc87ee418821e4306a88225c6b461db0aab0c76f412060cfd3c505e5863c221f2eacb0c355c3e0e16c6a4b0c7e1ce84209070fdc8cbba82c32a2f0fa8876c2bcc30c01049487d442cd21f4704638331c180e160704838289c134e1e07062085ee48e020804ae30c57a42cd16c618400878a42e0616f304c985a4c14a645a1049d834ec2e7609cb0ee587f2c3d960d6b0f75822ec11f60bdb0afd876ac3cf61f8306058d7fc3f7a0b91175f87e44ce820b810f5882ea44efe0a350410828628b4317030b7992a843f06174305a19328413961eab0eed831eca0421fbd043e98404181617d10b5888efc172226fea550c22ec157609cb0be585dac15f66b2133e093f02994316f3047d9900418161fbd3e005e28616fa6e00ac50d04846dd568a1849d9dc84160570a1860087c0c7c820a2d06168790c121a0a4d06205dc862e0616f30edd831ec2da60d4334905ac86a6421e28a590c20d43d4208c4a990c5f44557e0ba8a190c7c0c3c86468136108225a9a431e7b0fe585cecc78165219c5f82d128a430963053187e0ab243160704f35a48619160d12a490c23f41a060b03067e8ccfa82431f873a109fa04120e0a7919775d8863e061f47066390304180e0907051382a5c140a0c0505ec887a284431f030b8982f0c13096c21860385ee440a974218f8182e1c3f0e0c0704838225c3c4e6dc10f215c086106a0b0aa810c5c0ce50216d3065685a4c2e861f82a7e0c5bcc12061fbd2d0059f063d561ddb049d85ac43f22267f0b498294c4efd63c18681823f419fa56c0aee0c7ccc3d156dc185ec828129b8316f30f6d87f6c11f61e2d06058264c2dd969c1958a8344a938316f3045d82aec139617cb049d85dac15f60b0313178d482ad830c7b3f208272c667d7ac185dc87fe2b583160704e35ab0611fa0c0aa560c7a24143172c18ac987b542c8962c18494833443ea2097f056f859a2998308ff0f6f859fc177e44c195178dbaaf1830c9d0638563063c5229df0b79523063b7e1fbf046f98306545e2228a060c30043e8e0cc706038241c144e1e072e8059d062e0608133e408274ab6830b5f0b9f824fc4452163ea9a0c7c6411320c991a008272c3c5608db0fb087d32aa8316f3063d9f90413961fbd047d8302a9283254f06815c50617260c0b0fdd8772c19f57e41863d879ec13961fcb06b585cec4a9e0b02a320c5c0c3bb6093b0581832d44a9e176b0fb585f2c3f960abb0aed87e0c125a0c13065685d0c13a57841843e8be7ab08309f50ba65a10612521ef30b988227418e21fb50b4282e5412096f8185df85cc43fdd7781865a8953ce3021ed2a3c0c5874123a17b104388334415be2a2ea9c0c272c18d563818400878a4112209b7056b876f419324c810581596063c5216f3064a85a543d2a3ff31dc55c6066a360d6aa8c0c340c16060cfd30805fa0618020b870fc38301c120e08070f13974028d031f0313568790c140a4a8197ca8225ae503093b063d8240c1ada16d2be40c2d0c3d155c8184e5824ec1a054c818b81824ec1a7609cb0ee5822ec17b61f83060985ab2e1030c010402877641882080705038301c2c0e0b8704d3876c48e030a8505a25ec06140a0c050fdc89ab2960316ad16c7834eaa6031e11051f58c066fc24301845d8b62c16055d0197a783102da030c41041c8790aea031e110587554063c220a110fa7514062de6093b0b9d8272c3f9608fb0f3d881fac2031e290b7987ef410fa2e5eb700c78a41206087d05d4998062ed617cb055d8df82b4033dff06055a8061b0a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51698f2185c4c2f094169b5648302afcd308010b81831ec2cf609cb0be587b2c1ad6081b056d8d484eec209f9065182ae4bf523640be34d8aa41a055c69869d915242e754c698f1485bcc1916168b04e9879ecad821fcb0f2d85cece5920ab4b034c2b34199a17212fd4c330417016fa9b5a4820029f530cc306895dea63c5216f306058be7c3c960d4b0fb48cf4c3da573a9847d94ea63c5216f305818340cb5520c0b2b548ccfaeb5317030edd831ec12f669c104e9566a62de61f5f1a909de041ad608eb04e5830ac18f6097b0f7d8ffbc13a556a9860c8222cd3927aa9974782bcab55316f30f258292c3da63b8f067958aa62de6177d0fbe8ccfcad8209cb04e9876ecd24164a986aa85c54187215a4ac54c5f843b6168a9862987acc3dc60a22a854c30043e060b870bc38301c2c0e080705938225c194e0c4104828790c3da216390b898b13aa653097b057958ca64f461df6a194c35ac2ed608eb04e585f2c18560c7b04bd82aec3df6381eac94ceb7c2f9969298f0482f02925315c52d145c4a62b8a1feea894ce22c188161298f8e833443f617e298bf08b332bc5309cb0be58ccfc9691762984e585fac13f1662984e587b2c673d7a298bde96302b45308270f5385de4118972298b818330c102615f920e48272c2fd56c298b8188d3c2de574298ee49f0241a056429864e858442c520c713414dd144168d48298400878a42ce21e710f6482ddaff930c011ba0821c4170e1f8706038241c3e8e0b472de4c28a4560e4bc984a483102e79308010b81831ec2cf609cb0be5822ec10361f830bcc857e2cb930c070b0387d1c138e344eb4e4c5bcc2cb6167b055a82a2c13a541c98b8185bcc117608fb060596784cd62165b066185f2c103615f8b564c272c11f54ac9848283612e5930c19068154b26c162095cb164c2b543cc942c9a0588340af9930a49045882c62d9930c011ec3824a2e9931e8d05c0553263f1a1e42b264c797414ba1df105065632612520b870fc38301c120e1f4705a38b3bc2cd15f498bf883292de931dcb2e8453d262e720b80bba4c7884170157498afe82c62ce9309cb0f6551d263b7a09f52da4d72c416056b4986309ed8296930b3b05815cd2610020cc104ec58d263e4a08a50fa087b62ba93080104fc879042df17549840082e0413b26148a2a4c772c3f960bbb0f3d8344c13a57149869082e02a29309a1062058526651e0800a0a4d94243e320899054c85cd4b09209d3063d8272c1ad64a490b3b9378294930801212482a042d025088a124d31243eee0a2f0f578953a9893080128448583c12be0d0104408d002b093504905178257c17be7b08a824c20042e0665890bcc821643dae1f770f5785ebc1202254f06b58272c2e56091b0eed824ec18f608850b6983144132661010b56835b42c056589840095a243e6e160f059f85afc1a0208811a008272c3bb60c7b2af085b4c13266100ab44d1a242cee5088a344c5c0c2de650890ee982f4c2fa6178f1990835ac16d6176b04e58772c2f961ddb061d878ec17966888ac44c59942cbd68898400876f4e4a1708984e5835aaa1137b0912c78e94281134f090fac857e42c821724a784c2004170226c7045c823642df17b098ede8df84117609cb049d95422a6130c07239858c26117609cb04fd5f4263b660b4aae84c28ec3cb96d09a29085c0a9a1317e104f083102aa130b7d0b015942610021e29349896ac498121e8104c0859c43ce216a90f54948241a6a5c090b8182c0c1a76511128988963c3b960b430afd87a2aa4135c093104c572484130b033e04cea3c2cd55c098fde944c47ebd4c098f1496fc42e521f29043e913841a7651310ee5879542bf660098f1987a2a80130ce105e45ffc63fc215e106205bfc6171215c8a7f8c2bc42e4977f18b3496584161567f18600820443bc20c40adf8d4fc412be0b3f2f588fd7aa7e31e290b8185bcc93e208bd0b5e87abc56c2258f069d944443b96174305ed832b293e308010f1485c0c2de661710bcc87e6410b21ed70517824043e0244e1049d834ec1676173b0f9d944c413961dcb0be587f2c185609f30fde835ac3dd61f2b068d82f6c2bf60d2b0b358206c3cf6095b228082ea4637e09d3067e9f5c42c2a0b630f1987a2c146a1e890ee4828642fa20ce0a1b8c77948b617d71860a82be42ec20c510f5685ab416da5971051a92b02b2e31e290f4582ad418ba0be90ae4585c63c5216f3393883254152a1615055a9eac43cb609cb0fe5822ec3cf637e104e95c9c63c5217030b7991ec489c2093b069d944444b1e513104e58772c1106174305a1827cc3f7a0d6b0f7582f6ce422450105d4832b4146a277f05b692b028f6308010f1482c4411226db11faf5cec62de61fdb047d8302c132608fd0b765b6c62e06511128988220c3f7a4c80a2d8c20043c5217030fcc83164145e1eaf05d482b542d120a64af58c34eca2621dcb0fde82f6cabc166b1acf088e3c7a157ab1849d91382b56317030b798774c17a617f30ff9859dc2f1e5330ae58c34ecc1620a5ca658c30043e061dc50502830143f7217b936805a2c62de2266f0f2e834ecc1631dcb051d502c6127666310fee57cc63e8e1668b798c5a243cc94f318b0382c1c14ce0ba72d9851cc62b4e0c672d98c589411c96b3186008304417c20c40a998c78a42c2a08f304bd82dec139617cb06b582cec1a060b033c98c33f410fa0ba8b498c76f4b8614931948f824a2e2636ac10b79544c6946216f2b098c7f6c11f64f610476578c616fa0a8d1faf82f741276663184e5858ea8c630b590fac82552b46309e50fca82ad29463093b0b9d8272c3f9608fb0f3d90042b863443105b182c0c6d1e09d2aa18c76645165643190a89ec02886308010f14824a42e0616f336a882e642f3208590f6b8575c3eee0cf70517858bc1a5e1eaf04d782ebc2f5e1faf048087c042e5e0a4f2270824ec1a760b3b0b9d8272c3b9617cb0fe5835ac3dd608fb0f9585eac1a360bdb051d857ec1a560b7b0ed5879ec13a616d304318764c1326) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63858b798302c172673392280825429b0b09930ac9828c2ab0b7fe90681596162f7a68b0a2c2d661416c60c7eacc2c20043c524e85054085a04135215a90b5b9b4241a3a6e38a742d5a14ed0b0b630b9755a1616c60c3f06878df842c2a08bb055d87aec139617cb0615831ac2ed6082b2642c2f243b9208011d1787a2417020cf11a905a2163c5216f33684822ec15765cf904e585f2c1276176b057d95c1616061f7d0bbe8d4faf60b1e290b79899bc5e3d4b05b28285dbc3dde1e6f067782f5c2dee15cf29fc83474baf208bab282df014eff25501380283474ac0a76053684822ec1396093b27029201447bd4e0585088253aec0b0a1105a755816167e17bf15b08d63cda115a05843e82c0ad40b1f19044c8326487f277f936029f0163d9e0a110f775b0163c5258050f37833bc17ae16f71e2f94fe2b00b700528029201614220b76b802c284415ad5005b3fc82aec2f96176b05088253c159e254ebbfcc573c14220a4eb3fcc2004a7f2550136848340411022d6105a754fe62ede0d6f368450fe61ac616630fb1831fc2d6e172f068798ba2cbf37ff10600517e62e626128bcfcc35542bb21da4b4fcc77244e7e17e905d4547e619a21784b0fcc21cc17127ef9867999be43b916ef98b99857c415e60bc9337cc7dec1856096abd7cc2e24f0315af9a68483002d5f317310bd852be6180209290514858a42c120c0916cf573e611760abb04e585f2c1276176b24a0513e68f7275d8bc7cc2f743fba0b2105c6523e69ed20d7eb87cc7fc42cb950f9840085c0c2f32085904808a2d2def3091b068d8272c3b960d3b3dbc51de63c261e8abdbcc340c3efa7378b5bcc29542f221f04b9bcc340c1606177d199f50de6a70208babebcc7844187d5d7984e5824ec47bd4d79aa80858442edd55798b24859a2caf30929041485924dcf20c07040387d1c61de16690b1382d54b58209e8b73cc24a43d8e0a2714c788a0461dd467984a385d1c180e0b0704038249c61dd52798bbe876cc19e61fdd2e3cd98c412f56c79ad1c85bca98f31703047d833ec15f609cb0ee585f2c18f61e3b055d8274c3da60a130fc197ee61a460b23041e53ee6100217030bba823d417b947b9840085c0c10c660b905ba85dd411ea17830f9b8583c1a020881235c88f7c3e320899045a8953c68020b6b04758272c3b960c2b061d825ec3c761efb325c82f7411e61e332c6051ae62de6093b069d8272c3b96163b047d828ecc9720bdd0fbe85df4667e0c0b0f1982972c97316f30ed982dcc18160bbd052e522e62f8a7621249896282c173533905cc8575c19ee0d2f05d787ebc149e08af3ea885d8c2b9e091104129b4e2e6731e1318df54ce6e4726339b71c8df8286730bfd068c82312ba731f15369cc7664b1414d39bc9c821c418e20d310f188db5af2730b870fc38301c120e0807044b8789c99614139bb1090484545e3180b71cc5bcc11760abb04e585f2c12760afb2d1cc340c1606177d39005c8e610021e290b8c822d4196a57d936ec859c43ce20d710f008df843cc608bb065d8272c3b960d5b061d878ec141a095d0b2e82dcc10061fdcabecc344411ae09d7045b831dc3cee09b7056b858442ec60bd732a882094b1416dd9a1948953a9bb3412111145d7662d6e0a3f061f821fc3f7e08df0edf85cbc1a1e0a7f356c97b64cc02254eaf6cd6b6447bd6ed9845d82aec139617cb049d9a284f5b30afb29f456b66dfc2093ab56cdc5642e160bbd3f209e3641606093b059d8272c2f9608bb05bd91362c9b308132ee051366f3326198bc6cc30043de617190f8c82264196a254f3bc08274c1ad60c9304098272cc5d2093b0fe2833442c461e930b498580c3fde6f8105df835f43e3a1fb105c38301c3d4e176705f38255c143a0b0b259082532e2b30c010b7987bcc87321719044c832d44a9e77812c60835ac2ed608eb3e708272c2f960c2b05df824ec3b760c7b055d87bec3e3a160304e98c53c181615bd0ff18344c1096159304a187f1419a26f810fd882e1c2f0e0c070b038255c194e0b6704f382c2c3cda08d50f86877042f094399a8cc9f6669332093b059d8272c2f9608bb05bd96664f3331f351f4c5666613a662990f695266616067a2906815466681327e40b0ccc5c0c2de609d30f698322c10261f0b058187e0c16760d230be59a262d53316f304f98584caa8209d2b14cc5c0c2de608bb047d94fa4629e0c0b059d971a4189617cb0fa19a26616f61772a44cc31ec45be1e7aa84cc2e0496320ba8a04cc31ec3cf609cb0fe585cec1a06177d0fbe8ccfa8e33080105ae823a42e820a0ca58cc20042f120a190490830f2863308010f148364412d20b810b1082722aa333fd93a64833328a331703046187d0c14b969198fc182c8c1a460bdca88cc33443b326428a08cc23ecef517e198b819cea413960c7b04bd8274c3da60af3067987d0c1a4675e8a50cc59acdfd1721984009e064553e0d8905c0827c417924c198635859aca83309cb0be582cec69bd78198ee49d0a418d6166b0fbe85df4bc5160198b79827cc98d17fe9840c87ac2bfd30d4105c05bfa63c523bef1a0f5dfa612760b3b0b9d8272c2f961fcb045d82b6c3cf63cc8a9f4c5bcc1606361f06815f7a62e7628deaef4c7f6418f21e42a6f4c79845bfd75e98b8185bcc3f066c29045d8792cb90169e9848285a1293d3084d04988b302a3d30c130b098e93a83d3087d2c605fba6125208a706538301c2c0e1f470bc391ba62cd27ae98598821c2b5d308bb04e587aaa95d30ba90b4583064156962e98b81830fc6a422c5f0fc15b3a62bda0b18a674c5a8c2b4608c4aa74c30d4161564e98faa82824a1d178e98b798302c1a2608fb04e5876eaa1d30a7d04f4583a6791a16a4a074cb62c3fb57f698f7e859a2bed317130f215bda62e3a17cca7b4c7c0c3de615e305f185f8c18860a0b31005ada6180e7ee0a5b4c5c8c3f0573698600824a4100e1f470ee383104f9921668a6b4c5c0c2fd60c7b32b4c27e42e461ed2bcb4c5c0c4a9e778106b585c8cec51) (ReplayFast.packedGroup 6 0x7535060987e0c2f8a15d90f498d2042bde0bb90ffc8289c180e1f4724988ebaaea6b0cdf2a9ac2094193a1d9931b2934e4f02a385d0af75c4d6d46a5135a8cc87b4c13a66e3911ef824ec13967635847d9ff52ac6b16f325ea827ccc3324c693f205a8d63c5216f3045e832f4157a2b61049d834ec2e7609cb0ee587f2c2c7608bb051d879ecd06b1ed3281a8274ae06b16150679540d6806a1702b01ac585415e54035a28c9a462ffab16f330cc98a6418160c1305499dc52cfab093b0b9d8272c3f961e7b2ccc52f562de67e1917af9d6a4a34a4168beeada7e43c515dd58b9982bcadbab15bd046882d54181209e8b2ead17e4e8aa1f44bceac5c0c70be16f2b4eac7d242cf216e4b8eade95410bd51d58fe285844acc941d58549856cc16955ed584c987b4addab163905e053b5618023281049455b563e8e6ad5060382d44170e0c70b56ac30043e8e0cc706038241c170e1e070438824c418814cd58b118790ae9ab16690fa8831c2c9ab0c0104038585c18820d490f1e523561a167f24b86ac57e4a1ab09f9046c87d64718d7f55849482e1c2f0e0c070b0387d1c194e3d4d0b345ed563f8a1f510b425ad56109a09a0a5aac24a43de60bd50bea9dfc286ab1f030f798225c12ae1e430b3982c2aaaab1f030f798225c12ae1e4305858250c2e1678e8a8aac229c194e0c070b0387d1c2f0e5da4a72ac594411d176558b818344c3f06268d0edd5e9563b7e0bbf389487fbc147e1f1d0b9887664c2527fc905c38e444b5f174559fbc82e1aa8ab08010b81981542f321f99051787abc3df25055b84a91652c0ab16f32bca91e543be60bf3050a9ba52ef2b09d1327455e5656c20a1512f751e56142a5b153e4a56e5618020929064b82a5c3d2e1607048387c1c178e0cc70b83859a418820bd53e64516562de617eb040d8272c2f960b3b0b3d82c0c1a06478504e957a5692627414b74ac5c0cb3c20c5b0b2d8796c139617cb0fe5822ec8392081b0f3d995a43f0542958f7a82572f92b25ef05818340c2de660192e529f4545f3d44958b7982c0c1a060c8b2c605225682d2093ab84ac5fac103609cb0be5823ec1676167b36a287b4aee2b17033af487e0c3da6351b045d56c562de625ef05818340c18fa41192e529f45613961e4b17a45b4562e0616f30ee982f4c2fe61ff30bc796852b22b0c0739b45a45610360adb388ac57e413f26115b03482002822b08010b358206cdc2b0bc90ee4857e413f21f4138a4518561afa0b18bd0ac205465195a15b90a85dcad42b0c01144587c0ae42b1e2904bd82dec139617cb06b582cec68bd4c15844e88bbae82b5bc90600550569bd20800b20ac5854efc944158bea82c2af02b1f032bb294054591e7015aef483012a02b0a270f138301c120e1f470fc3983029fcb175505855df96cb0a6ee4abf2c78a4bbca0ba906b585dac139617cb0f55831ac179609b1362298112bbcb1e292cf28340ce852173b0ef487f2c3b566044acf2c78a42fd2081932225c79612760b3b04e585f2c3d960d6b250c5bb96deca1e2905d4835ac16d6176b04e58772c2f960c6b061d824ec3eb61e3b05e58340cbeca080104b69c3941b120b811797820042d92094104ae5c39610021dc9041e9dd9414420b8cafb2c2df415fd6f658fbe87a248591776597e982002aecb0897054b91d96180e090705c38331cc1814b65864e98d92e6cb09c30bc254d9618960cf2b1b2c3004104a1e111c748225c152e1e9706038241c3e0e0b87066385c1c545e716586388cf04a4c96165860087f1418e2087105a8858c418817665b6d2824a2accb0c9d0be68239c19ce0c07048387d1c3f0e44c0a932c5d4418816265add2824a284cb0cd10b89831b2b8cb08010b8185e6418b209010f808573c162a1fcf0578821542e4a169b0ee5824ac14d60d3b35525be9618021f0316478301417b2318aa3d2c5d8c2df17ba58bbe8302ab74b08e706738301c120e1f470fc3859a4545e7ae8aed2ca8bcc2516da58fa382f9c2cd20b310f7e87fb28b4b0cd905c05e69613961dcb044d85a6cba8971a5849682ab2a34b16f3049d82cec2e7609cb0be587f2c11760b7b0f3d8df8419e60c4b0f695aa9619c2273ea552d8664181572a58602831e410f26d00a152c5ed42f497ca585e282d12b94b16f30605823ec15f609cb0be5831ec1576238f26b48274ce4526c28a852c7b2410ca0ab4a052c5854ba497f258f818290c2c860a7729925dc9612521f470ee382c642cd17b25849487d1c18ce166905ea85b92a64b0b8f247c58c962e0616d30f118274aba4b08010b8192314173217990fcc8216418b215d70b1782ebc2f5e1f010541958942ec20af9040d85f2c16767a44ab12c573c3c526f7928cc9ade42f8a54253d2282cec2e7617cb0fe5859ac3b560bc904b4826c2a84b1e290b79856844cde093b069d82cec2e761f3b04e58772c2f961fcb0615832ac2f3608fb0bfd82bac2d360bbb0afd82dec3b56095b28e2827cc2efa65c5051a82da42d624d853e84597162de60ab504a585b4c1a261f91043e8f57aa38b16f306058ccfc3caa0ab52b628274ced8b1f0b057955b1610c660090b7987f8c3e161f25047987f3c10e60b150aec835542baa0a050fc28289c2c4e0c070b0382c9c194e68c5848287a12918b16f32da295d14f48a0b0306818da7c18fa177d1f0f82f2aae8b17030b798774c17a65344ada2c24ecca8a09cb0f658da7aa68b7a4504798da7cce92097aaea2c289411496d458b7982c0c1a060c7d130f5951610021e29049d82cec2e7609cb0be587f2c3d96166b0ed5826c4c08a0d9104b482e042c421ec8a322d7e14f48b1e29058189cfc2ed2166b04d885f2c2b5542458f0882f5af88b0b77060a920a2d88b08010ee482f242c425fe8b222d81143b9221ef0ad5561162c226845aa808793a908b6a050bb19fe12a08b17bd0f0158116163a1eb0a022cacfc3c517f85a2c292c12bf0b093b0b9d8272c3f961ecb0ed59ee128f0b0c8b17cf5ee163c521eb104d890c642ed24208a9c2c2e342fb9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8070fa38569c18ce0a87065385d1c2c4a312b0fb28592412921fc90b34831041aa20bc0ae2ec7c0c18a609e316e58565c3d465308a22ed6784a8aa0c5b33a49bea290bb08f931ce941762b424e05064c997e4140e0d070b0382c1c14ce0ba70b12823943eca09b306449fbe2e73b38e916569acc2c73b749d378e93674bb3b1ff904ac8aa329b3b1f0306298289c1a4e0c0704438225c8e621f971c74826cc3d461f5f05718250c19e6210b04bd85dec129e09cb0fe5924c43d9608bb0b6d8a2cca82a56f4a14ec5874123a0d1d066f98d943ebd749d8562827142bde1dd505dc9bc74545e28b3384ec338c71d208e3044b88e8c180e3b58b78ec7c0c18a61f4704638331c180e160704838289c2b2e0a670ed382a5c3ff216251c7482f0c11ca1ea3057155476de9a5c6d0faf834749bda0d39043c831e4177215ef056293874bc3b094f370ec3264f8d94e1da4988a2cc15326c1d058f9e87616c608152cf08316c2cb609cb0be594d3416f60b3305795b076180209290f81919e4829a0a270b138249c180e160705838201c112e09c70fd38345c18821e4304a194d341396093b3e3682c0c129e15bd3a0a85824105265790b2494db43dd21668a6f6c3014144e16270f138249c180e1607048382c1c100e1dc705938319c12ae09c7065387e9c3cce1747068b8a8bc51660a9904e29e9b412527c6d04a79d054d2da44ed05aa859a42c921f650f52820a289db0c01049487bcc2ffa097529b685b943eca08290ba582424134a1609060482c2c167a0c410b348262c147a0b190f989a312a6db0c01049485ff43f920b490b2482524167a1669062085f642f4a175d21365a5b612521ef30bfe85ad42faa0bd50585859a41812082905b282d24174a0ab3059e5e9b6163e081505b1967842cb617cb05bd9775284db0ad104f45f1b68e5a452cae36df0b4129e0c9915179b0b4e45a0a270b138789c180e160704838201c3d4e0c67044b8329c10ae1f870f3399cb4158a1f350af787754177258a1066f85c0cc15a0d550aec825d4f55a09431b56876f412760b3b0b9d98c04139617cb0fe5822ec16f61e7b0fc1833cc75d609b3066985b943fc678ad0bc25eab63e061ef306298790cc95a0c010f8182d443ea278ad06209ec943c621da316a6592b62f0a098b04495e2b61802092905a887d44188217490b34582b68e6209b32b96833cc16f617cb059d8dab2ae5b1dbd318059cb6bc5a6b2ca396c58546fc22b8f2cf05acb62e0636732696824ec2e7609cb0fe5822ec3cf639eaa696cfd7c6d5a16df11148337a8a5b17030b0a967844216165b0f2d85f2c3f960b7b0f3d8ec52bc5b1f03069c831e417721e430af78250ca69a09cb062d85854b3c1722d85028301410f20c7913565f0b69262582d3616c7874123a0b1d0b6f8337ca02a782db9a683012b05b6fcd0562832d43e6a15ef3c9c8aa641276754d059d5bf36f79a080706038289c180a414d20665ef362e0650cd05138589c3c4e092706038581c120e0b070f4387e9c3f0e17471e0d9d054c99a0a993ea682c7cb29a0cdf0ede82c0c12760b3b0b9d8272c2f961fcb045d82dec3cf637e104e987b4c4b1e0c130b6f87e0c1aaa15d92dc68348c2f4a0a330bb9593361802734d1b398b9c4d19b087106388b324656550cd86028c3bc819b0b1f3ea682a64e6996f4d860087c0c3e8e0cc706038241c144e1e07054b9ca941409734d869c99602a69b1703045d88acc44097d4d840a9678418b6165b3aa6c272c2f9608bb05bd8df847d31594da33c90534144e0c070fa3924c4ac99414d8f8182814180a30ef0fec831e47959564d8600824a4100e1e870fa38771c18ce1f1718779d0542c4e160705439be3410521609060496e34188216690b6f821e47ebe23e7049d857443e6209cb12c6857badf1b0c0104948592412921669062085b4449dd5b8d8600824a42c121fc90604831042cd2087904589ad52db1b408d0faf9c2343d9615cb04158272c3b960c2b062d8236c12760c7b04bd821ac3c761ebb2cf082c0c1a061ed304e9922343f4a68b50b8182b24b11a748d0fc187d0c17ea174d0f6e85dcae91b17030b468348c2e9a099d041e562361002082106245223617ca0b9eb846ddd94a82a543104a75023671d20897054b87a5c180e09070f838251c144e17a7066385c1cc61a0be53a8682e7ac61b59e1062d8596cba1b09cb0be5822ec84e9750d8b0a82054129e0b1f249896436180215d90ffc821e418821609325485d9410515e0daa2a879bcb56a15bd0ede8337cebea09d3063d859ec3cf609cb0be587f2c3d9608bb056d8796c2e7656f52cf08340c7ebe1f5f0f72835f42dbe171d0be298d9417ca0b9f066885854102a45b504a782c7c3e2609110aec919e4ec420a0524988289ccaf20c070b048302496aa7368bafac7f8ccdea1ed3063d859ec3cf609cb0be587f2c3d9608bb056d8796cb3c21ee52b7a956d43ebd56f5aa8c82002cdeb79750faf9dfa41a063f5f26ba8f7c411b60cdb056d85b6c13961dcb0be587f2c19561deb058d85eec2f560a3b05dd856ac2cb6177b2cf0858542e060d0506898220c3e8608c305c982f94100208150bb98337412ba1ff10500835042b7209b11901535d61176216904e587a3411b60cccbcbad59d4117609cb062d967843dca0be505cf85854102a094f058f82444aa695675beda8340c7ebe0d7d0b6f85f14f8ea59e10b2d85f2c84eb0b7b1f4c5f1d63dca60751c7482a5c2c2a0be522da8241c129e0b9f0f6882744198e49312dca581d612520be505cf85854102a45b504a782c7c3da209d1048885764ec420a052498859a4144e0bd52c8a5f6d63e760c2b04ad967843dca55b58be2833448b6b161505f282054129e0b9f058f824441aaa15d90bc28229c194e0c070b038201c112e16271c748c3bab56b0b03049d85cec3e7677e904e587f2c18561f5f045d879ec12b61ed304e9967843dca7f35345ac5854129d48b5860387a9c2e6208c4b05add884545e58a0bf9ac24442e060be5040a82e7c163e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc410f1885ee43b6241611f9682a14518946e38eec9f8a2f5c71e29043e825a42d594ae385c0877d43e9952e386639d884120e0a971c745738edf5270e2b671d84a419a245f90598824149daa3c8f0faa9ed542e260938b871c34743ec65454b071c31ec2cf61e7b04e585f2c3f960d6b0b3585cec8ec77dd506815ed8eeeca7dd4adb1c33742cb96b638ecc85c54b1920870a9b1d2d94162a436386029a85414095d63840391d943c0d4d63849d9c79413961ecb152f5158e125215e90fbe859a4dbaa1e02b8b1c300412521f03053a87ad4122a222905c385e1c3f0e0c070b038241c100e16470fa38771c104e0a8704f38339c3f9a084d0fc68310411921e430ba8820e4178208050fae82c243ef2086d0b3485cc4d9d15fa384d6827a2df470c7b0b3d8272c2f961ecb06b5859acb7472a5f37f45ae8e15a60c7b2e3e859eaa7472a8f0f1458e8e10021e290b8185a04162217110fc196ba42d6165a38512832928b471e290b7992a8c3f2a6aa30ee5826ac3f360a5b069d829ecc08a0ab5068187fa41a9615d50422912542da56aa38b4d8d86295471e292e9182ea4c64609cb0bdd823ec2ff67b79069d85cec3b961fcb0f958346c3b5609b130229cd442ba20bd1040c87fa4179e63850eea82ee495c20a27060387a9c8e6208c504d98324c169563238f1487aac12765584ae91c35ac1396172b0f55824ec13620d030581825443f7a58c0a491d1914afc9712385b1830faa24715cf0f089da1282470ac50b6287b14196a0b350f9a8234c8f8642230aeb8573c179e0b630eea82ee4c786172ea111d808cb046642326618344417ae70230feb5908e12ee1e1f381187bbab0470cb706b782fbce0471dd505dc90f0ac0475fc306b782d8cfaf15fc385b195f0c998642450b5b55f0e18fe1e110f7751f0e19ae09f70b7b82d8c3baa0bb9068798f0e3c2243c38600824a43de60c530bfe90484de9a4ae115178289c2c4e1e2706038581c120e08070ad38319c8e620ca70f3387d5c2c4a1f653c56876c43e420d310620859a43bb21f550bc2825d42e96098b0b655330e1802092905b18798c18c637e1045d82aec2d7609cb0be587f2c18d609eb054d824ec2ed60c9b15b082894a4867d43054885a442fae083725708775417726520bea1d450c193e176f2b219d884824209333614973e4160608fd3d2192304177d5143af219990cb9f27a4305815790eac860933361485df4b9f15643b1a482002cc870a6f305a82a7af4871e290fde821f494876c293921c2bf4175152438ad09f10c9af26844be21df754b9f15c438f1485bcc3b520c95054a85a543d2a0937059b87fdc145e095f05ef85ca419521df305f982c7c102a4afd25c182d8c2ec61f5f0f3787844aa394b83bb7e987f411f2527d04a793ff43b3255830faf85844b90555838b819daf4b5066fa9348a85f2c2cf61ed323418272c11761f83069182c8c19e60ccd0bbd87f2c2db546838bf58236ce2295a838b8187b2c105609cb0615831ec12f61ebb12055720ea90676bd32419c20c2bdd5483869c8941ac907170319f387e0c117609cb04bd97752e10717030eea94c0c100e5cdd0603826cc170e0cf304bd82dec139617cb045d859ec3f063aeb0f6954c0e10020c01049485c0c98060c070fa38569c18ce47310b12826cc3eca0cf30b248252412f60b7b0bbd859a4188209cb0be587f2c1aa20a410f65822ec2cf60c1b05c087e0c13a61ed330a487f8c75d609593faa5300e18020b8720018310416a258a92ffe831c42e620c9d0b6f8963c19bd400396648b9c410e15ffd85a88f94418e14ffd8600824741a3a0cdf0faf858443b32390905c385e1c3f0e0c070b038241c100e1f47054382d1c4f462a8d047882564105209493c5683104121a0bc0b0fec79bcaa3a4efd068e878443ebd4efdb70e93812edfb0ac50f62857bc3cde1dd505dc94174aa394afd8f818218c9cfa4bbd069c8568cc9fa0ac50f62857bc17721e6eb27edc0f4dc3a094f2dbe879bc10f20bf905dc857bccefa38e91a4082a5c120e0cc72498885aacefb1f5f3d0e85c64ad795b7d860087c0c18a608f916e582f0c3b3225070f718565c3b2e0b9706038581c120e08070fa38209c112e0a8704e387e1c182e34db06208b33416f14e7d848e83474853a0cdf0faf879bc3d8a527d04a785844a8f9527d864c9678418b6165b2e3ec272c2f961ecb3a3eca97c8229547d86008766472120b870bc387e1c180e160704838201c3e8e0a8705a39d054551a1dcd04ac89e8c19a208f105e092f2410514bbd8b8198f742d6a15b50eea85f5417aa15ef05629c0f4dc3a094f365e87d7cad7a48bd19f39daf43f0630c30f5d85ce41856216904159bea2ed7b08d9174655af63cde28b3154682a64b3c27a1d062d8596c139617cb0f6582b6ce11a6114b65ec2d34b17a1e6f1c748225c180e0a272ece562f6917a0ac9205e522f6153259e12a2a998a418b540bdbe1e824a48a7a0c0704c387d1c164e15a706338595c2cd209050b12934f415ca0949351e85e1c2c0e0ca7341e534f63e061ea31a47824f412e5453d8f8182e1c128e4cdd1e0d8231c198e160704838361c14ce1e570ed385894d47a17c112ab82b943d460972b51ec300418820b510ed8831c4113a0cb0be1ec24a4100e1e0706038241c114e0cc70b93859a4120a683d954682564f6a9703d8ad093f74e73a1e6f2a2a832642c22094ea7eedb874129e4e050f818314cb5f2080706038565c3dc6084304f158f763e060c53242e879bc3d8a41dd0ad0951541932094f0b0896be4b8ba080704218301c2b2e1ee2a0eedcd74c61a1719064c8253cc9ba4731060382e1c128e5cdd266e8231c198e160704838299c3b4e5b30ae6ec281c9e620d06a66ec3004e82a0bcd3466593762e061f0304d987a8c19e62dcb04bd82dec128609cb0be5822ec2cf61f830f698324c75d616930f4982e1c2dbe48b50af75cd76180209290f818314c3ebe6e1d04a7911742e325c5d042182f0c13861dc30f718565c3b2e179706038581c160e) (ReplayFast.packedGroup 6 0x15e90fea82ea4ce9617bd042a82fc414824e54b3a5c3004100e1ea7062085ee411894b4bb414820a2e6971f0306aa85764121264730bc28229c194e0aa706038581c120e080706a38589c10ce1ff92c868568c6c01414b8ecc8ac02fc970c41048287b442d094e4b85138249c180e0b07040387d1c2e8e5e94b525c279414494a4b863d879ec13961fcb3ef45092e2b42545534225712e2de60c3b063d95e2c13a60bbd0f8587972f09716f30f258312c3fb9484b8b818274c3da628bf3cea97ee417255f8b99d1828eadf175279060553e2e2e2a6328bbc5d05a412f5578b8b81830ec3b760c7b04e98344c3e8608c304ae54e2efd1636acb1c5c58548215438b849d85cec13961fcb045d879ecf215558ba89a9962e116a6dd8a2c5c5c0ca3d216f2acc5d6c2c13a5698b8f7985a142f0a0975048287c4ce0417e8b8b8185bcc1276173b04e587f2c117608fb0f3d8274ca3d21ed2a545c2c0cfc82093b04e987b4c139608bb3b1a5b22e12521dd905ec87c34111216e90f365e22e1802092906388dd04170e0c41060382024be617f0b86009342c3e056f0bae7187b2c179662b304e585f2c12767ad8ad85de7543da56b0b849d85cec13961fcb045d823ec3cf628beae85c7e1c718217cca685c2f0c13820938aa85db8e447be51993c85d8664cfa9590ba48585bcad2171fc522fc5242eed8a75a8b885c5c0c2bf279691b375042e97aa5635300c90c02dc170bcb055d9dfcaec17176305795582e2de6097b06bd8272c3b9608fb0afd8302c2caa4778b105c7c543b324c14be05c2ccc5d595c0b8f148df8418c61e632e7c833f411fa0ba9063e9b0a2d0170d6b0bb5823ac139617cb0615831ec15761efb1bf08a2faefe7238f35f955fce18c61e6306819efce2efa6c28adf9ddd94ade96bf3952f9515297e761653a6a5cfce91aa1ef2a9f9c5bcc1ad608eb04e5830ac18f61efb24f95d7ce2de6093b0b9d8272c3f9608fb0f3d927cee2e60c0ab8f9c3004100e1e8728a4507cec60237e1045d973e413960c5b227955bce3c5216f32c898da7c3d960bcb04e585f2c18b6093b0bb582bec16060d0322798302c15fa40a505d4513ce3c5216f3063e92ba2d1e708010b81836042bae1faf048087c0413065fb325b99f5caeee71ee5048a82c54185e1fcf21b8821549fe14b738b0a82ac416c60ce13c2950dce3daa0a44beb9c5bcc2f8a407306059c5ccd2e61ee5048a833cc17660c2eb4b9d11cc2c2a6172b8b9c2b142b261ed2b0b9c5bcc179e0cf305d9826cc18960c2f3f998334c3baa0bb90ad087f8c878676213218835542bb20a270bc28301c3ea208073c569ec92c8e751f92239c229c194e0c070b038201c112e162732fc9be9280e716150f1982bcabf6716f3043191ecc1816161533d9c76cc19e547b38b79827ccc7661613354c87ef4166a6008b1d9c22bc3c5a6eb326d992d942e5d4db38b79916ccab6709d30f85980d28b670ac504e287cd417260a8d0ba6833b4df260bbd310482e742fb96eb38b7987b4c19a61f353b6259ace2d8a7338a359c5bcc13e60c4b0f698334c2d8a0d12a959c8e8c3ff162b38b7987b2c179609cb0be5824ec18f60afb05818340c19a60c8b3dd25a2ce160641e906815c2ce1002170305ba85dd42e997f338b0a9bccabe671fbd3c205bccec1c6511337899764cf6660c3f39495ecce96660b9905979c862966751d3043187b4c19a60cc5056287b14138a72330aeb833dc2c5e0d2f04d782ebc3f5e4b9305e792d94e73a38e904578225c152e0c070483833cc170e0cc715178f3ac155e1db329895c8cebfa6721906ba832dc121e0b5f0b9f832fc3d7e0d6f05f792d94e73a38e90b1f8225c152e40e106038241ce326093eafe9c20042e06093b059d8272c2f960cab0fed859ac3b926f93390c835d42eea1f75065b8243c16be173f065f87afc1ade0bef39ce82bb471d27993049f5c74e545e0870a8e9c20042e06495306ba82dd42eea1f75065b8243c16be173f065f87afcaaa60d6f041287844ef26093f306982c0c1a067af93c0c87a248f26177d0fcf8334c2da66101048a9d54c824560d3849d834ec167609cb0ee585f2c1ad60bdb0b3582f243b924b533d7c87e7a96a71e29048a87a2417520d690578825a43e3e0aad3aa9de0542c7d55538f6285d8c3da545538ede82ab4195a091306285254ef0a60b0306818fd7ce4320aaf0aeb833dc2c5e0d2f04d782ebc3f5e4b93041287844f0321e290bf49114cf5f247930bbe830bc19a616d3308097e4c82454453848a9d04af0a7093b059d8272c2f960d6b0b3582f2498261dc8bfc9de4e479d55f93a209822badf2708010b109e04aef270b7d1faf903a411d94793bdbc9125413966b93863589cfa972708010b8185e643f3215cf0f6282be2bb2717eb040d8306c139617cb0fe5835accfc57993844b82a5c180e090738c9c2e1c198e2a2f1e755064ebac650152e4994d8add2708010f14824ec167609cb0be587b2c1ad6166b139782e02e527172f3c0c87a24892542938fc19f24e2b660c0aae49c7a5caeca1f070b83997e2a92749133e89973e2892717032049973e46fc26913066982bcc2f66293ea049c5df42bba49c134895bc4e12f670893df15dc4e2de6093b059d8272c2f9608fb05bd8302c14960cf2a989c5bcc81c21613244a5f44e3d8a491312f7822ec157609cb0be5831ac2ed67dd4ac89c2714924569139bf0833ca92271ec511c795152a2277a1306b58272c18d608db049d82f2416060d03250987e743e997a13a9099c84ca7456a13b564824ea942709dd3c0c5c84e9832241ea909c340ce8520b3b0be5859ac17924c138b789504ae8277af906175504e3c521e8905d45104e104a7814bc09c78a43bd21fd0b409c5bcc199a40130f2585db4bfc54013ba148777419e55fe385c985eec13960c6b049d9f752cfc70b3b0f3591d8af7c70b7b0fbd85f2c18560b3b04b591d8ac7c717fd0b9e85834e2c55de386009e4e4ec42643105138589c3c4e0c070b038241c100e0a8704e38305c8dc6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df305f9954743cdd717b8f9a9b6eaa2f70a1523d2585ee12264350a0bdc76f416060d3b0ee585eac17b60a3b0556859743f221ff0ad3dcdf84fe556a7b85819e90c1a05727baadd8953aa4f773bb060382e1c128e7bbb04145b1ee10021e290b7982ad414aa16552c608302c3b660cf304bd8272c3d960d6b0f75858eca1316fbb847d82bec139617cb04bd82aec7d317bbb8fe2831c43ea20b5123d55ceee100e1f4730dd58eee177a17bd06058275417516dbb849d97434167575bb8451833caab770d6b0bb5823ac139617cb0615831ec15761efb272d586ee12521fc506aa9c9ac3f0e090705a3858a410520d3d0b249e2b4e9761668a55dc30043de617fd062096eac1262084d0ff68332c17f974bb8f7985ff418e2178704238581c160e09c70fd385c5c12ce298f0f3e85e2c1b160ba505b2825d2ae770b870bd390a9444517b3b8600824a4c6ca38e90b3f8225c152e1e9706038241c3e0e0b87066385c1c10e20c71049882cc46765693b860089d0c3e05713b8f8182094690238e9380a5f8ee13965e3b847d9b1e2dc77093105989b322ec771ff105ae558ee18920c3cb31dc24a43de67c3b0b348302411a20b5514c7825d42cfa4414be1dc7bcc1662164905ea82c6412ea15fd27f2510ee12521669394d87f543e264ac8b81dc5bcc1ab2589b2d18878142daa66b3060553f6e2e061f0339ed85be412b208d90bc287e0c2e264cd4b9edc5c0c3e060d39065c823143f061f9304a18790aebb7091d29c55576e2f8e08a736715176e164e172706038241c170e1e0733f88c602c3b71e2905d482bc410aa5cdb3fad87d6411b238c704fc883ac2fd61feb0b6a8272c3b96333f0f9582bac9ca95cdb8b798a97c12c21ecb05e58272c2f96172b06758316c15f61651047482ad418fa576abfadc57e43fd6081b060d8772c2f961fcb0b4d8596c3cd650a50b9252d6e1ad6176b04e585f2c2fd60bcb2db08a97ca1a94d5b840085bcc13f215f90ee4831ac13961ecb0f75823ec181609d5055a828648c627748b72dc7c744dd54e5b848e9226cef01565bb7d19666ca4b5465b84948229ca2aa0c07059897cc2e4b71731364d5496ef73608013a2d8a97cb6c209f905ac93d22e8b717030b7987b2c1796082b04e585f2c18560c5b04fd82bec3d760ab50f6a8302c177a1e13056987a2c3d2675e0bdcdc5c0c2de616553f4d85be4b6c21f3905e5820ac2f960c2b057d87aec18161f830ac98284cd745599b8bf58306c13961fcb0f65835ac3cd65ba2bf4dc5d642e0a274f056953a6e12521f4716e955a6e100209f92ea482994df5208213f5552a6e1a3a6f0ab94dc24a43de61f4704ab953a42cd15c9b867882ea2d93709290668917e4170e26ed060385ea45189589b866a82ce4649d489ba2c58274ae1371e290b7983254152a16950f4a85ca419521df305f98a2cace37238f060a9524c3d766b1b93a38a97a96371e290b7995c14b9f1631bb8358207286371e290b8185bcc17060bd30be985fcc3fe60c7f05bf83474deca5c1b3b0d9dd943d960bcb04e585f2c1276176b3c0d5d86e10023a2f0ee49ba4c1a067dd504ee835ac2ed609cb0be58236c17964ae2ae0dc78a418d6166b04e585f2c1ad60b3b3c0dd68141751581b84e5831ac3b91481b952f93212e0370c7f068e9b452c037093b059d8272c2f961ecb045d82b6cb7e557eba4d5941aacfd70929043882e1c180e1f473fb49dc92e7d761310b7954fae83d60c9911ef824ec1a7609cb0ee5858ec147649eb0b2e85bc4b3d7340134f5c7df4ded549eb85de85ef468022f9f37b5507ae169e75510fe2983ac2e321f19044c82a64196a254f1a0082dac13961dcb0b958776c107674eb049e834f48aa644f8ba75d30548ed6093f0b1f9052412260a530628823b410060aacb075d1ae447bd40eb85a69c48afed736ad16af96d02ded71e890bee53dae2f7a2f9ebbb5c2a64a681576b8b6a8302aced7756b0f1451dae193a22eebdb5c78a42de6489904e987b4c8cd61e1304c98302c11f609cb049d9d5ae16060d030bde8ce3a8ad70cf30579965ae1a661e332149525ae16060d0305de9c4c2c2d709290f8e888a4a75617a90468949aaecd70b0305de85ef4573d466b84e98784cf9c15a6bb8b283002d4d71f1d1675529ae2e0e40aab935c7f148155526b863887e1c120e0b470b14828a41a92788aba35c2344f181546b840e8770c7189446b8fe28dbac19a217872c90821b2e0d735a305f3541ae180249e9186f830b2ff570c011edc8e3a410e21e970498944a2cf57084b05fe51eae12921649276a56eae1802080705f38f8bae75759290b1454eae12520b870fc38301c120e1f4705a3906aaeb5708e706738301c120e08070fa387e1c815549ab864e824342ea25d0b0638506ae7d7e1668bf55c200417023a0d047053aae125208e7067382b9c7c7e0c07048382c1c43be1f470fc385d1c176234ef0b34572aee156424ab655d92ac3e054cab8fe082862e95716e706969d992c9570bc30ee182f02f1570b0b0b7e829cc2f260acab855c5684a8aa4d78b055c2d44dda940aba5f9824a2fe5709d322c587b4ade57638b3f459aa64d165572ba4b09abe2ce577b2b0aeb9562af6571fc53c959ccace2694b2bb5858fd7ae657170305418293c879616f3059d85cecb8d217cb0fe582dec3cf655b2bc95c20042e0616f305649562c2f321f99062c858bc135e0baf0fd782a0c115e58cb3c65823e4eff21d99066890f2c2e765c690fe5827cc3cf609d30f6987f8c15161f0b2fe582f3cf42a7dcb0fe7835542bb2734b323992d94dd955fcb8fc28764c155e222905c385e1c180e160705938329cf42a09050fe7835541b0943cbbe3482c0afb9716f3059d85cecb8d217cb0fe582dec3cf609d3054587c2cf42a0af30fe782f942bb20c2f27259eb02dd9716f30bfe9e3a419160a8b0f8582c0cf42a0b3b0fe785f2c2bb20b7b057982f94185e0bb9046e87fe4167a092705838345af19770cb0ae75632e3dca1f150b7c8573ae1970a150b7c5432e3c52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd7045d87aec13960c2b04f585fac1876093b063d825eceb52082b04e9833cc15e61dbd060985ccc2c067549040685904b6c56dd79f4c85c0c12f60d7b05bd85dec13961dcb0be587f2c3d961e9b0af582eec2cf60c1b04e987b4cc5ae0c130fc18348c2e4616652ea482e7cea9209252e2158b5e180217030f818337c1a2636eb04a18330c170e614906039faac100e1e87044b829043c860c4116648293448ae09a0a7abc5c0c4bde55573ad48272c11763e9906bd82dec2ef61dcb0be587f2c1776167b060d8274c9f5215f8aaabc76f42c0676571f4c85c0c16f6177b0be587f2c2cf60c1b04e987b4c13f20c1325b45d95e10021703045d87aec13960c2b04f585fac18760c7b04bd820ac2bf209d3067982bcc198617333aa49cd243e825b62ac2bc23e49c0a1f1504128a2cc169a6a97173891a5cb52e34990be09665c117609cb04bd833cc15e608730b9982e7c163e551d1c748238c152e1e97349d8241c3e0e34810663929aab32f3e9905bd85f2c2cf609d30f6985c0cf2ce0cdf060987e0c2c463aeb13568d2028d2f1e2b119d82caab52f33ff04005aa5e732e29353c165ca5e3c5216f33c3382254192a0a950b4a87a54126e0b370ffb8303c3c5e0d5f04ef8777c2fbe17290654877cc17e64de704a79f1b42c2a0cc5056287b14138a15ef0f379df9cea2e5d17058a82c7c2be227a2ae8bde05cc22e77650faf5d45e3d96082b04e5830ac12761dbb063d825ec3d7636ad2f235845ea5c62a2f270b8dab4f2ce0cdea70bc5c0c12760b3b04e585f2c11760b7b381a82bcc2e660d33058f87e0c2bb21fb3045182e7c4396551d0ffc92a0471d17817b77c82c7c2bb26dbb30fc8dab47ebe0b9f066f85b7c177250150ffc5df9ecbf21e1104038781c3ebe0c07048382e1c198e2a2f300d8dab47ebe0cdf22fc85b7a9bcf0ac934f396b9c2b425e0d0f62938143cdd69e78f7287c542e2a0d150f3782c7c173e1ec52a2a9daf4551a59e1067c8316cf5cf09cb14d656b9e86ce093b059d85cec3e7609cb0be587f2c18561ecb045d82b6c3cf6095b38bd967843da60be5050a82e7c3cde17c5317d93d9c3ebe708d1ef853d9e71d20897054b87a5c180e09070f838251c144e17a7066385c1cea1943679b568337cb2ce0cc50f62827143cde1d99384d9e59e96ca58a0acb3dc59c3cde0a1531865c59e11f24667046e98c34bc1a0be5040a82e7c163e17c536c6965328ccf1f5f2a338272c18b60c7b055a87b4c13a60be50ff182e7c2f8a62fb36c699bd2a8cf1ecb2f0682094e11978678400878a4964e0a710b38879c412e20d71066b823dc101e1e0f0b478363c3f1e43a729c590e2cfc760c7b2e2587b4c98f253e8a1d3c3314158a1ec50f1a82cd43e6a09f70b7b89e8c3bee0b1506aa85764a14e0b0306818dab4177a170f066898a9c13960c6b28e3857241a1e550105bb8d204193a1d99063858a9e2de608fb24b594fa41816088f052585cc4a2aa0cf30bc282dec3fc617cb0b3d8334aa14f17030b79824ec167609cb0be5822ec11f617fb05bd82bcc3c660d333b8995c1a964f08010f1492d1c1a220b110b888224411ae09d7069b822dc3f6e0c770f3b85804160244c704db9609c96561f352513824ec1a760b3b0b9d8272c3b9617cb0fe5822ec11f646c6a513c5bcc16060d0305de823f4e7620c0b04e582bec3b760c7b04bd85f2c15765e46ac13c76dc9b8e4dfb3f03823e43dca161505f2820542c6e0c3721c596f1c2d6e545125b29104ab78f5e3b04e5878ac3d5608db063d97bec3da61f61371c8f7c29b8f0cc50f62827143e6a0bd70f8e9ab1ca38e09cb045d92beaa38f17030b798236c1276097b05818340c15e60cf305de9a61a8d8f0bbb05bd879ec810d6ac78b5b92d943c22413932a882c54186e1733377c980d419c2177b0fe582caa898f16f30ede94e2c6d5a4c810f9a824ec1a760b3b04e58772c2f9608bb047d82f6c16f64ee105799a44c3e167c92a5a3c5c0c2de66a47244c9f664ebb636ad0f1a87cd412760b3b3b898272c2f965cf9047d85fec16f60c0b057990754fc8f0d330fc15791e2e0616c50f9a82bccd2260d330fc18344cb48f0d2306695a91e3c660bbd254582c0c3e6a4d06a123c5bcc18160a4b0f2587b4c3e6a0cf33b89825ec160609cb27b55a11e2de60cc5056287b14166a1f3505e78573c551a0cf3057987c543b321fcf0f198576418163f2d05d994e1e17720c2eb1c3c23ec3df609cb0615824ec11d6676abac3c33cc15e60c4b22c3c78cc181579878bb582bececd56987869985e7414964706a8c3c2d243e3a222905c385e1c3f0e0c070b038241c3e8e09570fd382d1c122e696d041483024dc7667eaa143d921c16160835042982314ce960bf91d1e5921e180208d50f8985e143bb215d93645831041a920828a043c5bccd2260af30f19834cc8d660c0aab83c7e0c83aa0c0aa383db0a43e46174cad83d83a415e56b079b56876f413ea093b069d8272c3b961edb05ed9c6929a0f7aa9059d5d41e12f60b7b04e585f2c1ad60b3b33b55a41e2e621f1d318d9b96aa20f15a10f089f1142ded7e078b8185bcc880e0b03068196aa4b80e09cb063d825ec13a61ed3067982bcc3e160d230fa19dc52b80f16f3045d823ec1816088b13c798662880f16f3049d85ceca34a09cb0fe5822ec11f61e7b25525ffee16f60af2affdc78a42ec637e10f318318c17ae0cef0b7b822ec15765cf904e585f2c1276176b058185ef4177a4a42a6fdd17ec2ec637e106779b8e28bf761fb371c94e2c95f60a1505eb85bdcaa1561fb95b0833bc142a6dbaaf7dc20043c520b110b8885ac2adf71eab0ed58272c3f9608fb0b9d9b1e295f737e136dd9beecd8f162fb8f1485bcc2d2a1e950ffb915ea99f76fbb0b818fa641af60b7b0bbd8772c2f961fcb0af5859ec16560c1b2aa98274c629e08e13bbdc57e4198633a0b3bdc22d44a9e08f32dbdcbb941ad56b7b8600858a46dbe09470ba382434180e0b07040382b9c1882084d0616595ee2e5a527aa2bdc5ca41952) (ReplayFast.packedGroup 6 0xba8b44fc5b0c1419489fb38f87df43caa0ba8b04fc78cc177a671f2b05827ecdfc20af2bb8fc31c4166262c0b38fc78cc6e9d471f85de82d72f63f496f2d0f9f47ad63f37e10f318318c15762e01353d50c7e2c2a7e06be8fd8ce4b79d5d1f8b0a82f24fc0e6fe106355547ec672558ab28fc76648ed5451f85529a92c2d49591f855d9bb64b9f217cb17af9e61ac23f2a2f2d355047e2de60b9304a58312c14324b1906185587eafe6161520f95187e3c52215f0b795687e3c521f19044c83264b79e481f05d4835ac1396093b063d9c8e43b7a16032c6082df42c26632523205207e10021e290b38835c4e47237e10f318318c117609cb061d824ec3b7a1e5d0b01878ccf7e54befbcb38233ae7df15d906aa87fe4177208793f25577beb6f6254eb6f7c78a42de60895064a82a542d2a1e95059b87fdc145e1e2f04af8777c17be17df0b94832a43be60bf33eb782094eede1e1d048e83474853a16df066f87d7cb9261e11280a9758ca6c60b1f040a923bc3e2a094f064c91cb4c61948efb61698bec180a17190ecc82e7c1a72094f23968a56aeedf596f24b79b874eade094f317d9e9bc3b320b9f39a682f946ce65856beb7c2a64163a596f34b79d5bedc3a094f048887d7cf2df0b632de7565be3e2a5e1cb4b7dc5bc92df08632de75c5be2f8a62fb05cf82f9410e60ab53737c316c2cb609cb0be5822ec16f66912bd37c7664a35d5a6f846c832cc3e494a6f860087c0c14b216590f2c8775c15ee1daf0be782844ea5d546f860087c0c14b216590f2c876bc195e17cf392d85abac0df1ef3045f82afc2b7e1e3f0bf7834fceb5e6a6b04299ada4170d5baf8fde8584c96020b02b9d7c31ec9b5e4898b1d7c2ef4c9b143af854c95becbdf55daf841282f1418dd4dafb8448953aeb5f0c010f8182bd42dea1e3f0bf7834fc2b8a6906b8d7c5df4169551af8412823e49c0a1f15145957abe3e060c5321908790c53960ae2b357c5bcc16060d0304458292c18154aaf86128327c162a15d90ffc834e417721665042f532be1676167b05818340c9242772ebc57c5c0c2de60933059990a4ae15f0cf3211782bcac15f080104c48772418420a64b797dd6ac2f994f2f869c8872aee5f17030b798292c18160c8b2d2385bcc13e60c8b05c98334ac65f08010f14859c43ce215c905bb534be10e60b9eba97c7fe4aa5f0a270b138301c2c0e4e9b065387d54f6a9712f85c385e1c3f0e0c070b038241c2b4e1fa70f13876943ff20bb90f125e8be2e0e726aad17cf3acf272348106718238c17f223a2a117c5c0c163e7c0b05cf5b0be18020929064882a442d220a77041b878443b620b870bc38301c2c0e1ea7044b8329c71d249610f5a82ed4168a1df90b425ef3ea5c62a2eade7c78a42e0616f30f4e91d3c3e7a08bd065e82af42d7a08770f47856bc2bbe1f3f0f7f877fc2be61603049d834ec1676173b04e58772c2f961fcb0fed858ec11760a3b05dd82b6c16f61e7b341a83314158a1ec50f9a9791c143e0cef067982bcc2e660d330f4f87e0c2bb20b15069187c8c11da1f7f0b98961042f7e1e1129718d204113a71d2a3a7c20043c521703394b85c643e320899064c82a64126a1735045a832d4c26e5bf705a691e3c1a2209a9046b8275c1a6e08b70fdb831dc3cee1601058082b5cd96e1611234782384b09e4d3704bd835ec16f6177b04e58772c2f961fcb047d857ac2cf60c1b04e987b4c629e777aac27c2f5ccaa208251f4c825ec16f609cb0be5823ec2cf609d30f699162cf2ce09b6a3c7c20043c527c8f2c229dbdcd96e658b0538859c412e20cd7047b8203c3c1e168f06c787e3c2dee0b7727c5820947d32097b05bd8272c2f9608fb0b3d8274c3da6458b3cb385c3a8d1f1e2b069582cac139617cb0fe5823ec2cf6177b1c0f5f23e3c5216f3047c9f03cfa1e08950b4a87a54166e1ff70607878bc1abe09df0eef85f7c3be6094f0fe29d43c2c2264370b8a83454163e0b9f0b998aa34ed7a0af3067c9eb9c12f57d0f84009962c3c021701267d5d43e3c5216f3044a85a543d2a0b370ffb8303c3c5e0d5f04ef8777c2fbe1df304a787f142c2264370b8a83454163e0b9f15469daf43eb270d51c639eb9c2fd57c0f8f1485bcc11766cb704e5822542d2a1e95059b87fdc181e1e2f06af8277c3bbe17df0ef98253c12f61611057985ccc163e17150fe2990dab7ef457726fb822ecd96e09cb049b87fdc3c5676f730fb9b8da9bef08013a7b85decec6e1fcb0595987dc2c020b010fb0823e4f2ed61f78400932dcedee658b0f0085c043ec176f78f1485bcc112a16950f4a82cdc3fee0c0f0f178357c13be1ddf0bef877cc17e6657704a75d3de3c5217030b79833cc15e61e33069987e0c1a4615b30f9187b4c18f6167b04e585f2c11f60adb060583334112a16950f4a824dc166e1ff70607878bc1abe09df0eef85f7c129e4cb732bbd615c3cdd45778b5b97cdaf2ef08010f14824a42e0617fd0ad0932dc1a2209a9046b8275c1a6e08b70fdb831dc3cee16010b5b9b2dc9a6e097b06bd82dec2ef609cb0ee585f2c3f9617bb047d857ac1776167b060d85b6c517e09d30f698c53c3b6e1fe306499162cf3aa09b70feb85714dcb61f1d0b9895d94170e17870fc38301c2c0e09070f5382f9c3e2e0997052b82e5c9d6e088305fa8330c1726174d0b7c8212c191a0d39050e8237486714eb78b8187c0c3f060d130b1182c8c2e46170b0f2185d34a2f61ef504ac82764124a68a8b65bd62dc2de54cb78f1485bccbe6e6fa9379b85aa4b16f08bb055d8272c2f960c7b04bd82beceb0e1ed2af9bc343cb3516f378400878a4df521e7106b885aa49a6e097b05bd8272c2f96163b0bdd823ec2cf61ed33c259212a9a6f17030b79833cc15e61e33069987e0c2b660d23060597d84aaa561378f6596a0cfc6f09cb069994ca2dc6f5c37351b9d8de16f6177b0be587f2c2cf616db1e645a8de2e060cf30579834cc3f060d233f349554ab86f08bb0f5d8272c1856082b2341590de169a54830400834149eae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f053f828fd56021f83045d832ec157609cb0ee585f2c18b6093b04fd87fec2ed60afb2dff735077a02172f043f829fc147e0c3f55809d76c3b7e17fd0f4e96f3c2c3a1e1d058e82efc104a50152e499758d4c821ee50b0a82f94102a1f4f042f8327c3b32222905c387e1c180e09070fa382d1c122e741528c382cf34c8317030b79a290418f6167b04e585f2c117608fb05bd915ab14831e290b8187c0c2de68b8105de878cc15e6097b06bd82dec13961dcb0be5835ac11361e9b045d82bac16b60a3b0afd8596c16760cd10f01b1e043f0616230f2182f642e26cf81056982a2c156a0c19325f82ea43e9e1e69238c87664fdd20bf10bc283554193dcf818b818594c1a461e93338f87fbc146a0c55255771e063e06094331d78790c18aa0c9f058a90d8c2bb25fbec5c0f0e043e2a0b15048a87d3c193e473f042f70e061a0afd80c1c0d1d7c19e5fd818b8185bcc19a241395cc08220d2b020ad3069182a4cef160cf2cac0c344cf1d20bbb0ad98772c1af60cf2dcc0c2004180217030f81a72055502097b06bd82dec13961dcb0be587b2c1ad6089b045d85fec2d36165b0fc18250c1a661e430ad185a8c3ff28c8104ac857643bb20c9f062097bfc2f820a252fa482e03550316f30579833cc1a660c4b3b2a82b4b25031703047d82bec139617cb04bd82aecfc8e0af2ce40c5bcc18166c293f1b823eb190309290b7987bcc1096159306258252c3c961fef37c09b9bc19e60ab5285385ec412f60d7b0bca8780c170e178704e58772c2b7a0c070b03835ac11361e9b0f9582bac3e8e095705238271c16ce09e725579432c545e0b0b0492859a43e2609e936459fd53560308b512a7835ac2ed608eb04e585f2c18560c7b04bd82aec3df66ffede80c20042e060d1d7e00836042f3208590697824043e02098339d78274c3da61fe36f008226419320a990b9a822d44a9e0d6b04e5878ac2e56091b046d825ec3ec250f90566827d4b215de018b7994155cc028e01054599ffb1c0357ff33959edace9fe75f311ef798063dca0d3505f282054cffe0c2f0fe7aa8041a0a672ad500cdab4c9fe75f30be29ac1c179e15d906aa826441772313f0bc27f006100217030b799f6fc16ea1775068082204e166776b046d82b6c139617cb047d82cec2cf60b0306818274c19164246d400c5c0c2de61dd305e985fcc3fe616770bc7831fc1a3a0b632d0a977bc2ee56fff8b97830fce37d77ffbdbf82f02afff64ff217f59ffed532672b0f098de52b7ff4b1b0b0e87874123a0b530f2982efc3b7e0825209c87b943c5216f3058a82454193e085f2f7f8302c12660c550f4582ad418fa589eaf7fc2ecc2daa0b4b055a82bf410aa3520a37fc7abc167e7dbf0bdf5abfe1abe6deea57fc20043d0248fea97fc2004150258fea17fd53fce9fe1ed32525821f4fc8174ffb07f85bcaa9ff75f33459593fe12da4d212bbf87b4ab1ff16813edf85ada91ff080104c0943fefb7e0d0eb07fdbdfc3c960c4b10c78340adeff71410b7953dfe2daa0bb318ad55dfe155e099323bfd4c4cca117b7f8400823c42e127d7f3e6f8327c104264df05e45f5fe11e217090ae49937c193d757f8f7982c2ce5365748a2bfc24a43e060c5306689a9fc15c615a33a3f909fc3ff20c890b348576414fa1f55064f827a4c9be08f10ae45a9fe3e060bc3211087fe450ba0904a13fc24a43e0609a30b519fefce8ff1f030ad19cefac8ff0d6b0bb5823ac139617cb0615831ec12f60abb0f7d9c6faff7f0919050e57efe2b461ff8b7dfc78ac1a560b2b04e585f2c3f9608bb047d859ec977f177b38df5cefe134609a0a9dfc77643da20b0d34945f6fe1a3a796eaedfc2d34f63e161d0f0e82474a57d65bfbd9d95e7a8b7f08010ac99cb0486e61e2104185c6fe2e0616f334898df8415e646bf0605856cc18961f830fa182b4a8d7f17030b79858cc3e161f83069182b4aa57f445f1c749ce74152e09070663938fa997f16f33a5fdbeec181554bfb9f783002c97f1e2905de878cc3c061f7d05d4879542de263af238c502fe10020b893e4f9bfc4c5920965061092a7ace7f1e133a4f51cfe2de64b3f05d987ecc847d4b3f8af8930fae67f1f89208f54cfe3c5217030b7985cccdb766fbb23af82bcc1816097b06bd85df413961dcb0f01835ac113608bb0bfd85a6c2f7a0a253faf538fe104a2a2f3d9d558fe144e1e2706038241c100e1f470fc39847ae47f0c0136cf87c0ac47f093d3105508fe18166c29057d82cccddbd4c3f8400878a42e6664df04799ea7c2b920bc904bd835ec2f9608210b448272c3b96176b3e6f82ea41136169b0f20821548a3d5bdf8f14833ccd2261e630f29822ec19760abb36148272c3b9617cb062d87fec2ed60ab505a582954e48549df8b7982ecc3f660c0b361482bec1a666edf8be59ea7a9dbf52df04e5825ecd2260cbb0b5d8772c3f96099b064d90b7aa5bf089b0f4d90b7e184a1664be6fc200417021ecb04e5878ac18d64008b26fc31ac12d609cb0615822ec11f61f7b1bf0980d4f15e0cf2bfafd4d7c175217f104ea8329483aa16d90fc151d7e2de61db30bd98302cd8521e6337dd54d7e10021e290b79823cc12f609cb0f65835ac3dd6163b047d82e0417520c0b04ea92c62e2bf0a270be283012c2bf097b3cd2835eafcbf09cb04bd9c0d2dcbf16f305c48772418d609cb044d87a6c11f60c25060585b5418e61e64b12fc22ec15761ebb04e585f2c18560c6b0bb5820acdfd1445f8be295e7af0bf60353d4f825ec3ef617cb04e5830ac2ed61ecb04b59bfa2df3f74152dc69be341051579f8f089527cfb3d479fa69c8a8bc3e8e0cc706038241c144e1e07054b932c2fb3f41213b1093302db3f5c932eb194054b33e0c050486878344115599f860087c0cb9265d63280a828149d3e1fcd0fc682134da014e9f867398994120e15990fc39d1aaf53f0abb05bd8df84c0694a9f8400878a43d960d6b2e4d82e02f93f61f905c48df8486f21dc8ba4fc5954c13d549fa0909d8848f027bcf3b8f5627e15aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5918b79827cc8efe08af245c8218ca0aa67ff069aaba43b3234d2116af9d41cc70e093b069d82cec13961dcb0be5832ac3db61fdb0b1d85eec2bf60d2b056d82df4d1e5ae918b799806416067e41059d8274c2f961f0b3ffd69a46a716c691dd48a1a466fc2358f358f6ea461002170306ba82dd42eea1f75047a834041102cbe0e948c5cecebe61fcb3a7f879ec3da58291840085c0c9132b3e11b56876f412760d3b059d85cec3e7609cb0ee585f2c3f960c2b0655835ac16361e9b0bad87b6c3fb6163b045d85eec11f61f2b068d85a6c3b360bdb051d857ec1a560adb05bd876ac12b6b5110b0ab2c45dc420d7505ba85dd43eea08f50680822043d06cbe145f087b4cebe674fee588c20042e060d810bcc831641a5e0baf0fd79ddccd1e6092d7a889aa64b75e086304c885f14f79ea610fa88dee942de5b511840085c0c2de68fe10496b3f842f321f99042c831641a5e0baf0fd7824043e02098305578293c15c20b8d0f8abb044104a1d996308ad844181657ff04319fe4c179e159321b96d846d5325baf0431826454c2341210638718461a6a0be5040a830bc3f9eaa110b0999c7b542309290b798302df822086337a6aff84ff26166905e7857a48b7dfc11baf982f3c2bb234811e757b0463c5209290b79985ec136260450fc885f14a5c60ba92498857a410320bd10ef487fa42cd2638504f9a404410c61ed30625830f32023bfe1055a8299412aa0c2f04929168b7fc30be5040a830bc3f9e0c0932bd73f866fc2538ac7f0c20043c52170305ba87dd411ea0d012af0829742cba0aad048985ccc12d2417b062872f8610c653eac5f0c2ef43c665b48d9f0c20042e06a9e139f9ae7842f320c59069787ebc115e0aaf7050820942c2a41930fe785ccc2be20ca5054d85a6c13961dcb069d8d37b73c31e290b7992d1cb23e37e0d4f0c20042e060d7505ba85dd43eea08f50bc1832fc3d7e0d010440858fc127e6365041294fac8326723f0f8f87b943e2a1733057982d3c1af615f129647eb8610020c010b8187c0c2c3a1e1d048e82c753ec20d7505ba823d4197e1ebf0b1f824fcc6ca0825274f9064cb9265d632b1f9c8fc3e3e70a10f72829d43e2a222905a782e1c3f0e0c07048387a1c122e63e30bc687f34121a1e0d0b99857c418821e4304ae824c414f209a17c90828eb3ec30c010f1487c0ce7e6ef21705082095a7421ee50b1a834d417ca081547d0833d415ea16f50ba7878fc1a7e089f0ecc93a7c3f9a08637230b4584177a1e335cb099c7cec2209fb0afd82b4c13961dcb0649835ac1a761e0306be87df42fda0ba90f34af18372c309290ff18355419a215d91b7585e14feaa17a93f7474586100216f30605823ec19f60afb0b7d8272c3b9617cb0fe5833ac12760c7b0b8d82f2c3c36f4610f3485ef43c060d7d5e3085fb43fda0c930ae885cc415a617ef0f22859142c0a0b050509823a4d8521df10b5c82e0378c3092905f385f9c180e160705c38231c8dd1f461ac608780c2b7af120ca30c3034c1c1e4618f1485df43b66afa105a585fec3ff609cb0ee5824ec18f60b6b0f0182b4c2b7a17bd0ff182ea43f5a1ee70af38301c160e1f470ae39158b5f430c930ac99d6bb1f4352bf04e785dfc2dfe1e5f0ecf9758c3b32222905c385e1c3f0e0c070b038241c3d0e1f47054382d1cdf3dd3a1f710aa484c8fefda0d1d0c20042efa1db33c7c7f6863c5216f36350827cdab421e531bf0832ec3b961ffb46e075686cf66097b06bd8272c3b960cab0f75858ec117617bb0bfd8766c1376d5c10f1485c0c17522f9f04ea82ad483aa1f830699aba8417660b4b0ac99ccfb5d43475f29af94cfc16960c0d04aa8594cc1c1e6a18ecc824f4c2d5c6a18b79bca84181608fb057d8272c2f96097b055d91d7cd225f2a18400878a42e060bbd0f198780ca7460d290f2a82ad561420af304bd835ec13961dcb0f6585e6c117615bb057582d6c147615fb0f4598ebc2ca61f83238c85ecc3be20b8106c69238361430b531bf098c24ce3de0a1869787ebc149e08af0557afc86c6ca1f1504129c8fbde430801060085c0c3e060ac90b0aa64842f320c59069787ebc115e0aaf31b282094e47e4e9f20c9958fcb9265d63053a87f3ce142222905c387e1c180e0907048b98f8c2f1a1fcd0486878342e6615f106208790c194a0931053c85a6ce3e6f9218ee58322414d615c8cc90dbefddc42fe20d490c316c2cb68e210f2d7c48618021f03067a85bd43c7e0cd122358fa7c10d9fe21f4e0bcf057842da2163107b88612760b3b0b9da3886139617cb0fe5822ec11f60b7b0f3d9c6fb8c4316f3265fa7f042c967e5eed10c78a42de609d5060c82fa4181608fb057d8272c2f960c6b049d9ea7c2b92fc21842e8780b784350a76c107708610021733326f857c4ddf20af30ae4825ec1af6082104e58772c19c2089b0b4d87904cb45d8218b799d2fc3c5217030b79b3f053f8209cb04bd82bcc19e60d330525856cc3c061f830bde8f17b3f831e2906b5b57041751cfc18b8182bf5178209cb0f75822ec2ff641d50fc1834cc15e6785f0fbdb17041856096b0f44857231783097b41c07cf063c521e5306318798c6fc26c29045d832ec157609cb0ee585f2c12761ffb0bb5a3707ab820ba904eab9703ab8317bd0bbe8780bcb830afd23af82d2b8b83080104f885b2499560ce0ece0c2c54122a0d1ef4e0c78a4177a1e333d4f85f2c2ed616eb059d877ec3c06fec105a99227bfd830af35360835ebbd8392c17d60878ccf53e0af30be5835ec2ed616eb059d877ed4d831dcb05ad828ecc97dfac1a4ef91cfce06a097b0fbd8272c1856089b0f4d825ac184a40bec960c5bcc18c637e1045d832ec157616bb04e58772c2f961fcb0635833ac15360d5b061d824ec12f609fb055582fac2e36099b0bb58586c15f60c9b6fa083094c97e0c0b24ef85b549dbe6f312def982bc1372160522df77d062e6615f104798572418ca5ee124ef7dd07500252ff257f91bfcd5fe170366a08218ce2460b6306318798c2e5e) (ReplayFast.packedGroup 6 0x671f06057f8262de60cf30579876cc8b0dee0984319c27452b65386c704ca4d47b726431193c90b832c131e290b7985a543d2a0a2f0eef832a42bde094f0f8a876649e5e7967384e8301419be2935069e95cb48e9dc2098f1485bcd9012169505178777c2fbe15ef394b8218c3cc637e13180822ec3b7a09cb066f827ac15360c9d23cf82c54163e17332b217202610021e296ef8a07c4175e1faf048087c04179e7bcf3cb3822bd4f625a2f0557903849a42093b069d82cec13961dcb0be5832ac1ad61edb0fed858ec2f7608fb05ed857ec1a56166b056d9a3cc19c208fd067e9fccc1792531305d4835b4f5c5ddf1848aa07c4100209010f80830bcb8caa5f104e5878ac19c27af8d2f8c35ac3d364370c2f8c24a419a236eb05c3997242f0de9f1a97f92bfc8dfedcf10f8a82c54122ac4f14c78b5bc42e5e81f1ade78df84c60208bb055d973e4139617cb049d85dac15f67b04eb78c20042e0616f33edf82d8c2f321f99062c8293c3f9e0c2f3d0a824cc9efe0c0b047d833ec3df609cb0ee5830ac1536099b04759ddcbb9e3c4f146788777c2fbeb6716c78633c729e2a4f10fd79f6fc14fd94f185d79f6fc10fda4f1d538b63c389e3095f061f9c48d44e270b2ec78ea3c531e30a2f3edf87d7b51e3f0f105279f6fc3e9df0f1840085c0de2e21799062c85cbc179e0b63244c8aa343f9e15d906aab25c415e60a330f199c4bdc6e236ad049d834ec1676771304e58772c2f960cab0f6d87f6c2c7617bb047d857ec1a560adb347978dc6115e0cd162b88a8bc3e8e0cc705638301c120e0b0705138229c2f4e1e070ed387c9cf3f254bf0f12715c6d4d61db10557857445abe093b3b898272c9b81c97184bd9506416f5f171bedf96f3c10c637e131809d884824208bb055d8272c2f96093b0bb59ac7cb81648c13ecf7d9c6d10a5bcedb38c2b2554e21e290b7985a543d2a0a2f04af85ca419521df305f99e9bb54e308010b81a31c416ea1775061f9c48c2e9aa271846d82b6c2db609cb0be587f2c2f7608fb0bbd932bc19e58c718eccafec588e2172f0ff792d1c10c65de2e238c20042e067dbf05b185e6418b208af05e78aa3419a21fcf0aec8fcb43f72285d2f578d64c2e1a3a3d31286fec74f62cfb1043182d8cbbc61feee7d8c20042e064b471b5685e6418b26a13342369ec612f60b7b04e585f2c16760b032f998340bd76317030b798360c170615d30ee982f4c3fa617f30ff9859dc2f1e09bf0fff8320c3c3e08f304bd835ec16f61f7b04e58772c2f960c2b0f65835ac3d3615eb0b4d82cec12d6564305818340c2b3e0b150aecb7ac418fe7b630f67876647e5a0d3905dc96223bd631e293de79e59c69023ceb05bf9e4c415fdb6b18b8185bcdee820b4d62988360c170615d30ee982f4c2fa617f30ff9859dc2f1e09bf0fff85a0d0e62a731056487c54cef66d150431820943b32f0b1057f822749bb20b7f1b56876f41a760b3b0ee585f2c14760b7b0f2e823cc11e20be5040a8597ccaf6159ef858c24a4ea0e08f305f2820542cbe159f37a6919e47ebe0b7d049d90b2413960c890fd5858ec105249110604971841891a7318f6783264c82987318b0e87874123a0aff05bf98d94104a723f2b1f9758c9d3e576520c987b9414ea1f1538508567c44521ecf0fc3823cc120e0d7b048b8772cc7c60a3b0bc687f342be24294e298c20043c52add14ee8aa8c53462a6310b40826a43cee16010580a28c42c3a1e1d048e82c743b6e09b731b282094e47e41930f7299544186e0c99326f9befc19c215f105e4698c610026aff6768826043f1ee3d12edf668c63dae1f7767686a8c6116e1e0f6768628c610021e2949e882c442e221f110448826a43cee16010580b3f4415921f153e8f85c64126a08b57710820943d3a5bcf04318df8411760cbb04e58772c3bb6171b041d90485ffa21db7311f8f3ac89f21fd70ede8591414a64ee0ffe8cd2fc3faeafd1049e8e94489f1afd1949a990c39fa30ad7064c85854863eee2137df8318c3cc637e131d182aec19c217cb04129747c15f6496b0af898e043b6e4193061b64f46d5fe7b1ef1e8c7b943e2a0b1505bb877dc193264df31976774618ee0d8f67686b7463c5216f3045e832f43d5e0b3f0f9f87bfc3bfeb9d142e8c79fc123ad9d0dce8e2745b3a316034ce8c24ec139608bb1bf096f3b13a3161d0f0e87dfc104a636520c99c8fc3d3e1f150567832643c060b3b0be585cccf53dced1840085c0cd5fecd510b8c87c6411320c99054c824d4116a254f06b582dac2ed608eb04e58772c2f960c2b0b9582eac3bb60c3b063d82aac2e361ffb055d87bed89a2091d0501bfd4416ea08f50680829742cba17330ff871347eea2f0d14c689cfcdbea2680acc68c35d4197e1ebf05a7b3d442c7df0d1ffa8835d4197e1ebf049f82d3c2c7e089d5f907fd46e7e6647f6fa8c34bc3f5e0a4f0457b3d463e2a08253cb37dd461002170341a8b4d44b4f61f99042c834bc175e1faf0f808293c155e08310f8a82094188a5a2f05e774d461002170305ba87dd41a024552c1a8c5bcc829252e10b098294c1816461f3e8473546100217037d70be14568a21f99042c834bc175e1faf048087c05e8a2a951044e82abb52a316f304b69052489c21613049d82cec2e7609cb0be587f2c2f8a0d6b058d823ec2ff60d2b0f3d8302c132608fd21b987b4c179e08637d2892dcc149dfa518f14824a43e2a52e33218924c4144e0c070ee38319c3e2e31e1049e876cc169616d504ea830bc17520bb90f34859a42c920d3111f37d146193a08aeda28e6145c8a2a6915cf079146113a093ed228d34858d225ed523bf7e1470522096d6fc8a6146100217032690a014416ea08f55d4887b4c132616f331c3a2f8418158051b4059562cb8166300efc8c20042e060d810bcc87e6410b20d2f05d787ebc1506d991052787c556b229d91227091dfcaefe64ff049d8218c139617c52971904841636493121b982f3cc8620a2706038201ce4d59d919faf834eca2621dcb05dd834141a25)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51550be6859a417ce1f17255d87f1cfe160ae90ad685e1391d3ee215490991fd76d1b0e98600824a418ea0bb50be4af5a49d3e5d6318c09ab5418820b870bc38213414920c070b0385f342cd20be70f8b92aec138e08d12fd16eda7d6d208630fe29947bd6d30c0169b483104109a0d490fe2a69a3a6d31fc52eb164da63d8ae3698bb182855dc42a9217eb4d91fdff51bd69860087c0c3de631812eb1985ac170e0c41068a8301c2c9a093106a48285c2c2e165738f985a74c9aa163d0bd18232c1ae5896984e58772c117608fb053d835ece37da16984e18b72b82d309294ed4b81a414520809060382d1c3e8e09070b3487e1c16620bb0eb34dff24166209311b6b9e22cc85186699bc0858243c722dcb35bd669a618021f030bfe95facbac63181062082e1c12620a49182b8301c2c4616a305f387c5d25020a1d33d5b0ea398d30c010f81a0ea41882084d0498b81a4180e1e87044ba21a418ea57eb274f9d1fc2f9a1dc30f21621a614521747058382b9dc3520c2cf034c2e1c128e3181063a828a3ff5308010f149beedfc12097b0bbd8272c3f961ecb065587bac3bd6163b0bdd85fec1836c3a90bbe876cc3c0617bd05d482754169641d5258c8564c1702733f0edc975238753fca90b7960ea6100e5d630603831d46a0d9da9860087c0c1852094706a382d1c2e8e0c070b038241c160e0807044b82a1c3f0e0ae718c09c28418eae1a90fc6821343c860c410ba89b2abc3530c010f8185f343b86090d0f21831042b460931112b6baa63f8a6e5ae754c284d28c26c7afb54c24743d8a176329c565aa699d21f02f354c3004125208f947148210414e20b710bb887dc411ae0cf706078243c3d1e0b8f04278313d05527dbf058760aa6169abca8fe54fca841815bca98be287a75e9519ca984e282c74ade5aca9845a832d4c8fe254efa54f22a551521f0f048e96f3c6fc208bb055d8272c2f96093b0bb58953cd63da8a98b96bdca391531ee50f8a82c54122a177705fb85fdc193281f1326f857c4163a15c9261f9277c18ca0c55585089e8bee538d294e9482fdc102aab290562832d42bee7d1f0668832743c3a572b06476aca6df7e647f12a7ae7843c3a0b1d0647bf4a42eee1d9925a59b96bfa53dec16e10b74a7d382f3c0ce94c57641aaa15a53570828131a5308631c7491d3c112e0c97054b858743c3a0b1d06038581c120e0c8f05c38229c14ce172706688dbac2f6217190ada876642e6268410bbb857dc17f21615056287d95bd8217f6c714edac4198a0ac50b6282714196a1e35059a87cd53312161d0f0e824741a3a08d30fa98354d47129c28d914c5ff43f9a0a2d0bc685cf344531f030eec87b44100a17850fdc97da338531f03756485cbc2f7e16b70faf821fc14fe0d0f061f87fbc3b7e0bbf37c0831fc19a2563f2e499758ca2aa17b105c385e1c3f0e0c070b038241c3d0e1f47059387a9c17ce095705438291c138e0b6704f38295c168e091705cb8a8bdab9283c90fa7b4f2567921eb505dab2e24ce9617f90fc9945a36793a3c924b074f2614821dd905869dffb47930c0122bf8310307930c01049487c54bbc653bf3bca8310466226a7f0b34909fca565d5c98bfeabb243e9e1f152ef1a7b24167a6fbb0b14828a495f271d57f04823c419120c9f0439825ec2e6609cb2d8387a6c12b20d65069c8fcb33d931ef32143985ab5d931f030f79beb2584920c9f0aec83554e25e178505c585f0c2d65fac9858a82454193ed789042f7ab263e061ef35ca4a4324123e081f060fa4624cb7e7b3b066893a7cac7e5c932eb18dbac8bb616750f5a82ed43e2a70a105c385e1c3f0e090506038581c120e095705ab8329c122e168506c298f8c17b21f133c558790b219395490f4eb4d25c312918932df9ececeb561eb5058a82455ee92bf8906677dd263e0617fd0b988f3ac170e1f8706038241c100e08970f138245d9712173d05a88ef04185a0d0d2a6474d262de615d30fd785f7c3d7e1dff7ea4dbeedfc12097b06bd8272c3b9617fb0afd99c7c8ebe71af060565527f292177f0b7fa25243e2ae6a0fca4f86251291b9498f8187bcc2bc61de305f18cb7c1afd8949c7248233c199e09cf066893a7cac7e5c932eb185cc42f1a918925f798d942f621eb55c24639263e061ef36a248574c10660c330f3b87e3c3f5e17df0f5f877fc2efe16ff066885cc42f6217870b0387e9d989279f90ecfb09262be21733326f89e8c15e615c930af83194987dcc49858a824543b3ed7890f2f75127231275ab32df9ecec3d6a0b15048aba12370930b870fe68301d0f11e849e42485cc57f11c849843882e1c3f0e0c0704838201c112e1e275fc485e350f121fccdfc4c2bfc18be169f0edb8223c3efe093f0b6f82abdaf1364df0af8930fc4f460c650ae461e261802cb890bc0824341a1a708139b09d2ab97130c010f8183104ce9617b90fc98d0d41009a389860087c0c3de60cf50b7a85fbc1a7e1e3f051f85cc419a2f1210bd882e1c2f0e0c070b0387d1c13ce2a2f063687e2cc0dd9989f5d8ac6241aea0d2f06af87cfcfa3db189f4f882d35b9119189853a9ef3bc3131f150ecca3824a5c6f6891c749c274179a1e9705fc87c1c69027a2efb44de4e4c8620a270b138301c2c0e08070f4387a9c150e40ab0ae687b3515121dd915f062a2618020c410bdc878c413422d4d0ed890584518a0a4906a297983b91308010b81a9c2416ea17750fba823d42f061f370b078257c167e0cbf0f5f8340411020bef65f0a2f851e120b4f64b8980d4146617330f8f82c542bb20d553de79c4bcb45e7f6b049f824ecee2609cb39f563c263e2a1d992d17824fcea0e63877f0469c27f6121eaf4384e674456c1fb098400878a59612d3090f4085aa4fa3dcb098400878a4150209a93e8f74c278412c3090fd785f7cfa3dc309cb04af424175e7d1ede84c20042e0616f33e8f87e6418b20bcf052787c543b3279672d17822bc155ea7b12070824ec1a7609cb0ee5835ac11f617fb0afd82df5dc12fe0904a985d4df4a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc770f3b8580416020b29045482f5ca5fe1ec50bb182854169a5bcf0b81858743c3a091d058e876dc136ec1b9064c824d42e6a0c0305019befc11c2a1d958ecb76e553726fbb7f04825ec1af6177b04e58772c3f9608bb0bfd85eac16b60a3b060d907542bf21f837aec82b0c11b2763aeedcc5c0c3c660af304bd835ec2ef609cb0ee587f2c3f5608bb0afd8306cc75e09f90fc1832e4194608a32b1d6a6e62e0616f34e408302c11f609cb0bf5825eceb7609f8e0dcfb88552426fbf4f0ca3d643d3a17030b79b48e41592dab9063d859ec139617cb045d823ec16f67a9f2cb59c0d3b57317030f8185bcd63b26fbb7d1cbf82412f60d7b0bbd8272c3b961fcb058d85d6c117615bb0bdd85fec2bd60b5b051d826ec2bf60c1b699c8302c177a1e33339f8780c19a21fc52bb29758c9d3e70a17b9c828343f060b5d0b11857c43c860c3704ec8270c17860d550b7c85e143e7251550b9887f5bee7317030f818220c1286081331d78790c15a60a350fc682e4c188a17cd0f7a829743d860add067c87723a67317030f8185bcc13e672c10ed985df43fae1e0305e285cc4aeca5d63274f9c2856272d63906688220c128617b105c68790c170e0c3d0fc68568c180e0c890be682434e3e5b1398b8187c0d8c721f830b119075415261e43051a878343e0a6f69064682f7415461d9d067c82f23ac7317030fc1a560415260ad2e31cc5d6414260c84fd1cc5ff411ba173d0f0b8245c180e09070fa387e1c545eaea8e91cc2b5c11c21d9950ecac764df76fe0904bd835ec2ef609cb0ee587f2c3f561deb058d85e6c117617ab0af5828ec183615f904fc825641a72e3d95aec87f5c178a1731353595d948bb60b870bc38211c180e1607058387a9c12ae0ca704b3a9f643b7273db0b5a87ad43b6a0cd134c569f662e0616230bd985c8c19720ca30569858dc18921dd5061e823142efa0853068295553c7b317030b7987fc4164a0d59046c82ad43f0633a1237082b4c13e69580faecda27c2e05b5d98b8187ce4e5821f834e4082b0c2d86471efcecc20043c52fad90b38879c41ae216f70bb182855edb1b1d98b1d878ec13961dcb746c687662e06167b0be58206c16f615f904fc82bcc19e60ac304519cf23edb316f3293c9beec1816fe0905de878ccde920d7afd6ceb2a598b20ac90b0aa72a579b2e4d90f7b87b142ec6d359323fa3d642f96167b057da6d64b745bcd9bedf85dbc2ec61ec569ac991fd1eb217cb0b3d82bed36b2481af26cc2d3526b24dfb7710991fc123a8f596e94a2363d1b3097b065d833ece37d88d98f1485bcdbeb20ba937dd87a243efa15c90f0187674177a6f8aefacdbeec2de617bd74e0b3d66f74a1e02c7acc31ac2cd6096b04e585f2c185608bb047d859ed66b1fb598f658272c18f69b598f65820ac13960c2b04bd87aece37db3598fbd9c6fba6b30bcb3a3e64d66198a0ac50f62878d4166a0c6f05b785bbc13decd5904699f47b9ab31e290b7987a74e52ec2492853858743c3a091d0fa9829bc11de1f6f06aa85cc49d3e57652eb183344a2aa17b105c387e1c180e09070f538319c122eea590b37b386412f60d7b04e58772c1ad6089b0f4d823ec2bf60c25338f8302c93bed5c1379882ea3d4b30c010f8185ff43baa1e156e2cac8a4e142090d0f0685cf418821e430f399a753b8b31f034b548790c14727364e62ced16518b3091d434896f3b68b3a4190558ae1643dee1ec50bb18285495369218dc2cf2864169a8a990f7287cd417ca0815050a937ece7e60b6f04f78793c3ede166f0537858743c3a1d99049e823bde3320cd15ecc976bc18de57652eb18c6042e620b870bc38211c180e1607058387a1c3e8e1dc704ab82a1c138e0967331d821d41252ce990bd4af4637b3309290fc2b3a642f520c0905aa87f155d5285f12eb19176c170e178704828301c2c0e26ed05f387c5c194e0c391e47876b49575f19984da876d463020b870bc38211c180e1607058387d1c3b8e095704e38259ccc75ce99849487f155d5256d5232d9758c8bb60b870fc3859a4180e0907059887a1c3b8e095705a3ae4631533f8991bf08318c11760cbb055d8272c3b9617cb2ffd8316c1276097b0fad878ec2ed60afb0f0e8234d8752a3a10bbe876cc3c06159d04797e26731324dfb0f0eac263313316f30f1a82cd4fa3e1f5306a9bf52361331e290b8185bcc9bf6ee215490991fcdf76c3a97f04827cc2efa1db304bd835ec3c0609cb0ee585ef419561eeb0bad858ec117617bb0bfd8766c13760ba904ea82ad483aa0b4b51d087e0c2b26159d399fb3aa4a67e0954de8cc30059a320c41042682525bc31cd198f8182434101260ab42f882f043c86167d061c879e486aa4730dc8cc24a42cd20c0105ea85924ee4a757f0414857f411aa1f1306c285e14120a09c106208d0fdbc33167904d06786612368969068d6b867cc321f02e70cc2bcc19e60d330f1982ecc3f666c28f30cc7e343f9a16a3050e6186618020c410be0824c4109afc19069c9c7cb94337dbf0bb787b142ec60a15490cd37edc433ee215490991fc3c3affa8fe0cc200412f6177b04e587f2c3d960c1b12ad630662fd60c1b04e587f2c117608fb25df69066fa3e0c010f81858743c3a0d1d058ea4da416de16ef04f787bdc2ede1e4f0fb7823bc3b32f6e90bc0824342ea2dee959f4831d43d6a49ab2bb28c60477821f8d0f2182e1c2f0e0bc304e18301c2c0e3bcf054382fb42bda0bc10be482024ee49b3e9849487c0d82d20c8954f48218db3d20cc50562926acaeca31816b34990a418de1f8d0f2182e1cf116173104e18301c3c323bcf0ef6968a3b3d3ee215490991fde3d1a9e9b5bd828b410124eaaf8f4d4754191a6fbb7f04b0ea412f6177d0ed98272c2c760c3cef74c7b94102a0a6f4334858243f1a73aafb74c300598d29ae90f7282f94102a166f053791eac12920c092f2866ba6180209290f4eac3a591d20cc50562af5a49d3e5d6318c09ab5445de0c6f06689446418820b870bc385cc4109a0a4906038581cd6c6) (ReplayFast.packedGroup 6 0x8f96692b4115964a5bcf4348ae783964b7d792075bf003e64b40eb38598236c15b609cb0be5823ec1676167b068182c0c13a61ed30f25948039a4b0ac50f9ab4114fa3e1e116278654961002170306c082e642f321f990aeb87ddc19ee162f0697826bc1306a1250f628573d538a15a1671268497d84aa9c50ad09dfe4a24616153f99941555d228e00e712c5bcc158a1f353bfc9bc4c3c225123381a980d4fe66172f0625a48941a060b0333578222c11f66f7f04e59ae4c8c3d9225849d82cec139617cb06b582b6cd025bc25868e85cbd384b1e1154e27b09611f21ec57de2878741a3a0aaf0b97aa7142b42161133f88293c140e1e07060a8581c120e4b9305e38331c2fd6081b060d8a8bc139617cb0fe5835ac16761e6b0ee4832243c52092905c487a24185e0ba90f34901142cd21e03059882f548c29fbc5850a85d8da789dbc5849b87fdc12be0bdf0f3787b15278a59e0d9e2d358c6d59d3c5a82a85be3278b0c5b0b2d8272c2f9608bb11c7b4d637b8b0c152b2d777163d766b1b312f7b71615aa61dad6e2c2d042ca1cdc58f1485bcc3ed21e5567ac757163c5216f352028780c1a960c190aea7e7162c7659eadce2fee143c06358f11c77a7161396f4f8d4e2c24a43de6d0450f9e87af4137a1fb70b478263c135e09df0b9f822fc13fe0bff0bff831a5e68a0b4d466282bbd998aaca9726287c55798af54505f28205414be099f3e8f858743c3a091d047f825fc104a1d991edcb0d1418e2414d0ba89feab798b0cc50ecc8f6e46dd68c5904bf733175952d4c4c662c7b142ec60a157c227531611f2bf457262c5b3c2c2a9ca97aa283314158a0b350b0fa07c42c3a1e1d048e8234c11fe097f612485cc419a2099f0bd882c5459e5bf458f8aaed150e8af545066282b14fa3e161f2971858743c3a091d316095cacfb3d8745840aacd14133dbb45843182f343b9a4b47048e825fc3b32446af9a2df6fc3f7db345be8f8247412fe08250ecca3913868b0c0105138789c180e0907040387e1c10e20c71049894993ea8b8145043185d8c6fc20b630577822ec15761fbf04e585f2c1276176b057d8953c9636091d04bf82094ba7216cf2b0f82475ba518145d6549d76ddc42647f54909f81c3c3a0d1d5b22639162bb234811b756d91610021e290b8185bccdf76fb5961d4bf82413e61db30bbe825ec1af61e0328228272c3b96a40505d487bac2eb6163b045d85fec3b3609bb055a92c6483aafef905a582e043f06159d04ce8594d9d521ec30b6c82553f08b08f956549d76ddc42647f549092a6c9bf61e1d058ebfea3a08b1e290b79b9aa5950a08bd065e82af4101617b7054787abc167e15ff0f9482aa419de46ff0f6285d8c142a0b4d4dc2bee161932d3591d478780b370b918536dd8fa64b79e1e0304bd835ec3c3a173504e58772c3f56089b0bad858ec2f56169b051db961410e61fdd05ee82125f8320cb905c679616100217030512a26142f661f835542834ccb4de0a010ff887973130b08010fee82f7416420c48c8c2c22ec197609cb0ee582eac1ab60c3b049d825ec10d61f5b0f1da17442e5a35d50400833cc15e616030f0e85ecc2e660d33554282804141a70f8d542c3124a709ca858f1485bcdfbf20c95054a85a54126e1ff70607828bc12be0d5f0eef82f7c2fbe1e6f4c7887b142ec60a1505a6949f4129ee8855c428337c123a5bcedc42fd814193aa8850b6f7a216163a48bcd442c7665860a0c750f5a82ed41a2a17152bb28c604173e0b1f05c385e1c180e16070f538329d360a70af04bd85dec13961fcb0f6587a6c1836569b059c857bc19a2b604cd82c200411760cbb0f5d8272c3b960c2b0bf582a6c1336082b204470c171a0a08bb04e5825ec19e60af30b9982c7dac0a4d2ec682cfa6412f6177b04e587f2c3d961e9b060db2414124a27a30bf893c243f8a5c4305cf7241610020b1f6b0282e7cad360873059c822e43cca15ef05c083224178a3ceb05209758c170e0c07430c7d8163c3a5bcedb02c5cc49fb5d6058f7987f14adaa0cd15754b08159d320b870bc38211c18120c070b0382c1d080a1dc704ab8271c12ce1f4b331d7081618021fc50668abaa5200a5d630bc387e1c18121607048382a1c168e082904a4ac013480b1e2931dd85bcb080b1ef305c385e1c180e160704ab8271c1616167d14c77c016177a1e02d802c3104121a318ec802c24a419a21fc5232d95b555d524e9f2bb29176d78c2166905c385e1c16620c070b038771c150e09e77dfc85ad48875fbf98f819cda4ee4a7cc90486859255c3250a90f21924a484ca60ab0ef687f24de5dc3f9a2d287e0b07f3671b37957f7e62e0616f3477c8360c3ba60bd30be9859dc2f1e0c830b4187bbc2ec60a150fb9825ec1af609cb0ee5835ac2eb6163b05ad828ec4a9e701b368a82d343c3a091d4f7c87df5fdf31fdd05ee85e2417199ef984008cc84f1f21ffd326463be610021703553c835d416ea1775047a85e0c3e6e160f0487832fc3d7e0d01044087a0c1ade1ec50bb18285519f20c3f068e9c2cc11b60adb04e585f2c1ad608fb059d8953ca7518cf985a6a53e3e9f316f3047d9ab04e7d594f9d07c858fc123a6a99487c90bfc2de61f19044c8953cef02340129f98272cdefe097b29b2643e748a27ce112a7683e71ef21f19044c8953c680208eb04e5830ac12f61efb7f0463de7cef21e3305de82bccbf160a5cf3bcc24a42de6ba790605823ec19f61efb04e58772c18561e2b0bf5830ec1276097b0f1d823ac19e60af304d9828cc2e661f1f11ef858743c3a0b1d049f821cc3f3e1e1550bc87ff4b182165d0f34823c42de20b4f0470876642bf209f904ac834e4ae760c070fa3955e4f649a1798f148780c2fba17bd064482ea4d3d60b4f047087665e33209f9069c85b9418ce0a6706038581c3d8e08c722b16e9e63b66177d27dc971e419e5aa79840085c0d58f217990fcc8573c3d8a1763050a945ec2fd60c1b04e587f2c11f6177b7f046b1e610021e297cec83204162217110f888235c116e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4f0eccafd556eaafd68f46af6f14129da8d5cdb282044cfe21de104038301c170e55daf06ac3475f429a0d58494879a42cd20b31612a6fd5618b6165b04e585f2c3d9608bb040d88e3d82a9b755849d82cec139617cb0f65822ec1036c154fdaac5cbc1a3a9114edaac7c6411320c9979aa82b3d16ab8a554b727cd5746aa095f05ef8253d14aa98f0d1aae55542e0616f30ee982f4c2cee178f1990835ac1396097b54e287dcc2ec67c04caaac78a5538a15a168aa85844142252ff257f82ea41ad609cb0bf592e4d10ca0d1d558074556149e0ad705bb82d3d5951c1558ad096be413f215f90403b1154180e1fef05c39a42b1cab0d75045b8783c1a5e0d5f0f9f826fd34aa0c99065a85d3d14aa8914cd2aee255122af2550ba7a29562c22a9c4f92ac5855538a15a10f0882dbd44ab17634aca709563f8a6128c12ac7874123ad11569ac85f2c1156176b0b7582e6c10b6165b059d821ec2cf60afb6c2a71156100217030b9c87ce587f1d855eee29666c13f215f957caa81559b8adf95055abbe557b8ad5c4d02ac78a417521e890fbebc0149ab5df958b78b371456ddef95d6e2820035f2b17030b79a1e54dcbe0b39065c827cc17261f83066182b4b0f2b080125ad9c3542fd61feb040d8306c13961dcb0be587f2c3d960a1b0f4d823ec1a36165b0f359c0ecc3b6edc50b4482ad43d921ef1069282e0411720a64cacac2005a6b28f5950eca30642f960bc90ee4827e42bf20afb0fa08348536b20b80d8cac30043e060b99052c8596413ae1dd7047b82bdc3c5e0b2f0ed7b1a543b9ef89505a685d8c142a0ab17b54b8864ab15c695847cbe254169ae2950f7287c54162a164f04179547d39526fbf0f0e82475fa51e29584949e584104a1ff905138789c180e09070fa387e1c545e551f0b0e87874123a08710b57832bc1662746b0b347e256fb7e1f2edc4ac30043e060cc5056287b143e6abb1505cc829642cb21e5904eb8775c11ee0af70f1782cbc3b5e1dcf0be7954bd2e2a1f2f068eac8543e2a4a6ecb8ac78443ff20a7540f887874123a546edd8af2c54166e095f0f37a709531e1cb15e98a8575c2b9ebc254f0a74c57062a1f37065b835bd50cabe14c18ac300412529b65548a87e0419220a9106bb85f5c106ed9155c8a87844fa3e161d0bd882e1c63324960dc8af24543d6dd915853a9b0bdd22b7dbf0f5b6a4571fcaa9c4e48ac3474fa3d8915851f83475c549b115bedf8237ba22bddc511c7644563dae0a2f4a92684562e3e1da505d285f643e11be15859782d7d8c299e158f6ba5493dc2b0801530a85a041a2216b74b0a87b15cc299615ea32b9857384a0bd6d30adf47d8c2b0cb70b07ae193f42b0b4d590a6e85619320cb5056b85d3c149e094f05678593d10c9b215f80abb055b82ad01506b78573c2dee0bd70f37bd9c3b82b0b9905979f6fbd82b1ec5720a82e6413ae08f70f1782cbd07f2164ef20af105412be8724e20ac20042e0680a50bcc87e643dae15d70fbb833dc145efa64f80ac7abc167e86e4e80af805412be98f0f00ac2005ffca0a810b409f6fbffcb95253edf835d4196e160f0b9fb349530c98fe5c97282d341a3abbe565f282e643c5e0b2f0ad7821bcfa3dbbe5844a858bc16be15df0fef9f47b97cbcae50af087f841422d5e561f2826fc17fe85e4e1f2eb7941aea08b70f07834bc1abe1f3f70526b7970bca1f3d04d78277c2e7e7d1eeaf2c575c166e0cb7043b825dcfa3d85e5d4f2833dc181e090f0f478213cfa3da9e5860083104100e1e0706038241c170e0cc71517b9b942e0616f367728360c17a617d30b3bbeb939dcb52ff257fb13c531e295257d9265b962bfe46fef372c7abc167e15ff4372d5814b79dfae58bc787b3c3c3e431b2f18917e415fdcae586b78573c19de1eef0f379f47b25cb57c3647282dbc1ade15cf0ee7825bc19de176f063785f5c3dee0aef0f3799fc4100e1e0706038241c170e0cc715179f47c3c3a091d0477917e43eddc8e5860087844a60215e10ff09d404f2c216b70bdf8237c3d6e1f5f0fdf8343c2e5e0c4104038781c180e090705c38331c545ec0a50f0e82474df020bbf3094876fb36cb1f030f798290c2c8615e30ef182f8c2fc6090b0685831dc14ee0d8f05c782ebc3bbe0cbf0f7f87ffc5b5eb565065a9f47b6acb88655232755978aca1eaf059f857fd0e11c5658f14b65941352167721d7765962e0616f377328360c17061ff304bb85e3c10de1fdf368a85d8c3ddea9c55400824443d9e16152c897b996100217036d3283604173217990fcc8575c3eee0cf70517858bdf4cb0d2f5d32c26bdb0c9da65e93287fdc181e095f04efac994d5fe1e6ed932c5d8ca8a9d2658400878a548ca09810538859c419ae08f704078783c2d1e0d8f0fc79747c16ee94656a32c23e49bf59465f95285bdbc8cb17cb370569196fa3e0cb7059782d7d70cb173f7f92761961306a124cc32ea19510caff24d432c3475384a0c3ec432c20042e321f19044c83264116acfa5065b8583c16be0d01044082d3d538a15a116b073e9612521ef34352a76942b2a0b9504078953c1ad6176b04758272c2f960c2b063d82aec3df61fc511c78a2fce4f677812cc587b7c15be0c930ef785cc4cba9dda58ad0aa7133b4b0c010494a5a944a9e0d6b0bb5823ac139617cb061585fac18f60bcb055d87bec471e28bf3bc08274cb3160c930ff19c42c2b426fa954e283244152216910f5b820dc176e15c51e7582e1c2f0e0c070b0387a9c194e6a00cb52c335c16eea9c50b08923fb0d4baca905388335c101e168f06c787e3c2dee0b777952c7c54bb7e50fee952c5b5cd08aa9c4f152c35d4156e1e0f0baf9f47c2e320c99045a8953c2e9e0d6b0bb5823ac139617cb061585fac18f60abb0f7da629416de0a1154e266296471e727b0f698274cb31628bf06499c42c2b4275aef052c2dbdece25300e052c7efdfe4980a58fb196f3bfe4b08010b81bec94fa3e17750fba87a0c1ade1ec5050a85d8d5d2223df049dba715a5218725f99285bcbf64b) (ReplayFast.packedGroup 6 0xdec0f8c6c5d8d6fea08950b1782d7c2bbe1fdf7b54b1a343c3a0b1d5490bb884c8feb7f5044a834dc101e162f05af8577c3fbeffa8e346edfd4112a162f05af8577c3fbe7e06f546edfd42c5e0b5f0fefaffd5622a0b4d514682c75d919a28ddbfa822542c5e0b5f0aef87f7d591a7d1ef646eef956fe9ac8ddbfa858743c3a091d0f6f82b7d511a096f5bfa822541a6e080f0b1782d7c2bbe1fdf71b46a23736cab7f50b9b8283c125e175f041f823e4104a1e1173868218d3e1a6d3906a767c362c2ab7f5044a834dc101e162f05af8577c3fbedd28f386e6d956fea08950b17824bc16be175f0aef87f7c107ef40d0564b243471d20ce3044b8301c2c2a6fbf062385e9c18ae09290f79adfd4112a09950eca834dc101e0a0f0b1782d7c2bbe1fdf041f821a42c161e9d6f60b70842d66a114e486c300412521ef34db2adfd4112a099505ca834dc2e6e080f0507858bc125e0b5f0baf8577c3fbe083f20908334488e616850bd8877642bb209310b8f89ab418821fe504038301ce2be0c796f6085e7ba41b0c01049487bcd6fea159505ca85cdc141e092f0baf8201c3d4e0c410bdc9f293e81b9b655bfa85cdc141e092f0baf820fc1a9e1d9954068301c112e38e92c506a03612521ef3062985ff56fea09950aca8582c3c1616670bab85b2c12e9bff5dbfa822541a6e080f0b1782d7c2bbe1fdf56546dfd737ea0b9904eb823dc3c5e0b2f0ad7821bd4e6aaca958ca66fd6180209296eba87e041a220c91054887a4414d20cd70aeb82cdc196e087704bb835dc3f52a7350558b27d42b42f9f50b08878442dae17d7064c8305504aaa464fcfac7adc1a3a88653871ac854142217d6e4faeb2a5d22a0b4d4d7a85855dc2a6fbf6bea858743c3a091d4f7a85d8db5e99ef58beb820942f620b870fc38301c120e08970f13a6d95fa52dec1051b878ddb382713aed7aca97d2b299af58f7985ff536ca16d70eccb43d503e2161d0f0e8247417620bb70adb82e1c2f0e1f8706038581c120e0be7044b8279c2e2e0ce71c74b63d410da0c6d547a87e2c1a7a097cec7ac7c0d36ca16cd2a356a3d63e069b650be6831b43f1aa168e87ae6d95d6ea17d7041287c5482960b870bc387e1c69020c070b038241c17ce089704f38789c180a81f10f81a6d942c3a1e1d048e82edd26ea15b6f5bac5d8c142ab3750b96b886503e1b3758adb82474fc0d9375c1ba8790c3f1a0ba3040e60dd63e061e0d0411831b3baeb8e550b8185bcd38ea0d8305c18774c17a617d30bf987fcc2cee178f042782ffd84eac975054c82c75bb4ad564e4bae39d4193208b512a787b3c1ad6176b04e585f2c1796a9c50ad0b69d4f80a1611063f834748d058e75e53a82bfdf66a0b7f048e9b455538ada755d3a91d24af85ba75847cbc9d3b4eb1ecf3e02858443ec60c7ee53ac7875a4ea6d14f93ac3055678a1eeee93ad78c418fe9c250bb187bbb84eb0cc5056287b14196a1f35548a671d7ed6ad4750f62832d54e6ae0d5799a85efba8eb95b50f0e824741a3a0b1d49dab01d51b6ac875443a85a3da0ea16cee43ac303d47698875c83a829c42eeed075864cb7ed320ebfdb56fda83265bb69c075846b87edc3b6ebb3504db77ed7538a15a14bda8263c2e7e16cf45da8585544aa0aeecbdaeeed4121e0b4f0b1f824fc2c2ad934dddae94d5576aa2550bbbb76d3576bf3b53a80a2ed63c22edb4f9dac23bc3ede1ef75d9a64ed619ee09af4a5a68ed613be16df5d9a8337bfb6b170f7d9a8223bbb6b0ccf5d9a8233bdb6b1fbf0edfaecd4177d8db58f9e87a3c3efebb350f3f656d7742ae0d560dabc6d42f6e0a8f059f85efc56c20acf4e1282cedc8ca0ceef8dac78a42de6ee15064a82a5412be5e1ce0dac20042e060d810bcc87e643dae1f77067b828bc3d5eba64fb5ac2b25356a08d7067b8303c121e1e8f539ab42d41a3a8a55058766ad7538ad2b5066282b143d8a0cb50f9aa3f93a56b08010b81b12d41b0217990fcc87b5c3eee0a2f0f57826bc130694b5509287c64113208b54aaa652d63c3a091d058eb1cd3896b90b50f9b8257c167e173f585a87874123a0b1d049fbecd42c7db0b5c432b1853a16b88653e8f642d615628b550b088284531e252ff257f9f6fde68a176f529a85d8dce6a1e1d048e82efdb26a1dbef39ae2194b955a735865aae2538e6b08af0557becd612dabb358b96b64d4116ab3350f5782cfc2bfea534f99ae709419ddb335d19a828bc12be0bdf529a68cd62e06ad350bc187cdc2c1e16bf4c32828541addad35ea9aa94d5222abc25050a8573baa6ba9c5050a85854f809a535850a85855538a7dbf26bcb4a93b26bdb5554e28568563aa0b4d0f0885844cfe208070f038301c120e0b87045385e9c198e17271517a88d56c6a0acf056b82d3d8469b6358f1485bcdd46a08bd065e85edc151e1eaf059f857fd738a0ceef51ac2005646ac2350540859dda469b2358f9bb6f53a46b9b65611abc0d417ada2358517ba353846b08010b8185bcd306a0b830ee982f4c2f1e1eef0f67823cc2ec6097b0bbd87dec13961fcb061587b2c1836096b370a660d736cadfd557ea8293cd08af0358bb1a8765183215f904ac87f1419a245f9546a83554d3d1dfd5840087a051eb25106d7eaf9f542b9e8f59323f9bfa5afab0bcb1aa7bed63cfab08010b81aef542f321f9976126ef57a22a9594edeac20042e061775047a85e0c2c1e095f0680822041ade0b4f0bb19bbe43e3eddd50f0aba753bbab09290fe2984a41aaa0b3172ea859a413961e6906b5aa753cbab0c6b0bf5825ec179215f93b05823c412b2372ef4ead87e43f3da9d58f1482ea5f38a1e892c0d6c7572dca81d504af85afc187e0d1d4392607563c5209295e6a997e41422a80104038781c95fe52ff7daaa63c5c1aa0c070483991fd1eb2ee212a8082e1c198e0bc90ee48a8bd85aa16690f3482ea4908a785f0bf4bf08385ab1e290af4a83541751bcd5e66a859dc18fe1eef0fb19c06b99ab4aff297fbed5531e2e4d53edf85dbbc9ab17633871951552b2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83f59c683314158a1ec5065a87cd43bde096f47f2858743c3a091d068e87b7c15be08df0b98833442f620b870bc387e1c180e160704838225da41a0ca70f138e3a54451b38ddbfa822541a6e080f0b1782d7c2bbe1fdf754687b955952b7f5044a834dc101e162f05af8577c3fbeb11505a6bc63412de1f15048a8353c2f3e7d1f4e5487874123a) (ReplayFast.packedGroup 0 0xb7f5044a858bc16be15df0feface34196a7d1f049487bcd36cab7f504ca824bc2ebe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 87, 88, 97, 106, 113, 121, 128, 145, 173, 193, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h87, h88, h97, h106, h113, h121, h128, h145, h173, h193, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b44 b48 b53 b56 b60 b64 b72 b86 b96 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe07fe81ff4107837fb05fe0fee81f702f7701fe0eee8377017761dfc09dd00ee0f6ef076e0d6e837f00b761cdc0cdd026e046ee00dc05fd0cfe0faec1eb816ba035c1d5df06ae02ae8257402b83cbb072e032e86970297704fe00fe871701176085c005d0fce07cef0dce01ce876701676099c019d0f7e077ee049c06fd048e008ec35f80c3a1a1c0a1df80870307415fa001c0fed81fb06fb417d807db877b037b40bd833db0f76017e873f033f783bb013f415d805db0e760676813b023b70fb603b686db02db6036c1d6d06b602b6f825b019b414da026c08fd831b011b410d800db87eb03eb40f58375b05d601d6876b036b7816b003f43ef8035b0756035686ab00ab70e560656812b002b60f2c072d0d960596fe032c0d2d0296824b018b60a2c022d0e160616e042c002d0fe607bec0ef81f9a07cc0bcde03cc1dcd06e602e6c3398139a1ecc06cdc3598059a1ccc0ccd8233003343e98069be0d4c054d04a6805307936064c1a4d05260126e044c004d07c604c6c36f83d1a068c1a8de0a8c028d0e460646c11183e1a0f0c070dc06183a1a0d0c090d80430783416f81c1bf030601be868340418381b020607fa86fd02fd706fa02fa867d027d61ef40ef5037a0d7af057a0ebe873d033d604f408f50fba07bae07740b750eba04bac02e83cea0e740675f0d3a053a809d418e808eb003a0fda83ed01ed701da06da806d07ad60eb41ab5055a015af0e5a065a812d002d61f3407350d9a059ae1d340d35029a0d1ac1468046a1c340c35fe04340835001a87f5035f6057c0fd50dea01eae1dd40dd502ea0ceac13a803aa1ed40ed5e06d41ad5056a016ac39a819aa04d408d5c01a81eaa07541b5580d5035540aa812abe01541e55072a86950295602541c55062a022ae097c017d002a0fcac1f280f2a1e7c0b95e03941d9506ca073ec0b28132a01941e95c1d280d2a1a940a9580a5032540928112bf033e004a87c541e280e2b0d8a058a80c507457068a048a8045038561a141c15040a0ff2f07f203f286f902f961de405e50d3e0cf2e01e41ee507720372c35c815ca02e41ce5f06720472829f43ec81ecb013e03b286d902d9701b20eb281590259601641e650d320132f0e3206328119001961fa40fa503d20dd2e1da40da504d200d2c3d481d4a1aa40aa5fc054838fa0f2505920192c3a48384a0c240425c17880b8a09c401c583b101b143588158bc0588118a1f441b4582d100d143a881a8b81510251402883c8b07220322869102917c3888188a084500220fc2c1f080f0a1b840b85c07083b0a0d840585826101a143508150bc18f8050a0484088587c103c14360808fb80c10141412083c0b07020102870103017e0404087d003e82010001603f81df902fc04fce1ef80ef9037c0d7cc15f005f21cf80cf9e04f808f9007c07bcc0ef036f20b781d79c3f7802f21e780e79819e069e414f004f3e1c780c79043c003cc3f701f7207b81bb9c177007721db80db9816e026e403703d73c1d700d721ab802b9872e032e409701173802e07ce41e700e730d9c059c874e034e7fc0a70127201390f1c031cc1f7834720a3807bdc387018720438003981f600f643bb0377bc1bb00bb209d801d987b603b640db035b38736023641eb00eb30dac05ac80d607567c1ab00ab2095900ac0f2cc1cb00cb20a580259c08b010b200580bbd83e606e6417300733c1b300b320998019983a601a64353039338226002643e30077b078c038c86c6076f7e0b180dbd018c834601466091801190f0c070ce1a180a19010c060cc10300b7a1fe80fe9e07e81be905f404dec07d01bd219e809e9c03d03dd20ee806e986ba00ba4037839d3e0ce81ebd027487da03da61b680b6901b40eb4e0d680ebd04b400b4c3cd01cd206681a69e0a6802690e340634c08d000d21fa80fa9c0f5037520ba803a9876a036a40b501353f806a07aa41d521aa80aa980aa072a419500953822a002a43e501e5303940d9482ca00ca7874a034a40a50125300940f14838a018a70d14035e828a008a61c281abd06140214f820a000a43f920fc807c986f202f2407903b93837201724339003930d64056480b20732783320132411900193055e0da487520152704a400a487920292602bc044904240024fc1f1037120b8901c40f44c1d100d121a880a89c0510397a0cbc0c898122002243e101e13c0e1036120b0803098742034240a1012138042078241c100c130d04025e808207027c1810101200081ff1822f002f40fe037e382fc00fc43be00be30cf80f9e83cf007c787bc03bc435e015e301780e78833c013c70478007883dc01dc61b700b7101b80eb8ff06b802b8825c402e03ce30738039e829c009c70e380438801c03ec61bb00db102d804d8f00d80f5883ac01ac60ab002b10e580658e00b01f3103980d9ec3a601a6205300931f00980f18838c40c60346305180618810c020c700180fe883f401f461bd00bd101e80ee8f06e802e88674027460b3c01d107680368e1ad01cd106680268c11a001a20f501b51f82d400d443aa20d50055180cf0254402a03ca380940714408a010a300280fc8874f034f781640264403203d2303480d4880a407247064802488224014f600901f1107880388f824f074441a22051009118044078441c200c238684028440420182302080408800407f87804f06f843bc01bc30cf004f087b803b8703700d7082b800b861ce00ce102700470fe1f600f6103b082d800d861d600d6102b004b0e01601e6107300d30c14c004c21c601e3de046000610fd007d0c0f4037420ba00e3dc3b401b4205a0063d826807a8434781d43e1aa01ca1065081280228600a01f2103900d90e0b200321051e0690c124002420e200621e1a200a2101100210c104000421fc00fc1c0f8037820bc003c18770037040b801383f00e00f6083b040d80358305600160833001307046007a081d006d060b400d4102a004a0f0f2007208290008f602400c4102200420e00401f8107c003c0c3700170203801d81f06c002c0806007a060e8006810d400540e02801c8106400240c1100387a00801f01e07000c3d021e0d80c16003a020d000501c12003c0206000a0187000300410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca904548342414920e809534c248c1b7a0e6304d18b1a62fc60be307be491a618f6082b05bd8882475512069876182d645a920d83061382e1c132d2ba984d38221267530c7b04bd820ac1a560b7b06838241c5e1129a985d282bc263530e8906d4486a619d62f2905b44baa616d20a51074049aa61e061fe89d54c248c1cf6097b0495834ac1a3609070502838141ce60a7305098fca61ec609a29794c3c0c1c453729876182a741d3a2bf104668360a46530b031e94c250c16152d2986008324418220d1104208361c170e0f2705338d0a26c530c7b04bd820ac1a560b7b06838241c44122f089a14c5f44174a0d4505a282f5413712029860083ea41dba09dd06ee82f741afe087f075f8b3245a9217d105d28d52418220d111ec48210411e20d8706d882e1c11d20a6715f848b2616d20c0906544b32618020c2705138389c170e084705238385c1e2e0c471f44821041d620b2d066e48d2615060b0a9ea4c352411512d49992483ea26a930fa91e2483ac4165a0cdd058b83c5c170e084704638289c6902324984ac82d6411d13c49860083ea47b12348104ac82d6467e208e906138389c170e0a47070b8311c153a0acd04204f626180208c7066382e1c108e0d87048b821047d130acd04e882a726d130b39064249a26105a086c9d44ca64410d92a89849187fcc1c660d331644c268c161608fb049583c1a5113088307114c22617520f99042c82da25e1309230ff9839cc14e60ad304e988c2613463d09861982c2a5a130f550bec8c42415e9390995048351252130a1904744c4261bb60bdb0415824ac16f60d1b11048201254131ff507a24c8261c860b689104c248c1d2628f09604c29c412e22409871083a027013347105bd4a02618f6247104bd480262faa0a189ff8c32e418412ff18495839ea6fe30c4305b449fc6100a0d2107024afc6106a0b4499f8c30047e020fa89ef8c2ee453e12df184d482184178e0b8707a34a7c610021fe504ad8356c10560a2b070d830ac76e12af184008248c14f20c7904d183a0419f638f1879582caa51e30d9304d14c3c61f5209a906d482724151208e893b8ca2c412353b718502889c41009337184158301a46e30a3d1eb8c5f4415e12d71861e8d5c617620cf092b8c200418b20af506ed82f6c1056092b0fe58346c140a2a71873083d841d01227184a083a0278e30f9705c38255a68e3082b063d491c610560d2b05bd8241c63c120718bed839cc1a5609069bd8c210415a208e89dd8c258411c20e8099d8c241c15ea0d2b0bed4b6c611d209b11908496c61a46086314a8886c263630b870463486c61f520d2304318874410ae0c5705588211c148e0d7105b38389c1ba20e4516084a2c614560e9a9858c3ea41a46080b07618231c198e0ac705c38211c148e0c27059383e9c1f2e0b5705a38399c134e0e97064282c4c10c60ae3067183084118a0d45055482a241b120ef5061a8261411d20dfd054583f1453a127d186718218a77a30fa904638331c170e084706138399c11d2083504a24a7461e860d9898e8c340c1c4521d186008348c16720f3904208218c55a3094706a38295a45a30c0107d483acc1d860b05055383a9c134e0b8704238291c1b0e0f4706138359c168e0d2705638225c78a2084105588854252a308c705c383e5a42a30d7106788f6441ba217d10474838f41d920d5d04304f14618020fa9075983b0c1da231a106b882bc41f820bb104d8838f411d2089d041a828624723083504624f6461f520d710492837441b6a08e894c8c24ac12753191841582dea43230801074082b846d231fcb041582aaa752338111b884aa461e7208629948c30041f520f97062b8295c170e0a4706a38231c178e0e2704a38c4426e230c0107d482a9c134e0da705c38291c1c8e0d87061382b1c104e31118420826a41b520dc115084d846154e08849308c2e1c154d3a1185158281a54230a891d504c8461f520c2706b38b04611d20db5061249046170e0d669c08c2a9c6f02301185c38309a40230fa906bc82ac4110a0d7113b0837441f2e0c5705c38291c178e0e2704d48a7861d9208e898f0cb684124521e186008231c158e330105c38291c1b0e0f970fe38269c4ec209a906d48221417820ba104204838666c209229fb0c2a9c16092f6185e983eca6ec30f79043149d861a460c5304298218a66c30c6d0436825345ac31fcd04d14d586100209230636821b474c20c1307408253413453661841e8d2024cc30eed052e4e98612461fcb0595820ac1e560e3b0603833ec10da0a7307398304c16c609a297d0c9e8414e537a18603829ca4f4309230636821b4149a0c1304d14f6861f7a0dfc96d0c29cc1ce60a3306698268a53430d7904424c6861f520ed10610835c4151209b104744ea8611d20c9906b84ca8617521ff30ffe8200c184534a184008248c1e22089117008229461822821074087f2c1c560b2b0415824ac1e56081b070d838ec180e0ceb067d8930445820bdd05c9829cc1ce6222105b1831b24443092304d18284c180a0a05064a834e250430801049183c4411222e01186083a043f960e2b0595820ac12560f2b071d8301c19d60cfb126082f7417260a73073982b4c458209a30609821b245830ba90ff98242c1a160b689260c2ea4197e0d9f05b44c30610020923044683234153e08df1a008fe0410560e3a91a0c2bc462820cec96a0c3ea415e20cf105e8832c411d1314185638291c3fcd3e4186c38311c170e0a47046382f1c1c4e09a906d483ea415e20cf1040c8326411d13041851e8333419d93f8185ee82e4c1f593781860083ea4134e0da705238391c158e082704d4836a41b420ec906b88206411d13e8186d48348c178e17c705c38211c1f2e0b4704318273418413481860083ea419e20af10758836c47e0309d105e88dc06108208e906238291c1c4d330186918231c158e0b87052383e5c134e0c85058282c4c18a608629700c20041752096f05b783bbc1d020b690715824ac19d53401840082ea43f960f6b074082f7c16d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f35849189f5412660a3304d98ccd2566b0d0306114ccd6606a096307318c254105608bb06818aee2526b0b7904424c4d610020935044a8d0d25c6b0c010691835e416f20841043182b441f2e31b106b84d0d61c920a15044c822841cf1303584918268c1f260b7b041583bea4fab0d0306118390c5a2933d5864882cba47ab0ac716728291c16f22ba892eacb5241ba20d7094eac30041f520dd104748309c144e0e2705c38211c148e0aa705b38311c10820d79120283c1251ab080105d48248c3fe609330519826cc6f2a0c7b053d825ec10560a2b069587f2c1ed617eb05bd8341c19760a8705358241c13460b0b1d9c8220c1ca2395904a88aa941d020e7105b48a0e410ea0921044c4de5612461ff3194a8268c12c60e63184a820ac18d608bb06038bd9411060c8314fc82c2c1c620a7117ac839445271329585bd823ec1056092b067583c1c702a356511b24c2563fe60d0711dc82c2c11063c78938ac2dec11f6082b04958301c1e0e2178968ac3e0c5df1351591f288dc24a2b0c7b190a8388a522b220905f74c45618020d231820833b411da08630566822b410813215849187fcc1bf60c0706398298c67c9381585d4838c47cb20b68900ac348c10c62885117283e5a4fcb099305498268a57cb0847048b4cf961b160bd291f2c2b1c59ca3285052383de4575139e586918309c1c4e31a505c38291c154e0c570642822141e7237609172c2e1c1af236109672c348c118e0ac705c38291c1f2e09a713328218a5ecb09231b82831cc143a0a3304b18268a46cb1ff306118220c6cf135658635822ec18f60a7104a88a764146609b3141c4d99611e6084a9332c3ce419093a6586038c094105620589132c34cc1e6a0bc49632c2ea43fe60b03078182c2c16d20d33139c4fe961f5217d106e883efc1f3e08e895d2c25fc10be0bbf045f8b6965a9223709ad2c28f415e125a585d48d2643fe529a596a48d982634b0c0106138389c170e0a4705538311c7ff12aa584918234c660a0e729e52c7fcc180e30251252c20ac11060d0705854c29661120a229052c334c50893f258ff982c9419ea0a2305a583ccc16161ffb051582c1a5a4b08010491831ec14f60e7b0415828ac12560b3b05bd836ac1976093b04f68268c19a6099304268247418da0a4105a84c096180e09070415834ac1ed6097b18448388a578b0923045d831ec1c460cf51844833ac15d6092b0695823ec1e7609a304f68334c143a096307394cb16498a0a2307118320c110627449262c248c18f6097b0415834ac16f6090710a28268a4e8b0ba9049187fcc6832082b060388514134608fb0495833ac1e0e301890a2c264c19a60fb29722c24ec6c8b0f8d06d6499161f52080b05d8830f415e2080d04a28355413092445845f82ec4103d284584c9839ca608b0cf518448f61414e52f85876e837741ee20cf10be883e7c5a9123858415825aa7b0b337107b54b61614460e2307218a7e2730b0923067a8c22418e60a7306758298c125608fb04d14aa1612420e809942c3004118e0ac705c38291c1b0e09a71ffc4a2161a4621d10431832144c220f969b82c31ec180e0c2305ce831ca660b0e63042548c16105621049e82c7fcc1e360d9b068382a1416160d3306e24841618f60a229f02c30041e0a0b3904208361c1f0e0b8704238231c16ce0d711202c39141849380586428221416f221d09002c324419bd3ff99b44821025ff30841045c8218a4ff30c9107074efe619220f1105a74cfe63fe60c7b04bd820ac1a560d0704838b36253f30ba90ff98220c19062918977cc2ea412460c23064182da41ed608eb0415828ac1df60c0704dd831cc14c617ed07c985f8c18b93779849182a4c132609a305bd823ec1056092b063d8301c1e0e217904998c1e242f31ff3063983b4c6cf334b90585499e6168a0ef507124a9e616060b0a993cc3afc147a3b989e3cc308c1c860b9d068e822ec10562d58983cc248c3fe6099304d1823ec12560f07165c4aee618460b9d050e48ee617521ff307b58341c1616088306118390c173a0b69050e837a41576084b069583a1a65730be3066548ae61f060c229e5cc21d43fd12cb9944482c2a69730a430511492e612461ff3053183b4c13460b0b0bf18290c12b92739845a82f12767309230ff9828cc126609b304d182c2c12c60883058e4a4e610021ff30555831ac11760e7106f082c8450720c23044187fb416160a5d0583828ac1375283985d48248c3fe60e4305ce82da419d60eeb049583cac11f6088704d182c2c12c60883050e4a76617521ff3126c8290c1c860b6907b583bac10560f2b06038221c59b30c73076982c2a49b30c23060e87fb418e60e5d19cc8301a5eb30d070783820ac12560c6b07158f7a41ce13d59876a821125ab3205907114d5661e060b6892acc372413513959840082ea414620e3117544f9663fe60933042e82c2c15060c22952cc248c3fe60a730739828cc12662218922cc2ea41c4609e906544c1661c4a0e1e902cc2ea43fe60f6b068389e6646920b689dcccb4a42fa2361899ccc20ac1d752399860083ea41d860d87061382c9c172e0841047483e841e5a0b2d06618366275330ba90ff98388c14460f0305818d26618860843148c4e2666a920d7e944cc20ac1a56097b1f8ccbca41c460b031a0c8288a76330f8305114ac6617521ff317948388c14460b0307218290c52330b69058583bac1e560886970cca9c4100136199e7482e947fd13a19852083a0254330e33069988866134608d305854b06618860a229a0cc2ea43fe60f6b06838c0667a520b68900cca78410813fe99eb4881a45a920e9d061382e1c1c2d33e9870b8c0445a913de9840082d8414c20e8092f4c2ea43fe61fcb0715820ac12560c7b067583c1c5e520e23051188ca416d13ce9846682a74122e0d1704238351c198e096714d4820341a1a0b4493b4c39641ab208e895b4c3d2c15e93369858188da616960b0a9eb4c2bc4198e084707338245c1b2e372898b4c2da442d30e0906544f9a61002) (ReplayFast.packedGroup 6 0x8bd055e82b041e992643840082ea414a20ae9074083c8416512c43871683df2688726030511831ec1cf6097b0415824ac1a560b7b049d8241c14e6338393448d582470720e1130e821b25b07092305b18358c1179398384d18304c1026097c90c1c2004175209230ff98dc0c1616094b06198b1f416c60d6306de824a41c120d0907be82da41d020ca1044c4dc0e10020ba9049187fcc554a098b04d18304c10260f7d0494825241a920dbd05b483a0411821fe89301c248c3fe6084306218b97474ca086d0636839cc14e60c1305b18362c58f93ffd8be883d64673937fd8683897724ffb2e5d073e821b257fb0d6b107e4cff6100232fd12f4835241d020d0906548a7f612d60d6b0415824ac1cf63f189b7ec7fcc1a0e3d05079a82c2a65fb08a913ce825ac1ad60c4304218997271fb1ff306058e8f261fb0b410740483f617523e6918b44bdf61c120b689bbec31ec1cf6097b0415824ac1a560b7b049d8241c5f41257d8ff98388c66d20a2298bec248c3fe60e730539882941da62c7d06198304c1616289d1c764b1f612461ff304d18be7416f60b4b1182481f619a60ed311844bef6190625a49bdec2e1c108e0c2706638cef611d223bd86d8833c27b7b0b5d06cc4b6f61f6a0a8a9adec7fcc16160bd30683820ac1bf521bd85ec823127d7b092d0fee82db26d7b0d2304058394c1aa60b5306d183c2c64f12cbd85c38aed2697b0c0107d48361c184e0b2704208b87411d12f3d84918386c180e3b3d85028284c14e5333d84918c224608a0f6b05098c9724a7b3add05114e4f614f622ed04bd4c4f61c463025053d839cc14560bfb05e94e8f617521ff306c583e2c1ce609071d32834ac2fb6097b104e82bd2407b0ba507ac85f44147a23711deec267457bb2be506634cf7618da086d075083b041d0135dd9df6820024bbb0ba90ff982c2c68320b4b046585fa467620a72936ec2e4c1b7d3add8ff98210c188620591d32820ac1ce60dfb19f24e37618020d2304638331c170e084706c383e9c1f2e0e6704208261410c61fd1075c85f4c7211395d878a8327a52bb0aa51e2e4c576107a17d104784f9761c223c50972ec38ec1276265d8415824ac40b22bec992ec20ac1c360a049e2ec329c1ace09f904924917612460f630469838146d3a082b070d4be7612462c890ff949e761152396d05114ae7619820e8099cec28f411220da905788d676405a1fc692cec26a461e20bc904204c676170e084706138349c5211369d849187fcc16f60d0705858c1d474da0bdb07b1824ac1a360e04944ec20ac1a0d309d84c282d12413b0f1905114fc7618020fa907cb8315c14ae0b8705238351c178e0e2704a3836a413520dc90be48c87411d13e1d94368288a5c3b0ec907d8836624c3b082d07404e876199a0862950ec34b410c5321d854482102443b0fa9046382b1c170e0a47061387f1c635208e8900ec3c241d013fed872d833925fdb0fb907404dfb611420e8093f6c230c1b313bed86b08b2d257db0e7b07114cfb610020ec1069c4f7b610020c7b04bd820ac1a5617eb05358226414e22eed84908e8626ddb0899041585faa75db0801050282504100922ed8515834ac17f6090705e9839ca71db0e3b063d836b4103a0e229fb6c2a841d012f6d8fe4821026edb0861042049db64fe208009db6c20ac1ed52b6d8be48210266db27e5049148db61c221fe104204b5b61f1a0cbc9ab6c3ca44adb0e231cb6cbfc41ad5296d8488820441081216d85a483ca27cdb0c010688830441081266d85a882c7274db30751104881c264db0c01069183a94190a088505bc835e45ff1286d863d8c6b41af9206d8613823a27f5b0f67057382994122927ad860082c441422084099d6c340c595923ad93b483ea27b5b26ad0ff94b6b61f060bcd1d8c825f418f631ad841583eea435b1fd9061c837525d5b0b1507aa82bd24d5b0c7b04bd820ac1a560d0704838c7d2595b3b2d0bff831bc1a7e3f2c9456cc0941ce530ad863c83ee419693f2d91968264c50123ab49396ca68470093b2d86378e9d4629a3d2c9196ce43475693d2d849187fcc605a0ca304b9835cc16e6087707478d8b25c5b0935057a4d8b67aea0801115c831ec14f6082b051587f2c1f760bbb16868ded41001302d9fe688ae2405b0a4705634ff3612461ff3063d829ec1cf6097b06bd820ac1456092b069583cac1a0e0dab065d82eec150e0eab05358241c3fb633b51a3a831cc60ea390d04998364c12c60e63050e82c7415da0f9d05858aa9413aa0ed51ca68200416a228d50738834041bc1394d840082d041b79314d84008248c12ea3d8d0500838041202384d122682d341b260e6305af89032489b390d115c4e136100209230ff9825cc16e60d4d07c18308c14f60a2b065d82eec4f693d8d85af896347aea347492c6c2ea412461ff31446835a410ee33b5045d832ec157625750415828ac1a560e6306838281c1d0e29f49446c87d4100209230ff9835cc16e60e8f115c831ec10561fcb07dd8b4361d020f830516825f2721b0923063d825ec10560d2b05bd8241c6ce9260d8ff98301c140e082b05158341c150e084b0585490365fea0a1d065d828ac14f632a11f9a4bfd63fe60aed1b82892d410560a7b04bd8341c14560d2b05438241c53eb084b18facf2d418e521f585d48248c3fe60e23063d829ec12f6082b0515834ac16f60d0705dd82a1c120e22090639824cc1466303504b18398c554a08bd060182c2a7aeb0cbb0515829ec457125758491822ec1976082b051582dec140e367584d1828cc18e53a7587398241c1a56097b115c4f1d61c2a0e94963ac23cc1345347584008248c111a0a8d050e4c1d617521ff3052a8395415e937b586a689ed6163a0b4104de4aed616ae0a8a99dac20041752099106c8834726b6b0a79043c832d2736b329113b04a6d63fe60f6b0775820ac1e560c07044388ad2756b0f83159a4aad614460a4316c248ad614e63cb5849982c2a596b0ce107404d2d65c320e04925acdde47e6a2209138a824cc5b09))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd104a24d16e1c360d1b0415824ac16f60d0707038bc225f370d23040583e5c16ae086306f982a2a47370a67073382e1c108e0c2706638d72a533708d10ff44c66e12460bd304d18c6441bf5369b92088231a4d370ba9172587fca5537080104918c26c19b20ad90fe7832bc180a32eb108d4c26e56360a29077f82d7c5a360c7504ba8abaa563731eb1a8d8b46c152a09ce968dcc3ac47d5351b8ff98282c1c160a4f054a8b06a42371ff3070d8346c1056092b073d8381c1c460a231225839ca58370923183a8376c17b617db0415824ac1a560b7b1b4e8346c120e3b3d04d14cfae17760ebc91f5c91a41c460a230ff98e3f44d962b6b1a0c4c7ae199e32a1054a891a25dd71ff307118288c1b1625a49575c32547a2532eb870d8346c1056092b0683839ec1c0e294b05394c3ae3fe6246907118288c150637fd13658adae10560b4b1bd048dae1a36093b16b5c3814140a33dd04004e5ae10020d6b068d832a411520e050502833047ed93a6b85d487f2c1c56082b0495831ec4351346b85118310c6ab1386b9b30820f477b9306b92ce8300240d709b505454feae154e09a705c38291c184e0ac714d24ceae3faa0a8a91d5c31ec1cf6082b049587f2c1ed62bfc94d5c310c12923e1c90d5ceec410013eab87cb8315c6d570b8705238231c1c4e29a49955c28f445570c0107d2832444ec20f97062b8295c170e0a4706a38231c1c4e094716a48acae15e22d41121548cae1cfe0f7f14048ff2a6a570c0105d282bc419e20ed10658821027c5725cb07d44b8ae1a4636bd0431498ae147a0b6d05f387f9c170e0a47061382b1c5b49242b84e882102705737cb07d44a0ae2fa217d3054e480ae10860b0a9fe5cead41cfd2fcb84e88bdb26f970be70ff382e1c148e0c270563823a45a9223bc9ae5cb52462b925cb861382c5c11d20db105a1823727d970e3907404bb2e1316354a9b65c2a5417dd26cb8ff982c2c1a0e0f070415824ac180e08fb11048bcf41ce6245d17ce4832e1a5217e5057a4bd2e1a460ba307d183edc5a952b4b87d48309c164e0d9904744b52e151e290a9aa5c248c18e60de307394a52e3fe60e23051182a0c46d12e4b8bf48ada440b1264b8400825c468960a51079083a0278970a6306394b12e77f20c4e9a25c5f741ce1244b86c58d06270970ba90738825c44c860be912b64be2e12320c31187e82ca277170ba90ff98cdb416f608fb1d85820ac12560c7b067583c1c43170e2306218210c4f31368b85ef832fc6542380919b64ca2e19060e229145ca5b418013c8b85d88c572591708a9122c82c6416d1388b91b6830025117085505f74c22e18020fa904d4836a413120e89100c4ec2e16f608fb0415824ac18f60ceb18524d42e6de60dbe9285c248c1bc632b89485cdaf410fd310b85118310c14460e230421881624c17080105d48248c19020a8104f8837c413460f2911c282dea5017082b063d8ea6240173bf90448823ba5fe721b30ff94dfce12460d07058383c1c10560a2b04958301c10f608fb0739829cc15a609a31f79c204c5de70c1305be4dbce19260d3f06378cbca55e709d31eac4cbce6d663db30537899ca59e7092304d182f4c1bc60c729479c300450a62015055382e9c19660b79069682e1c1a8e0d8706b38395c1aae0c17044983db42fe60acd055a8210410e209249339c273c11222915059f82ffc3ffe0b8f04bb839fc1f4a085507ac8d45240e708c7056382e1c148e0d8707cb8269c64d933b384918c74c3fe53db38ff982dec11f6082b0495831ec1e0e21b385118388c10862a789b59c2e641cee0d8f184483dac11d60ceb057583bac10560a2b0495834ac1e560c7b0603826ec11f60f3b0443888241dda3dd305378273c11220b3f05ff82fbc1efe1fff05c7825dc13fe0f5f073f821541f4a20329e19cff4c1c9e0acf06278233c1e9e3bf91019c8f946cc13fd3844882fbc1efe0b1f04ff83d7c1cfe23d51b304f74e3fe60f8313a983f0c730a0b031e5a4c74e55a60c7304e98298c161609a3079a8cae255a709230ff9826cc1bc60d3304d182c2c1cc60b03076a8212a41a72c6904914fd4e54a60ba897a9c3c1c4af9375384698d9924ea70a3306168317256a70ba9049187fcc194a0a73073982e2c11a6098b04d18204c18263c5305b48310c1efa2a53848c834647bda0e709e29c2004175221a3057483c2458112853949a8805260a7374304648b10a7f27329318124be4e3fe60c0b07698f2941ce52b9386038a264120d2393840082ea412461ff304218252c186609a305b18358c1b7a0c89044483a046e860b689949c301c120e082b0695825ec144608430621881626127344307118c09418f60e7b0539820ac12560b7b049d8ce0a7a270ba9049187fcc4c460e231812831ec14f60e7b19d48ddf41ce60a730415828ac12561fcb07b585fac1436085b04ad828ec1f760b7b0683837ac18360c3b05dd82a1c1a360b5b049d8219454b2334314718210c18860a7d063e82c2c16d22aa507698262c134621a3050983c241c2a2221074a4a38e17520923135182da454c6336304d18304c10260f7c99b1c200412461ff3155282d8c1ec60d630585836f412960f0907be83a041d420c051e3a4a98e100209230ff98ae8c16160c3304d182d8c1ec60d6306de83c241d020aa10664830141d292ba3840087fcc554a0ed304c58868c1e120e811110833241d2921a38400836f43fd208c107a649a8e100209230ff98cc8c16162aa504c58268c14260c13040983df46e8608c9074083a54180a33ed0660836f2664709230ff98252c18660d331ba18268c1c5a0f6307be823241d2a097906024988e10020ba9049187fcc16060f0306818d10c4b4a0a23063d829ec12f633a90415828ac1a56393d0fe583dac2fd60a3b07dd82dec1a0e08ab06d5829ac120e0b2305b48a96416160e7305398252c16c60f631ba183a041c5a097d07be82cf4123209c10738833426e87080107a48226419420f7c99a1c200412461ff313d08b60c13460c33058583b4c1316) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8f05aa823141dc60bc104dc4ae3e17521ff3057a88a3c126a393d05b489a6c131621a298c7c27d42fea09250462836e417b208049d47c24b4638e0b6c9947c2e947915228f84008248c1ac60f6313b68279419120e809847c248c1c0a333d1f944bc3e1c5608fb11048a83a761f09230ff9831ec12f6082b069582dec1a0e36fd048382c2c3fc60d331e258268a6c1f080b04458956a741f21ab1d234a83e5c322a9a9907c3ea41a460da506298214c13fe0b8f04bb829bc1ebe1fff05ff82cfc10c632ab1aa383e5c18ae0a57119582e1c148e0d47061e8231c1c4e094716a48dbde6a56275a937bc388416613af784988226255ef1ff307b583bac10560f2b06038221c4eed38f78ff9831ec12f6082b06958341c120e2777933b82c2a76ef0c0106c383d1c6ed92377863d839ec12f6082b0495834ac3f960d6b05358f7a4446d2e7794058341a6cef0f3506e2499de164a0d3305394a9de1e4a2af2993bc7fcc3f960e2b0415824ac18f60c0707838388c14460fb306c5880aa6f6f0e2317de8288a776f32ab073f4aede606e0f75063a825d4152a3a990491831ec14f60e7b04bd820ac1456092b069583dac1f760b7b06838261c1bd60c3b05dd824ec13f609070539831cc14c62b3704518d05c1f252b3786378248c771609a305f185f8c17521ff3141b82c2c67f20d8b04c58d8de546e0b691d1bc382443452a3784a48310c1ef92237840082ea47096344b04b88be2c16d1283784218942a606f2267104b8915c6fad2fd790398b5c26faf0801049189b5c17f236d707518240416020f2304518ea641cf6092b04fd83e4c7aae0fb29b6bc31bc67f926d7952b8dd5c16de33fc996bc200412460a7306398298c606a0dd30769892e43fc60f211b7e8f05a6eaf080104528ba5c18e6090105808f55e65fa0949172b831ec1cf6082b04958d0041ad62168972bcc42c5dd6082b04b58916254af080104918336415b20dcf045287fe248af0e1b068d82c6c1056092b069583dac602d379786e9831ca4f2f080105d4831ec1cf6082b049587f2c1ed60d6b116483a02532f0a571f558351c128e228a974bca25c752e3b0a934bc8eac56313a9784528a25c48d20b7b047d820ac1256096b0675894ea512f08a511048aa6a412f351707b5820ac12d60e3b063d832a41c460a23148b83cf417593517908b8c45c718d3917944e831ea522f0e7d197e4c45e53fa2168908bc288c4f3a0e7b0495835ac19520e0905d48885e12920b689e0bc2ea412320d309a0bc20041246088d064682eb2602f0e7b05b58fe9a7fcf3a89073d4bf9e1d860bfd04668e69a77cf0c0110398e7944e5a0aa707538269c170e084705238361c168e0d27044b8d39c10820ab106bc835c44baa22d107228c84269cf0b391f2e4939e1d020c4d05d64a39e1c4e39e505238315c4ec12f679aee8a99a6ecf0ba906398c094180e09070415834ac1ed6097b1a354959e62ba17d11e45836c4130a29db15f8820d478b617d304dc4a99e17ba0b93154d4899e180e0e070483820ac12560d2b07b5835ac12f63fa7929d8288a5f4f21ab129d4de9e172635dd11b54ee9e1b0e36ab06234ce9e2fa2222691d3c3ea41c320c4304748a4ec104539a7860083ea41a460e0d04fa826546cc208c7066382b1c170e084705238361c1b8e0c2705938329c168e09170ff383db4165a0d2d0420820a410c609d1045c830841e0a0bbd05c4837e4193a08e905d88f6f25c4f1fc9047e85f4411d208dd078e82862444f0c0106918b52416b20c2707138249c70560b8705238391c118e0a6706238319c1ee20eb11322821041d720acd0431834b41ed931c78ff3880b46cc13ec786038381c1056092b0fe583dac1ad622c7970c883f2798f087306038cd1c1c0d24c78504885b2718f37f105d44a31e137e0c9106f74831e1752088306418be7412860b689da3c386c1c762d6a99a3c20ac12561fcb16a3cb86472d5354793b08ab444f593947862989d8410a60f9712d882e1c7ec1364784008248415913a4791c182002548f0d0907404c91e5a0e32871fc98c24c14e60e731bfd8f6cc75320c7b053d820ac14561fcb07b585fac1f760d0706f582eec150e368704e74e61e17520ee906ea4c61e3fe6262306c583d2c1615368791d5831d412ea262310c14ca1e17521ff30ffe8200c180632a1063d829ec12f6082b0515834ac1f760b7b05dd8241c14e60e731e83cc01c12452d0785d48248c3fe60a29100387ff410060c031950831ec14f6097b0415828ac1a560fbb05bd82eec120e0a7307398c01e5b0639829003c3ef461262e7b1bfdc2004175209230ff983e0c7f263db31d4c8210c18860a730739831ec14f6097b1d358b97410560a2b0695832ac1f560f6b07dd85fec1a0e205906f5830ec17760a6b05b482c2c4c76334304ea8be4c11a6098b15a983ccc11620a7d043e8868c142609a1100e4b9ee3fe60a231d85831ec12f6082b06958341c120e0a7307398a9644c7626bb05858be4c1b7e200b059f829bc17de0e7f04ff87ffc17fe0f5f05c7825dc1efe085506d287f741eb222ab1a8a49aee12460e4b06198268c18c60cd306df82cfc14de0bef073f827fc3ffe0bff07af82e3c12ee0f7f058f821541b4a0a910fee88aac51e5253b964582ea272770cb906f24a4ee12060bd10bea83a2414312e3b9e458da6c1c49263b84918a8643fe52a3b853f83c7c2fa20a3d05d28887415e1243b86008348c1d1a098d17ed480ee146617cd062e4bf6e4fb60ede9bedc30cc14e527db85d2822444c552bdb859682b7267b70eb9061048f6e170e08c704784b76e1a46080b04a982d4c60b129db86008dc041f5121db86138eb6c170e0ed1046382bc275b70c0106138389c170e0a4704638311c19e20eb104204a36e13c60862986dc210410c617c9055882be410c1275b84748374415e12b5b86008361c152e08410be482bf26ab70a8915b64956e19162f4a9cadc381452b70a05051c830e455e13e5b87d48231c198e0b8704238309c1cce239104744f16e174a) (ReplayFast.packedGroup 6 0xc612030828341c1a09f507ca8a22c167e09ff04bb82e3c3ffe0bff07af839fc14de089f1397836fc7f263a99069e8a4bc1ce60a73073d8a0bc163e0f530419824ac1efe0bb116b8828f47d5617d1068d88e6c118e0cc710ed82e1c108e0d6705ab83d5c122e0d972050501861f52080b0761834f457260e73053983d4c106679211b0783ef475323db306df831ec1cf6282f053782cfc1056092b05c7825dc3ffe0f5f04ff839fc1efe0d07068d85f44107a0f5905d288dc44c7621db1f558231c198e0b1f05c38211c17620d67058b82e5c16ae0f5707338245c1b2e452105f7902841b6a0bb5047482a2c15860983056e829b4133940a187d48202c1d86092506dc9f4847cb608c507b483034186a63c105458360c1b96099d05668d2f2fa430bd904028e574192a0cf9044f82ae45c55452199078d452f2430c01069183ab44e5e3a99063d8a0bc10560b7b0683898ec93824221301083a341b1a0edf07b78377c107a17d106d283d64c981422186008348c1db20dd905eb828bc135e0f2f05e7822bc2f9e17d106d282ec447363908b010c25dcdf820beebfe0c20041c420f30b7e0c36941d860f5f04ff839fc1efe0f591b3082b1c148e0e971ed054f061eb235aeb1e0c3ea410160ef5041a830d411d20a8b046185f2acb830c0106c38359c10820d7904925270618020fa90bf887fc4121e0d0f04fb83d64174a3c8b1ace83aa2cd832a9b168351b06171e097707af827fc18020d2335a083a341b1a0edf23a0836941e220f590be898302c9830af106638211c122e0a9d064e83d4c120628acb060cae4c75320e73141783d4c1bbe083d057899d0657ba0a9ca3a0c3dbc4e5e243b066f5ad0614de7340a5a0c3e54113d7341869e8a67c1d5a2b930739829cca70267810711831ec14f60e7b04bd835ec505e082b0515824ac1a560f2b0fe583dac2fd60a1b042d8256c14760fbb05bd8341c1bd60c1b046d830ec17760a87068d82d6c14d61fdb15a98200417521ff31baf82c2c1696094b07a588e4c6bbe3987078482ba415ea0e8104b882c84537d67818ff982c0c1e062e7712be82c2c1e9635dea9c0cd83cea020ba9049187fcc1ce60a7336808388c18f60a7b06bd8a0bc10560a2b079587f2c1ed617eb042d8256c15b60fbb05bd85fec1a0e0deb046d830ec17761fdb131d92c04181608d304c582e2c1e660a1306098204c910221a3358082da48e020af4a440c200417526b01057a91c0416d20cb50784822241d0208650664830528e030ba9078c834641ef96b01863a887fa96031ff31baf82c2c1e9623931cc3887fc15e96d01858183c0cd20175018706821541cfe1fff051e82244779d6901973b82ea412461ff30585895f412660b4b04a5830cc1e960c7b053d835ec727a082b051583cac1ec60d630fe583dac2fd6085b051d83eec1cb608db0fed82da45ffe0af506ea9800415ca305306325800610020c891ba183a025fff1ff30739829cc4afa0b4b04a5831ec1cf6082b049583dac2fd60fbb07558a0fa43ff080105d48248c3fe638bf05818388c604a0c7b053d839ec505e0e730539820ac1456092b04698262c3f960f6b0bf58286c10b6095b051d83eec16f60d0706f58306c1cb60c3b05dd82a1c1d560d1b05ad8268c182608131ddf8868c1b7a0b6907a683b0418860d4107be89a8c11920c6507724eefe100229bf1bfd831841c8217e105fc83d643ffe2dde94dfc200417520f7d1e5f82da46e8608c90740831941c820c8914714f2fe10020f0904448aa1454c538bf840087fcc75320c7b053d839ec12f6082b0515824ac1a561fcb07b585fac1f760b7b068382eec1d5609070585839cc14e6084304a58a0fc6ebe23931e89839041d020b21049083df2507f0ba907818c61c16d20c61070c8dd0c17c20bf9064a83d6454762ddf9a97839fa6bbf0ba9049187fcc18f6097b14178e4f410560d2b059187f2c1ed617eb051d83eec68320a6b048382da414e63f5304a583df46e860e2c9bafc248c1c463025189e829ec1ce60b6306b1828ac17760dbc9cafc248c1ce60a7312be829ec727a0a2b05b18358c67d52a5f8ff9836ec180e2b9f073982c0c13160abc9c2fc7fcc1696094b06be4817e12460e7305398a9644c763ef307994ae7e12460dbb06fd8301c1ce60bd306b182d8c1d79299f954f89a7c139e25e91d4f836fa6d3f301f18e849a7e18b209ce9d4fc86ac61252a9f85148f07c11ea3089182283dac19d60eeb0419820ac12560f2b071d8301c1c5608fb0443839cc54b2263b07a98e47a6a3f0923103e87fca723f1ff306df89e846f4e0ba5063082fbc10aa28ef068183b4c7a122bc49e0fce07c18c22a9b18498802a703f2def06df4a07e705e0e72980fc248c3fe60c7b04bd820ac1a560b7b06838241c1ce6207d05394b7be4e5e2caf1d4c831ec12f6282f0415834ac16f60d070483839cc14e60f530419898ec17de085506d28a3ba71df0c43044c4a3be18020fa9069183d646b5e1fff073f83dfc163e3be70be8820f4774e21db1b3082ec4118e0cc7056382e1c108e0a4706f382c5c138e09e7048b87f1c13520da918458eebc45a23e5b058982e841b920a9913d7c2ab415b93baf87d482ce41e720dcd042483064133935af86918202c16a6087f06bf8387c2fa2366105d88231c47360b8705a28359c1dea2dda9657c340c604a317c9257c30041f520af11f208231c10820b870544881b24e5f2f670fe5838ac64ee082b0495831ec5ea5352f8756828f46c1e3bce9497c31ec14f6097b1c7b820ac14560d2b067982c0c19aa0b7b068382a1c120e084b1c17c98ec14e5282f863d825ec10560d2b05bd8341c120e2a589de7c2e942fa2237104638331c158e0b8704238291c1b0e0c2706b383e5c114e0e670fe387f9c622a0bef1ed98ea647f260c7b053d839ec1af60e730539820ac1456092b079583d4c10661fcb07b58341c1bd60e5b061d82eec1a361fdb152c898ec1efe0b1f05d88893c1a2a306b1cae4893e631e0c0106918fff460d6308b04048327c113e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8530682896c2e2930c0107d482e441f22085107db820dc19220d7104638331c170e084706b383e5c1cce276111ea827d42fea0c25048282512d89328e716a45312665563514ba24c301c54be0a731bf9895f2f0930c830ff4561261762083d33689dec2e0930bd318cd8d6f417f60c33314857e2610560d2b0683825ec5fe557899ed98a452cf130e2310638288af713369f2dc4d0e2461116b899b148ea6297130b03078182c2c116a0b68a1c4c3dac19d60eeb0415824ac1e560c07047d8221caf61798984008300417520fa906c38309c108208e90620833a41d020b6906218ebdaad130c0107d488aac4ec20bbf07cb8315c14ae0b8705238351c118e0e2704a3833c415e20eb106d88dec289130923071983b14158a09a3041c821144ee20804a044c8e9c188636ed063d5bc2610020ba90411831ec14f6082b051587f2c1ed60deb074082da41aa21fe8a184c3ea410165909047483a2417a217d5100482c341306206aac84c202c1b6209c9075a83664161a08c319d55f8261f5208e93d18836d43fa6309cab04c202c106a0b0d055a826d4130a0a8b0fe98afc2a4131ff30bec9ef445d5a0e85069a8a9dc16157409852082342a8135bf11cad82ea43fe60e1b068d820ac12560f6b04ad82dec1a0e0b693d78824d411920c43050a949441de60b0aadf8c2ea4abe241f1070d820ac1f560f6b0bf59ff0416d2093504648e3baabe30ba907bd823ec1456092b067582da4126a08c906219f3c283e3092306919ebc4100a0bd9051c82314134617d3146d5ebc612460d2306dc829e4124a09a306598318c10c57cf1843587facff820898a678c37746d3d74f187938299c4acd64f187d38219c170e0a4704638311c7cda3480a878c2ea416d20a09046a9f5c482e20c39051c8abc4140a2571070d8246c1a6a082b0515881641b560deb14cd5f5c63fe62e1907b087f2c1c56082b0495826ac13d60ddb0783823443fd20af505419be4282e30e05048d8346c16360a2b0495834ac1cb60bdb05b58832c1ec96a7187b5833ac1056092b070d838ac696a2e1914ad5b1c6b0a20c44a638c374477a20af0aa38c20043fe60a050702822a412d6082b0fe585fac1a0e0b0b045a82bd4113221ad1bf65dec6107a3d70abd8c3774dba23044a3d8d2ec480617bb185dc92cc2b7633ec72858976c297630fa9053388e6c170e0db110365f6c617625fd0aed8dcac4100279b1170c8d2d4140a1fd917f65e6c612461ff30fe5838ac1656082b049583cac1bb60c870783833ec15ea0f35058582c0c13a608730425838cc58e972b1849187fcc1daa773104028d2d410f20e2b0595824ac1e560f07067d82c2c13460d3305698f31aa1630e1b058d820ac1a561fcb07b582dac458d7731841c82e1455120872a398c28148b2209c4ad98c3ea4184e2db0a598c3dac11d60ceb0415828ac12560e1b06ad838ac18b608652f18594c61122703105978c22417ba0f6b0675820ac12560e2b1da35f8c613ba2a58af18c2004140a3aed0ff28d77412425710a318c2f744e5d7a3187d48202c184e0b5716de823a2a4630fa904738def419cd7c31840085f64100a276d070283a041c820a4123c883e1418ca0bb907425c0c618c20891153382cba806317d104a25ff4618120b68afe8c3ea42fa23c8b04638ef44170e0f6919085ef461c6a0bb916845af4616f608fb0415824ac18f60ceb078393b42bba341510ff95b7466a3e0e72a6e8c200416f60cfb041583cac12d60e1b05958f52419522b9d07025874644120a95174b833ecdda338f1170c53b4617521ff310c58ec2acda34a91066e51b4614460843102f56b46175221ab0fe5838ac64ee082b0495831ec19d60f07160c8a52c16d154d185d48248c3fe60aa306b982dcc12160d0b04df831fc17ba29ab22a89ad4443561fcb0715820ac12560c7b067598542d6a308011ea4822a44f2e0a23129d839f41ed60ceb0415824ac1c760e2b1273515461752096b06b5820ac12560f6b073d9854665160b68a0a8cc07c62fa0a2307118301c108624a4ab28c31ec1cf6082b049587f2c16f6093b1d075c946fb226c50a928c7fcc17b60e7b057a83e2c10456c51847482f441d060b71050c83ac417120840ac28c2ba442d968518ff983dac1dd6082b07958376c110e2ead37c8c34d416154f9185d48388c14460f03190451e462fb20f64bdc8c3ea4107a3661214883da417a25990b1c8cacac18014391841e8d5c2fb230c0107d483da41b620b4315a58bf2c16e14591937b82002f3230ba52a885664615e20ac7052387f1c1b5209a90be4892bafd230bd11ad257a46113e0c9f07aa8b8b2ed23092d284882db2cd230ba511b885f44198e2be5064e52a4663620b16b948c27441b123e80b148ce84414e5429187d48231c158e0b8705238309c3f8e7710b248c2f9c3fce0b8705238361c184e0ac72a88542461f520be7040b82e1c1c8e0c2704139dc464ab208e8ab88c20041d02369107705ec4612461ff304d18be7456d60b7aa988c388411316311850b837b47c557d1185458350c13e608b30be55d4461da233daaa88cdbdc1f516511ac888c07c5f2637b6ac88d244467523a98a488c29bc171e5111859f9844612ee0ba504919dd8418de65e105918273c572625e90739829cc753e08d31b079f78487c20bf91d4c83d7cc7c209ff0ff9831ec1af638f7041583cac1ed617eb050d8256c2ff61fdb079983d2c12960b4b347095f8617520d1505ca8265415ea0c9f044f82354626a0b68b1f0c3184648d43e1950782fbafbc3282f158c5778618f63b6d11bb5378618f60c0722f08388acbc349e133b0517863fe60e7305398362c8ec149e1849187fcc18f60a7b073d825ec727a082b0515824ac1a561fcb07b583eec16f60deb061d82eec1276090704d1839cc14e60c1304098362c13160b8b05d48273c9ec23636b470c7ffc1cfe0f7f06df85f44532e083d229089d84444d4f6190d5821b2eec30a2906379cd82cec3253d071151d866b7a1ff3060582d2c727a0a22b9b0d1b04cd82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97704ff993e43ffe0e7f058f903241efe083d1b308ef9c16f20913068982ec4118e22d105c382ce4162e0b9732e082b74176a0db5056156be610023b1905e683e0c82724579063d8253410562191059d83aec1c422660b27cc348cfdb2080abc7cc213419a632c522bc98de492f20e22b07ccea641a060c7b053d820ac14567578bbbcc30041a460ed904ec8376417ae0cf704d785f3c1e225348b1bcc31ec14f62d250415828ac19067579859d832ec13da0a1ca2bccec64179a0e7b14c8836b292f308831f925c5e6139e0e7706c795944b5a20a230421978e29cf31ff32b1c8302c1d160f5f353c5e9e6180251b906915a9e612460e77223c8220c1c460c7b073d820ac12560b7b049d8268c3f9a3644a23cdaee418c24139329c984e41ede1fd7077b82f3c19de0c4f073782bbc711617d107ac82ec4107a23db06c35aee6fb7243b905f7825dc171e75b8a1dcd6b44ca717db987788335c15ee75393adcc273c51160d8f359c830041a460f593b5c90ae4a3730ed904ec83764135e0f2f0be79f6c4115d76b98405820fc147e093f076f87fbc1bbe456921c882acc597a08c6a15cc348c10160f7f05ff87ffc1cfe0b1f04ff82ec479163eab0be88231c170e0d6705ab82a2c176a0ab332e08249416720b7918588218ce52217d314775ace612463b1907c1831ec7616082b04d182cec1d760eed101d5d4e6ca720d8f2d68594e614525e393da48982c16d61fcd0695834ec10d9613987888273a82733b1905e68ff9abc735651197e8288c583227fcab1cd90e41b1e0e7704919f0e414463b0b073d8268c12561fcd17225f0e63fe625a504218320c161639170711590e695b2503906038241c10560d2b04bd98862a0730801049187fccbdb22f9d05858d6f41a0e0f07044383ecc1056092b07958304c1556096b071d831ec1c560eeb073b836b410da0e230511835041e0671d93da48be9c139d71d98400828a415c20d0112d25fb661ca653c0af6cd9b6410560c7b06fd95d24144566d9849182dec130e09a306199e32295b31ff32fac953641f660bd31ade82fec1a960a2b053d8288aa9b31ff306038241c10560d2b0683825ec16160d4b0511583669ab20e7706c793d62beb30923286487fca9eb36511049187fcc1f3230891822833ac1dd6094b0409824ac1e563a65047d8221c44320e72a6acc248c1a7a62a9348c82c8c18c60a4d073b9ee24fa320c61394c839cc14e60f53046982b4c1066699905c783d7c1f52080b3c2c92e6414060e0304d7825fc1f7e51110be8820f4174a0b99074e8af74ef617859860083ea417020f8105c883e4418a20d81065b82adca222083d05d283dc417320cc732608211c13ce0dcca5ccc30041f520d2328cc83b641bb20f2f25f4822bc174a0c35041e91ec41ed20b5926385a666505e29b5184493e42a333511105cc8c2241ed60ceb14da8abdc1056092b22b4831ec1c5637a73c0c98a641efd729986039206457256299840087fcc1ce60a7307a98234c75320b99184483dac11d60ceb157b820ac1456092b071d87fec1c560dad079982c8416960e8107e18310412060e7f1b308331c108e09e706e685f4470d57d199bbe831b41c76082b07b59a062aa330b031ba959466180277b11c35820847cb56919840082ea41246701923e49c8641a06301f1b2283e34f7120fc304c883644f6220e1d060998a4419757219a20c93064c43309230ff982dec1a0e09872e145306610560c07073983614e091441999d48e4f2f0330fa504d2839bad03330891d4c5206676da3088b80cc7fcc18160e8b0581991a41cee302517c9839cc14e60f5304e9820cc97d20b8f2a7452fa618020d23076c827641bb20bd7067b828bc135e0baf043783cbc174a17d11c848299c170e0c2716a495ba418c23093062c8213c1e22653105e755ba6101617d11c848299c1cce0b8704238359c16ae0cc705459dec4115e0b330be782ed4144954e984008248ca2220b99184483dac19d60eeb0415824ac1e560e3b063d838ac11f6088713d083f0c13462a59131d8318417060fbd043e8278c1b5a0b8d072683a0414427e6922b483d7c82d1456986008348c131a0d8d076f87fbc1bbe0aa52c24505a613fe5a68bf34c30041f520b910628832dc106e0ab70552820f4c9815a69a2d483dfc3ffe0e7f05d29dec4107a08c71c6e82e1c17620de7058b89ebac8d30e770ff98c0945f260e7305398262c13a66fa9041583dac61126510b7d4c20041c760dbb26f0822f461120e4d0475833ac1dd60a2b049583cac10f61ffb0715823ec110e0e8113d08248440bd45a986918202c1ca60bb72dc48c1146112302507b5833ac1dd60e730415824ac1e560e3b047d8221c174a27a1131d8a96418c235aeb154c200417521ff304f8837c417e20c690700821a4db926629060582c0cee5260a904159fca2c1530dbb16b68a97afe53092307dd82dec5ac20b7cbb94c248c13a633a91a2d83b541ce60e2306038281c4c1a0a590415828ac19e60f1b07dd82dec15f60dab060d83a6c177609a3065e8b5b4a9920f510622829141d0a0939043c8384c135a0a04b314c248c3fe6442906038241c10560d2b05bd8341c130e097b2e14c268c16160c3304218288c1cea0ccaa214c7fcc14e6402917ce82c2c160e0a2b043d95322805309230ff982d2c186609a307bd828ac10f60d7ca3e4c248c3fe60e3b049d820ac12560b7b06838381c134637db05855b726149a42c90ff9907241ce60a73105282b4c54be082b07dd8341c70be0b0aa0e4c7fcc180e0a070483820ac14560d2b07dd8341c130e0bbb04bd82c2c197a385f32648bfca85930b0304798234c157a0e731d0882eeaa9932ef30491593261cea0dc306655e32610860ccaac64dcd841a9e084f05bb98442a193094b04098be7281930d2307598805410c63c7105295dd26c9220b6caba4c7fcc18160b4b17b05ed2610020ba904f8837c41e520d76a9a4c2c14c6930aa7075382e1c108e5b310733820d478b5554984a39e642ca932d7110398cc0418a6) (ReplayFast.packedGroup 6 0xc1f050f92354eeca56890be89d194daca29971dd388dc4c9e2090d04fa85fd410aa311504638331c158e098505c38211c148e0b5707ab8399c1d2e094505a28bf9c1e721fd33e888218abc6b4fd5069e87ffc84aa48d53bb295a24c92209f507bf8348c1d860bb116b88231c158e0b8705238361c1f2e09a7074b9275417fa0ed111a0823b41d9a2a1ca81ac348c10160e5304a98354c7132087ea7eac7ffc91aa64913bb295a2413ea0f7f073f82ec46cc2092d36b28a65c774e08c707b682e1c180249d504c082b341d9a3e05171a98c4293ab0c01069182104cb820d7906598aa441e096ed586008348c10160e8d06c687fbc1bbe0edf066f82ec42fa27c9507b88231c198e0b8704238309c122e2d49054e8292ced7178d58bff82cfce1aa6194a46ac3834d89170d58637834fc16be0d8f077f839dc17fe1fff058f90954139e635505ca82654113e0c9f05848a7f442d96355b62493124ca920e7f07bf8aad418f60a7b073d820ac1456092b0fe583dac2fd60deb06b589a5c10020ba907c1969541d020d0905209e124442e0f28ad2ac200417520921071083ca411322f7ca12ac21541eb255951473921544ec2394706b68295c1a0a0d4719809552290ab2073139682a9c1d4e0b8704238361c1e8e0d6705a39544412da0e6d35ca82ce463416b958600821041af20ab104308f6441ae225d5190883b24104a29d4aacacea4443c2272d10088e6d2b32b0fa90be888dc4118e319d0663586561cee0d8f077f834fc16be4e958637836fcad2b3b8b334259a56d5ca0ead0bff9c252b52b0fa9058b83c5c170e084704638289c67797c9586008348c1d1a0d8d076f85f44cd2233e9064e5e25610020d09071494c4413c17095860083ea41a460c6f069f82d7c1b1e0eff073b82cfc17fe1fff207283454141a0e0d0bfa82154172a099504e78227c193e0c59069e82c24b02a0edd04ee837741efe0e7f1fd58a65c774e74651a408caac622a08c7066382b1c170e084705238309c162e09c7069383a5c5fce092d07b682b34199a084107c48218c1d620f7917138eddab02b658515c99e914ba4a47e505818335419e60e231ab682bd414f617e505158ffb28fcb09230ff99a794606a0a6306399679410560f6b0bf58286c12b60d070585834d41086094b069995f82b3cb096b2cb25a7961752092306f193b941056096b128a8931cbd225ae4a772c7fcc1a0e098705858210c1a6a250aad72da14416d16ae58bff83bfc16be0c6f3172c36fc17ba0d3f3a725739610160a8b3d1889fb2e9cb0dbf2a72d2394f1c964e5ac72836fcf1cb0bdd3342563961b7e0bdd2472ccdb411f6092b06759fa1281cb0ead2bd283b7413ba0ddd35b25dd96ad127c64abb2c20041a6622651b3b8228416616b65a13289d846a8e0c5705238389c1f4a2d492b445b596154e09a705c38291c1b0e0c27056390f12b2cb0b0910b65a5963fe60b490454825ac1056085b04ad8341c10ca0b0b069a83bcc1029666585bd823ec19f6082b049583cac12d60ceb0595883f284cb0da53e32c3244c0ca23e51cf28ae92e8cb1fe71c158291c16b20ac73f485619610020ba90fe583dacffa20e80b032c8f9473ca2f85362493e92df4b08e307a653e9615e20db11fd255e96eb0a62452de287fcc6d3e0d8f2e929c29457260d030711831ec12f6082b069587f2c1f560e6b07b583aec1f760b7b06838261c14d60b0b219282ea412467c3932528334c13660da504d18a0dca78a20d3069a82da46c8e264b06488cb5c51ce09cf11d682c7c5fae0f7eb252c248c6a960c7319d68b1f412c660f8b852c248c3fe60c0b044183b4c794a0e231aa58ceb418f60a7b0415828ac16760b7b065d827b413460963050e50c96761e0d331bcb5749610020ba904918ae4c1a0631d112f4831ec14f65de10415828ac1ed60fbb05bd8341c130e0dab06f5832ec17760a873a1283424b68a303506f182f8c2fc62bb719fc8a8dc148228371e5c82da2e84b08010ff983a04bf8a0b0b04218248c1a9220d304d18298c12c63dad307c57f1612460ed31aa58268caa32096304ea83b544cd95bc586c799444c78a0a291a8554f16116a250ab1e2df714139d43c596a498e42fb8b080104918ae4c4bd252451d4c8f6cc18f60a7b0415828ac1f560f6b0bf583eec2ff60d0704c3837ac18760bbb05fd82a1c898a0c4304a49751441a6303505318f6b416062aa52da2825d410ea0d0911d589024113144c5840082ea412461ff305b483c0c1c12734505858210cb68a303516798378c41a60ad515db82484de115b4584918258c1cc60dbcb9a2c7fcc13aa55191d1b8bb2c60695d4584008248c1886094910698c0d414c609631bb39b91467660b351d87822641606093115238a9a2dc8b1ff3079983d2c129608991ba183cc2f48b0ddb0fed820ac1e560d7b1f8c54916bbc23a98b122c2ea417320f99042c83164df0a0d8f05b483dac10560c7b06038dacc1a060fc312d283e0c1da6354b15e257e1615e609e4b7c2c363c17520b692dc48c1141ed60ceb0775820ac12560f2b06d28301c11f6088707398a9644c763c32bac2c324cb30a658584e78363c18b26510acc2c28a41b1e51852dc48eedaa30b3a991b4f8cea4b1917e8585d48f6cc1f320859073b8363c16d16685a48283dd411ea0e77040082ea4ae0a09f106f882fc414d20e692ee8942149e0a0a7304918f6cc134608133f94820ac18f67448a842d3c141ce60ad304698a97c513a395ea782c301cbf120906ab82dac14120e0d2b04bd8ca84a6096b058739829ccc60a530585af99442c60b0ba90ff987ff410060c031950831ec14f6082b051583eec16f60bbb1e83524161dfe0b5f20825441614720af3047250416124660d9069282c941e4a08a50652833d414ea4e7905918318c1ebe0bef38bc828a45116777907de83c441eb2680535fc83bc411ae78f92d7c92702d00b0c01069183a341b1a0d37040787fbcf1f25af9076f8377ced72083d21c885f443fa66740b5fcc363c1cee0d2307619e3e4b5f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa904918202c17ca0c6505d285f449b6a599d1f558ee9cc9e259f504638331c1d8e089f07b4820d4170e08470723944141e8e0ca707b382b9c162e0b5705a38349c114e0e6707738268c14ca492d2b048278c15160bf5056583b2c139609153ffa83be417627bf4a02ed82741a2a36cb064a8e574139e089f3ece89b74973a0e7f06ee92832973b639d07bf82774af11639d8fee83d64b3397d9da84e82fb41eb2709d076e8277417ba0f7f06df9667610160ba510ed85f449b6a529d2cfa8231c198e0ec7074482e1c108e0e473c7682c9c16ae0d2707738272c8611529d860082e942fa24db529268ee9c198e0ac707448211c148e0b470fe383aa417927e4cb84edae24e6c1509da678839fac13b56cd378e839fc1bba6a0cb78ec31c4f63a0f7f04ee8ec2c522a6510bd8ec3674107a681d06498a4544dba0b7b047d833ec1056092b0795825ac1bb60c7b067583c1c16560ba907d487fcc101617d105d28faac674e348110ed8231c198e0823116382e1c108e0f030581933b4139e0b5706938229c1cce0b69058582bd41c320e4b05aa823a4925a0a8ab40ed18c41b7e54ed04e795fd412560ceb044d83e6c19b60bdb073d83c1c1046090332f6834345a920c2705c38231c1b0a0a850be883dc410620bb1163282c7acbdb0ba90ff9933b415ea525105aa85fa416160b69069e8392c1c320d850405837542fa20ba526da83994b32a08c7066382e1c108e0b5704e382a2c1f121fd3328c533b617524b890ff9553b61eb254cd06c297db2f1db080b04638331c170e084705ab8349c15160983100457db61f52080b0be882e9443b64db53a328faac774e64f104638331c158e0ec705c38211c148e0e4707a38371c164e0d67058b82e5c16ae0b4706938229c1cce09170fe383b9c90da524d047483a6411860a9904cc82a2c3fa60c3505a282614c85a090306258208c161a0c7b073d836549682082b04958327c16f60d1b20f8521b61f52080b07b4820d4805a492d05458392ccb5a53ad057a828d4166a0935058f8327c17620d953dfa54eb63fe60ddb0fed820ac1e560d0706bd82c2cab5b0b030411596b610ea0801060083ea43fe6080b271683da419d2402d249682a2c1c965f2d04158386c1eb60c7b04118240c16060a19058582a24160e0f070420828ac12560a21059683ac41c560e811d76886b41b720e0504308312417927cf105dc8327abe5b1ff30fe583eac1ed617eb042d8341c16160cd5044f92d0410ca0e890754831248112083122968288417920f311ef88327a8a5b7989061482c7c97ea7bf4a496c7f4c130608c5328c880f414320ccd0744826e29c5b0fa904059493411d27e09074c82a64b9ca1fd305a282614198a642d062582c341b2a4b41064f82354a811642d86008348c407a0e9d05668333416ba084130068218a805b0c0105d483ea41a461ff3076183da419d20b6907b5823ac15d60eeb0415828ac1a560f2b063d821ac17360c9b04438208c150a090305819665416160a89072595d9410820ac3058f82cb4ffea597506598e872ad9b0b8306219e8341dba09dd06ee82f742fba09c307bf839fc1b7e6f0d3ec68273c1eb244ccaa66c24b49fea640ca266c300417521ff304219c93416d225a507b5823ac19d6082b0515824ac1c360ddb06038321c1db608fb0be882e949b6a524d041a8faac774e08c7066382e1c108e0b1705a38399cdc9a0b8b066a821cc113e083307449ffd4fc9b084105668ffc2dc9b0923069182bd4aa3209a304f18d6d410c608050be9886f2e49b0ce92926c3ea42fa20ba525d88876c9b6a74651f55993c4b52a08e904638331c1b620b87042382c9c168e091737c683bd4fc116f8d86918d2f456962e1d056682724f2ea38dd04318a5745056751107ae82aa4ee917d8d840082ea412461ff32bfa824ac17560ceb05f58226c133609db05ed83c1c16d2084305858275415ea5c8d170c93744e51a34b505028d6d4615a3ecb04d15ca361c360b1b0415834ac16d6480cae46c2ea43f960b2b041583cac12d60cfb30468274c798e448907429b1c41969608d8704820043fd2740906545bc361752291505d982dec11f60cfb0415824ac1e56096b06ed831ec190e0ceb078382cac16d20ce90ff98210c161609d5057a8212c146a0f7320868273c5c322168a086c3d6419e6089f25a082e9417aa5231357a8262472757a0db2889af4452296a0d9b4f92836522a0e9306c982dec11f6082b0495831ec19d66788ba06c273cc3a26510b206c3d6413fa6475056682e94fce9480d970c99fd4b0ca0ca8b006c21c415f23b76bffac3ac457b55ff5b7d28248adfeb0c59079453fd6119a47f4bbfac80ac104557f587158b51acfeb0e611ea451fd61dfa59b4bdfac3ea4b3ea0f69327a52fd61bea0bf51a408231c198e0ec705c38211c1c8e0c27059382d5c1a4e0ee72184567d61f520ba526da8876c97623ba732788231c158e08e905c38291c1b620f47059382d5c3f8e6774b57ac2ea41f523ba71d6d98e4411d208c7070c82e1c16d234bd07819ded2c9eb0c01247a82104165a0bc922ba523d61a460acd05449d444b32a0c2104318260c19720cf917cd8feb2ceeb0fa90474830041d6a09c915a5973941d5208c3061a87f4c168a08c504c282f041082239922bac23e410c17975a8ba8348ab2eb0d2307b682674122627d0a8bac34b41eda0913056e5f9d618020d2304058d204774e7b910463821041b2a0b87065683ac42f920c97054b8355c76ee093d15ad833f41e260dcb05f9591d618023ebd1d4782f9c102e0a0d05c38391c7e3a769106c38209caf6a355b06d45ded617060822abdac26a4104e0e47040b823b418020d2305b682b8c159a0863042082c4c1d622df0a6dac2e94ef6175b586008348c1b0e0f4707cb8c36ab36b0c0107d48faf417ce17e70ff39d194170e08470523834341bea1ff506c38309c1a4e0ac739285aad617f20b8f334a83494164a0cf5053a835d41eea78d5076e827741bba0bdd376a836fc1a46080b281a978d41a3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7f3571839fab5c70cf521915ab8ebec60d15047a83bfc85c562e3a2de83bba85c70b5f069f839dc2ffe0c6f21819e38c152a1fff23015e38e860640bd06c787ffc139e0c6123018224454ce0dbeafb1d718c817a0c6135728324411223e6d06c38311c170e0a4704638299c1c4e086716a49558c1dfe0d3f073b9958aaac71fcf3d315958e2ffe0d8f04e782fbc18de622330b18ca3c163d6163a18183314130a50b1070282f64174a17d12d3182f5412897a63bcde8293ab4c7430306888f9b418220d8705c38231ce9e17c6385ee9d70ab8c70f99042c831641dfe0b5f0bff82ea4817a0c6104e7822441e220e7706c782da41ed6082b070d8a95cc4060bdd06df59e8e112240bca3d1c27741bba62232bfa824ac17560ceb05f58336c13b60bdb073d8201c1c0e0f072e5e942c4140a0e052d5197a8ca97a66a3057a9ea8cf97a58bcaf51c2ea416d209490621956b4a8e166a38704952f44d517aa3ba5e82002b54709230ff99328cd2ca0bb9053c8302c1e6609a307b1821ca9947080135388e56c1c36091b068d82c6c10560a2b0495834ac3f960f1b04ad8341c1d360bdb05b594824a1e24cbd072482bd41a52090904b283a0418f21fe4a191c30041a460d250592822941eea4a23046c83b6413b20dd905eb833dc185e09af05e785f3cc6927623059782f74e3857623864882c141c1a08552e11827741bba7a78a511c25dc817a0c6132615888eb97a2208a111c28a41ebe5c2385379b08e1cee080105d49cf0c17f208a535e19adf41be20bf106bb82a54f692096b06b5820ac12560fbb05bd85fec1a0e0e7b0703888248da16bc3859b87fdce40573c3bee182cdc2fbe5dbd05b75f70edb860cd73dbe5b70ee6fa0af7343e5d70e1d5a71c2aae1c316419ea0ad707c78293c199e084f31015c70ed5867ac32b619cb0c16de0dcf057b85f5c12de6bbcab61c2364185e092f26de5eb0e1a7e0c6f2bde5ab0e195e0bdf3bc15cb0e16be08012e6183c0411024dbcae61c31bc9b7a0b370ffb85f7ceb7964c3bac183ab417ba6f432da18236413ae0f770617824bc1d5e0faf21be5bd0e18aa0a3705fb820bc133e0a5f06af90df2b6874b830408824441e2241432ea1838fc15fe6642aea1de50c1e1a0d370407838bc1d3e1fdf313e5e50ecc8617fd04db83c3c155e0c5f0bef9f1f282870e91066b8375c1c6e0b3706db831dc86f96643b12183bc411ae08f70bfb8303c111e098f3e3e5890e1802084106c38311c170e0a4704638389c5a925f83049187fcc80860ca306b982dcc10ee5782a021c2d7c18de5dbcafc1c32bc17be0cff3bc1cda2cc8f95783874783b3c123e54d116d68f22c16fd4b8385b78373c15ee17d7077787f5c1bde09ef04b796ef2eb0728c7364183dbc16de0dcf05e7835bc15ee17d70777823bc1cde1fd7077b827bc12de08911f368361c188e0b8705238231c1c4e2d493e3e827741bba0aef1e45833bad9070c010648880141022091113fc8cf541e6e0cbf05cf822dc1b3e0abf0507834bc10820d87062382e1c148e08c707138b524ef7a09dd06ee89114117e315d079f50c0e1a46080b05d183e8c1ca6095306a982d4c11160c8b05db83edc191e0a8f06d78397c187e08ff06ff880a4ac060cf521be5580ec4067a02b301c24ac5e1d4603afbe82fbaf4075203059b824bc133e72038bef91ef2a4070a6f3dbe5880e10020b9907cc8216418b208f5280182cdc3fee099f048082c04129e40bd06308d282a0070fa904059bdf4b3fa095506aa82fdc61120f6b067583bac1056092b07958301c11f6088705d28882454b25b8918228a07c10be0f9f041985fbc17622e3aacfec30041f520d8f184483dac19d60eeb0415824ac1e560e1b0603838ac11f6088711048a964608a0e73140f820cc1ea6308f06308d774817a0b9107c882144116e0837055b82a945ae208c7066382e1c108e0d670733899e2befb40e532725bdf61ebe4dbd33be8802cc6f9677d876b8b12c81797b7d87af9cdf4d6fb097704ff96ef2e6fb097704ff976f2c6fb0977205e50df61a4a0b2504528329414ea0d7507ba829bcf0fa097707af9a1f4d77a447d040082ea44bd23a9920de831ec14f623ab0415828ac1ed60deb05b483c0c1c121fe917768d5b2c4fb0f6f35de88012f8fb687d223e8aedc1b66647d06489def2c8fb0ead3342511f6159e5dbcbc3ec28a4d77a487cb43ec27bcb779487d86008802c9f7a0f81053b822dc3fae0f5938a453ef61ebe40bcbbdec2afc8f7957bd875682e4ccd0947bdaede834fcb77b4bbd35dec3ab4ad294bbda9de8229417dd53bdbf9e82fbc1b7e08913a06576f6fe7a0c913172536f61d5a54e4badedfcf41a7e0c91274a516f6192240bcbcdec30dc1bee0a9f04af825bc114a6abd183a506f618860949063d839ec4756082b049585fac1d560d6b3c4a9bfd2d57b0ddb05ed820ac12560b7b110495fd2f97b0a952dd8572f619f66ed13332532f6126a50f0ba5ec3d0411a154bd85d487fcc2fd209d53bfa562f617521ff326768208c11960f19065a502f613fe7f3db55a83bfc16be0c6f069f85ffc1b1e0e77059f82ffc3ffe0b8f05f78229480ba0b9907cc8316414b20e7505ba823d4611209cf07b5823ac19d60aeb0775820ac1456092b069583cac15560e1b054d8296c10760dbb0603821ac17360d5b07158316c11f60c9b04438a454b7120e7f341e828f4f07a7e3107bf5e0f61b3a503d381e5a0f61b7e0bdd306c5c0f61d5a6ddca81ec283413ea17f506ca92d047d563481064f9f0c4118e0cc7054282e1c108e17d106b38399cbbba0b1f05dc91cc2bbbb0bb120f85b77610020c0104918348c10160ec321ae8327cf1ba7bb1259882c7c14f20c7904d282ec45ae209a307408faac774e08c7063183104170e086304208359c162e0b970696832ccc01a0ec93ffa9ebc4eb6a0bcb05615e376f862395b2fae82014b6ba0a3905e182c0ce0920e72afaec2004124617f90690829e41dc209a3072097e12b6bb5e3104028ebb416ca0d652ffa836f286bb) (ReplayFast.packedGroup 3 0x1ebe0a6f3f0983a4419ae0dd7071b82cdc1b6e0c772d71831c4c6fa0c6128898224419220ed70feb83164152a47a321115444e116e0bdd31019c70afc270b3f0bff9004cb42608a5067a96b8cf8c662e3065f5684ee42609ff05c795b8ae42755c33e31831bcb0260eb7058782f7c197e32a10667916f41cf6660307775604e1752701304b49b08ae0270d3f05af8363cf6f94013b5f183bc411ae08f70bfb8303c111e5ae33b7182f74cf460e0eb5f1d02f418c26de3069282c94114a0cf507ba9930adbc70c6f30f1824dc153e0bdf0bef9478c13ba0ddd04ef9ab8c15bd51e3b1019af0ac3c70eff05af827fc1b1e0e772b719db8ec4067b7cab71c27741bba)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 87, 88, 97, 106, 113, 120, 128, 145, 173, 193, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h87, h88, h97, h106, h113, h120, h128, h145, h173, h193, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b44 b48 b53 b56 b60 b64 b72 b86 b96 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 37935634358277) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79790579942186610048679940))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (leaf 100615985488007) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945329673))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128457))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884133))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505150469))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901034094726) (leaf 128107668971721))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688525)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 61029271347279)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 100949364644900102929465414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510599237829))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 65426915254295) (.fork (leaf 47834326425623) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018337)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8255332443))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4342047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227385) (leaf 4227389))) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 37984780302) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (.fork (leaf 4964915) (leaf 5046879))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 5210739)))) (.fork (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529))) (.fork (leaf 44834103871) (.fork (leaf 5538459) (leaf 45505274433)))))) (.fork (.fork (.fork (.fork (leaf 5554845) (.fork (leaf 5620389) (leaf 5636775))) (.fork (leaf 5702319) (.fork (leaf 5718705) (leaf 5784249)))) (.fork (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5866179))) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 48861127243))))) (.fork (.fork (.fork (leaf 49129595467) (.fork (leaf 5997267) (leaf 49666531917))) (.fork (leaf 49935000141) (.fork (leaf 50471936591) (leaf 6177513)))) (.fork (.fork (leaf 6103631) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffc632831cfa14280e240e6203ad62f087ff03ffdb78ae30f457718c780f9ce36531c898e490e0c0e2a0723635cb1c4638e839801e801eb58d72c70a638147090393c0eb80ed3c69505f203a003ddb1ac438ec0e780f6e07dbe34aade2a1840c098630f719418db4c6ec6358473386219bf043d7e1ffedbc5702618c3d0af0632803a083a7dbf043e1eb78a8610302618c3dc650089617cdb7e0873558130c65005d6038f039e81d960f5207db180283e0d8d61b78a86100a91630fb19418d490e220eb607a703d6f0f5d8130c650634a4705838481c76072230050716b19418d0d1ca40ec603b301da8c2198c8e1ffedbc57187a15e0c6506339319b21f580ea0e10cc29b6328039d1843319358ca0c666610cc65f604c319401f48c0143dfe1ffedbc57187a15e0c650614d03a7632387ff170d47d543ff80e7461141cfd0fff6de2b8c3d0af06158c0e30ffe2de2a1840c098630f44958384c0e500eb303b103b281d9c8ed20c4637e0875d43ff8c606892b070981ca01d640eb303b103b281d9c8ed2311b8eba87ff18bdd1c540e6703ae03cf80f4007b407b703dc91eec62371ebf0ffe3175a14280e240e6203ad01e980f5007aa43d618130c0141e8a14948ffe2de2b8b001f760e3f039001cf81cfc0ecf07ab01f501f540fb3314683a79c5b08a5a028461c8852523ffdb78a863c302618919260ae2c61dbd145a11ffc604c07c3215e80acc0a7e1d120636c54dc29291ffc0fff6de2a18f088281f3ab86a62b742eb01c781cf40ecb07a903ed8c46e1f06c55e85f2072301d041da60f5a07db988dc7c3d8a9d1c6e073a076303d380fa407d6311b8f7fb14698a44c540074803a801c980e9d81c6c52a871103980398c1d6c0f5307ad8292d138e604c2f5a8f46b14421c880e80610cc2b108e6447d8391cc510383e14948fff6de2a12441425891a08028a4a4525a3ffdb78a8610031e189a914b405082d6f989dd0824043103830385d138d6b92c098626c3138a382c1c765ab11c5f604c30ac222580e785ed61ca70e120727e157852523ffdc48c891f0248189851c24070a0727e10cb12e98931112c0e0bc2190472421881c186c4408ef4659232381a960e33452523ffdb78a863c220a038b9159e4653a8a962483086238ecc46e1c5a0e7862371cd50a4a4525a3ff81ffedbc5431e17ba8c46c8431070581c441c6c0e3b071fa271ec52d8132fe043ff8c2e4622e438503ad81d8e0ecf70ac61c485252292d1ffc0fff6de2a18f0c09861f40390039f81eac0faa03ed03e19bf9485340299187dc1dd6e1f642bd145a114fc0566302604f5c28fe0a9b4525a3ff8171e3d4e4525216591ffedbc54308018f0c09804c42c1f82a5915140b8602d522d9c14948ffe07ffb6f150c78604c03e731228b0ae3c9e097187221ffc61c51d3d0c366e1a987bd18a40e3ebf8d61dd425c1879cc3d4e1931e8d615830e281c9b038c2399c09808fb07173862414948fff6de2a18400c79871a11cc8a4a4525a3ffdb78a8610031e18130c39889c630e8223ecc38e38bac0985fca4731976f87a3581301dc48e17076f61ba9dbd5fcaade6132f438c5870b0c443ff80e1586021ffc604c30dc83bad1dce0e17076f03ba80e557f0214948ffe07ffb6f150c78549003e7229291ffedbc54308018f0b86a61aa42a8480d852521659186c8fff6de2a18400c78604c30c702b3cc32612f830cca2ecc0bb40bb6073dd917852523ffdb78a8610031e16b6f0b2c292dc0980e6307a98271eefa42399c09808fb071f01c616c456f3208028ffe2453986090824617b0e410ffe30bea3ad81d8e61621d9f0ffe07c3229291ffedbc54308018f01e8c440903e1184543df42929186c8ffe07ffb6f150c78062606270313c1c8e074203ef24be2c52d81300f7c8e6ec0150a4b47ffb6f151d14857804e3829291ffedbc5431e592ab0a6a39480ecc0a4a4525a3ffdb78a863c04e39625515dc1d82186ce11430a1a18986c3e0a4a47ffb6f150c7860afb12b0a4a42cb230d91ffedbc54308018f0c2528bb302ed02ed86c4a61352ded87c883e123ffdb78a8acb07cda2bb814948fff6de2a18400c78604cb22f6121052523ffdb78a863c302611988c0141efa0aa00a4b44e38b8cc14948fff6de2a18400c78604c2d6da2bbaf77c2b3ad6dc292d138e0a4a47ffb6f150c7859a8457707388200a239914948a4b47ffb8130123c091f02488295814b4052e0982a1959195c8caf432c232c90c820c8603220322c191c0cd3064d81a10190e0cfe06a59834d104e044e044f039ec0e84040c023c01c99138e0e6b4567815e808e086bc46bd235ed87840d5a03570357c1bbc070006b3835bc1bde10240ebab5c482cb23ffdb78ae0c245a781d396c4a60c55973829291ffedbc5431e110507cdc3ba90f84e04c8cab05967026182a516a40750705903bb9c17087c442ea5aa9852523ffdb78a863c3026119243e543ffdb78ae0ae45770f9f852523ffdb78a863c220a0f9f8200a29291496859647ffb6f150c78606e7038b81ed1264049a075da271c0af40acf304b910503b0429291ffedbc54308018f015dc0590058f982348d0c3afa0800dbc542a8029f84ab0054e2d4c21d511514254c42b033a84157e84444205213401274082e13170fff6de2b8130bf801b77052523ffdb78a863c220a0f7eb02603a28bf5a1d2a14948fff6de2a18400c78604c1dbd181801d168e8a273f83a59a2f444f78fd3040142cb3815d12640933075323aed0af40acf8dcb604c2f649813814948fff6de2a18f0c09846620f7d0ee2673fa100514948a4b42cb23ff81ffe8a6e029d029d80e280e2b073301cd01d6e0f3f03d083da81ed60f6f03dc03dcd1eee07bc040d980b909220e9344e381ec10af5809e149689c7052523ffdb78a863c3005d8ee85252247814b43e9f456782a591b7c86e04370a35681abe06b006bf81c000d7c1024205503c6dc020077042ea041dcb52d521214948fff6de2a18f0880c8aee1ecd047245252292d0c348fff6de2b7f0111dc0a160286028681cbe0eb2079f03d3c1eae5fd62fe6a24780922052e0747a15e8138e0acf2a5184a001e2edf2503b723d2915dc447b052522cad1ffedbc5431e096d566dc04360779a127079428cd3466b219040c88069003391053d60f477c614948a4b6de2a28480a100a0e0747a1db997ec3c5e1ffedbc55177dfc6852523ffdb78a863cb3510a4a4525a3ffdb78a863c04e3d9a88595b7e08bf72859e071d039dc25f17b261496dfb4438d039c80ec37eba14968b2b6fd6a2cf80e420e7f04e3deb58200229291ffedf902fd217e4510240e4b4248deea8200229291ffedbc543080203c1c1c994a02488292914968fff6de2a18400c7809c70567939e4b55f45fa25f17ad608008a4a4525a3ffdb78a8610031e0204c0e100e4e03a226230092209c7afb1046802bd04be01656df7a42cf038e81cef7b2608008472452523ffdb78adf0a448f0247c09200a56052d014b8be265f4344070203c086408660433810d00e420806040502b3c250054a32d578386dbe4a0e166fa7242097cd0070c424e0f28519a6866a4320832180d200c930665810b8ca743ffd419c336e05f1238c90e188bcb02c40f2850ac490d819a70400423922cadbe648496024c03938100e08ef456781959a946064103ab2193819c408aa13ad0400423937b2510240897044d039fc159e12802a5183969be440e5342ea0b8bc90deeb121cde8fff6de2a2bb888f620ce12d92cdb817c68436072b22edcbdbc909e68c422f282392186915f40afb02bf02bf80ec20f6707d5de13af83a1c681f57789abe0484004204020481cff7b4e08008a4a47ffb6f150c785ef82f5aa204c0ed04fbab1dd0400452523ffdb78a863c040781c84b1dc8aee1c650f7e456784be0bca2ce791c5f0a4b47ff022580e0c0e4f0398039981ce6073c039f21d00138f7b5214948fff6de2a18f09d04849c069fa660e8c04292d138c0e6a47ffb6f15bd9e8aee1cdf0a4a47ffb6f150c20063c273d5abf852522cad0c348fff6de2a18f0bd6a8b3a059d82eb8175e05d805d9018781ea40b2f02cd018709cee4e7a1f1f0400452522cad1ffedbc54308018f0bca28a6f029c029c80f400f6703dd01010080c5e6d2f3c03a49310c0a122f3fb7a750ac96aea14948fff6de2a18400c7852b6484122b3c1bbc86f046ad0357c2afa86b603608346d0d1ca5574d8501904190c04360449a19581a0e0d46034002a99088213eb0ac10a4a47ffb6f150c20063c07b122b2ed55415e8bceac47ba48d0f624525a3ffd159e092a094002b2888f70f5614948fff448f0124414b4052e1234a3a490cac857a0567819049cf212802a518324819940cff07b122b28085c2dc045c78175021048edf5f34061e84bd411c91494861a47ffb6f150c785df4457d02bec0afc0afe07a703eacbc265e2642bc02848164c8d1b468f219040c8806400348019980d404e7a03e3229291ffedbc54308018f0159e5aeb077322b282b0a52b654bfa420913743e680efd074c42bd139e814948fff6de2a18f00f8ccf4a052523ffdb78a8610031e111ec159e3cdf297b22bb87cbc292916568fff6de2a18f0123c0491052d01d310af40acf2a51939e40f2087c6456503e5d15dc0591468da1a391a3c86410643019100d100690034001a8034ac519f0b410a4a4595a18691ffedbc5431e176f917cc0be702fa03d680b300b36273d03e4dbba2891e02480124414ac0a5a0982a3a7d0cac857a056781904a946064e0671062610f2884ec44eba1278455429291ffedbc5431e16b7c1ffedbc54cdd9771d15dc3e7a08e48a4a47ffb6f150c781b28469f21a810c82b3a211cc8a4a461b23ffdb78adc83453f02b2cb9585d3542bb015e8b96a4e79450d81438143c0a1f047b0312c1dbc874847a5a1244142404014525a1659bb268dde46efa6a051ab406ae05358363c1b7c06f606dd82f8926b48a9745c5142f82cb376110d588d5b46ad01ab8ba800d8f06df01b401b760deb09ad22a5da1a174da14948fff6de2a18f00b105d402eb601e3187fec80a06c7a1b21152e8d5a035702a28ba940dc606e583cb9153e04612d1ba2c1aa34c29291ffedbc5431e17554152e8dbf437121ab81ac60d9b0365142c826b484c0545401de945840784428883cb9136e56914a650a4a47ffb6f150c780a8a2c3a361d81e5cdd4a46ad0363d6ccc16591aec0d9f036b036e81bd450d0054922338171627fe08028596437b237bd1ab40d5f06dd036480dc0143126b50b8e15255cf8673ca100511cc8a4a461b23ffdb78a863c050d81438143c0ede42ea0b5a9b5bc480a06df236fd0dc286e247a5a1e311ab406ae03580358c15dc06ac06e7837781ba606be0365050dc7d0e0ad209ad213010ef48784516101444136e0f2e529921820146c24cb0613b129017de0bf223370c001105686410429833bc11c4891e14bf08e64525230d91ffedbc54308172d429b24e79450d8287c1dbc87484248828481494861a47ffb6f150c780a9b46df236fd0dc48d5a03570358c0d580dc606ef0366c1b9606ca16af01e31a164077a42888fa1c26b484c043c22255c126e22c204db8efb41e5c8a361273a297d49960cef433c233cd0c820c860647033980d200d4606a70347c153e5a3745830a7a4e97429291ffedbc54c54a175009220578050903b7ade6429291ffedbc54308018f00a105c8e273cb72800e90ad822a480f4b8200a292d0af4092a2e4c84208a5c8b5aa08028dde46f1a35681ac606b606df035880894889351e80a9687ffb6f15260adc8945775c84852523ffdb78a863c220a03d2e73cc2b3cb8e25c75052523ffdb78a8610031e132f414948fff6de2a18f00f4964aa14948fff6de2a18f2e2cc29291ffedbc5431e0247809220a5a0982a1959195c8caf465921904190c06440647033fc1a7c0d12068701a481a9605682e2ba2bb89a403e2e14948fff6de2a18f0b898c4142203120441d2c87a42bed8f1e852523ffdb78a863c2e2283a598ca71f8e14948fff6de2a18f0b87c0ee36329c811852523ffdb78a863c02ea111e91e9687a445654969847322929186c8fff6de2a18f00af80aff02c08160818a60e36073981d881d8e07a603da03dac1f4c0fa707d703ebc0c445c0142488295814b41305474d21959195c8caf465921904190c0644064701a581a7c06a60689034380d240d4b02b401f01b7fe0f8e6408b34808c88441489c75bda2dfd0e9aade2a18400af40a7e0565dbea852523ffdb78a8610031e01f010af45bee42b202b2ca018cd131f1d5bc5430816f8514fc5be646ad037782105402eb78a861006e5037481be6b5b614948fff6de2a18400c780f8e66904cbd852523ffdb78a8578050904be00f808a4a47ffb6f150c20063c2de6132f47c7429291ffedbc54308018f00aa00acbb4350a4a47ff03ffdb6b28491261d9221c97ba5abb2425829291ffc5b83450796e7c1f7607de039f039f81d9e0f5607b901f501f6607da07df36e8c80b28af31f48a18e81ffed92a4577c56e8525a29a87d228af380b30a4b6c0516e591d6c0766076ba3aed15e609c786d35aed265f92198b14c4864269092f7890c63d4a07bd8292d138e0f8a4567939e41f2c8fff6bfba2bbc3e843ff8b6fe5b746c530e7e8525a3ff81d6c07660767a1da81daeb631075322e9c138d5fc21ffc5aed2db003eec0fbc073e07ab03dc81ee607d407d983ef976f40f8647ff03ffd15e63e91431d0c9b2c1ecf528b0144cbf24331348490900f7bb57d0ffe2da6a10c41c160e120388838d81c760e3f4391038397d401c921ffc5b4903ef01c8262c4292d186cdafc2d9d2314c1ed60fa707d783a690f808fb242bd031fc174c30cd6d4b5b0f03d701f800fb00fbf074301f701f740f7a07af03dec1d0e0f8a472501d450af40a4b44e3824a8159e5ad509401528c1e56c3b9052523ffdb62c5abd6c082282c18ec0a52052b8297888f68922260a8cae4657a32180c880d12068757f58525a31fcb5e25af32d8422bcc15ec1d2a0b2cdb0142d401d080f88875045d32321ad7781d291c5c07b00735bc10875b03b1c0ecc076a076bad8c41d768e8a42bd5aef83d083d6ed6d49145159e1f0a174c12f87eeb0ffe21e307da87ffb39fc0f8c8aca03e333d28a7a43dfe1c260e2a072301c61159d6ad60aa13d2a0ba8508c4d06513182a85aa78525a3d791e8c8c7f05d3398aad6316b345f88acc047ffa2e9867e40aca79570a4b673c83e290e948c7f118cb693945bc292d0e840e874393239ad18fe0ba646074cbd0e6d57da1ddf484828ae0eef8709405187ff01d700f400f6e2d568f728200a20981c7c5a900e310a4b67400e1687ffb39e600c43ffd25f00aca2d538f6296b5215e8a3fc1001b5428813070981ca00ec55f62b5368a6e07150399c0f684e791ebf5a90471583daecd442a59393c08e6454b21b810dc28d5f03585749847322929186cda1a450901420141c0a0a2d2bb698515fe0582038e039d811ee0e9a43c8a1e6908028a4b42cb224a8b39807c04c67968c445b814054d241409db4940d8f46c9225acb46e8d5a06af815001ade082b42252232c15560be345efa298c170e6c6ea8a85a4f6d2e81c9a73fc100511cc85d4273fa1138113d4bfe1c2e072a0e9830f411dce045a07712d9de9edc39ae73fc378d20000dde575686f082cb237291b9686e646ad01ab81abe0dde0364036fc1b16097f426030ffc458c095642d521500b3e22a5e08028596455722abd0bc2043cb3d504014525a16590d588d5b46b1235680d5c0d63035b0363c1b940d6a06f184dcd12fe84c04535940a8112685aa4214012d044742399186cd9c4457f816040b04071c073b023c80c440c4a03e0229f8b3b685d4280696728a0720a4b42cb367991ab40d9606cf836e81bbc0dea04c3167bd1b9686ae06b701b201b7e0dee054bb67c40b548a926a3b8f2a686841659171c4d6a0802859645572f0b80bc2082b42d521520a0342a5e1ae60d8f06df037281ba40df3054ba2ab9785c05e1114c57578773b6740b39e908246ef235681b940dd206f982ab9325b673a0af5673aa01a0e9a6a4807cc821f06d99754c292d087c2ea9519ea372d14d66d96b3845454b25504014473366ddb254886a0435838b921048dde46ad01ad8224463d0b35e59b30735d7d88200a239910d4086ba69759ab6a48038cc0e70b6b6b352d2461c1f58c35b5b0472430d23ff8b2548a16050b814300e200e62075901d681e7e07a803d521eb09876d92b2ccab39e43d1429291656859647ffa3d1d9e9407a261eb965950ba80f4a42c4016511a368d1e468fa19040c880c8e034301a200d2006a00679815a029489a5602d022d588948860803cb286f4900205aa643793c8012d60ef349b9a4d69136e0d5a06c923c1d0e000d5f06f7911c83b73650c1d1e8f4a452522cad1ffe858802ca2346d1a3c8d1f601c219040c880c8e0304030380c800cc60348019500ccc25b74679816812b0a22f20a5222d8811b484dc04bba11802594292914968b2b4495015e8a9464865078ba3bcd1374049c1e02a8c0819de8cf261bba19040c880bf3034801998829e85a045bf8976856787a282cb230d91ffc58ee45a702d3c176605da05db038ec1cf60eca03ed30f190c20591742b202b3895c61f22b21207c86406b3d280f84cae363f80690d171e05d42a3903ba98cc454850e9d0a4b42a8163c849281a4342f822e3c14ce0a6b2c7983ba90f849b7203c0363d00e9cc3fe02bd102a81f36d5221e4d54871f3705d40f850a4a450901420a8021d3a080288e6452523ff8b14a8827020a01138113c0e0b0394039f90e84081e1a0e96299b14ed8c86c69a28480a100a0e050501c990e548e5b6a238e5eac6481ca91cd6908246ef235680d7858c10393215e9e4fc1750735c63d0b15458c00395239ad5ad407266a4807388735a29f8152e85966c5a235681b740700054924090171c3cd826b5059646c7825fd171c0a9246dda1ab81bbe070108121373852522848a5fe1c9a997c39ba7a943a1e08008ffe2c4aa20381c240714071fa1c8880a286102c4c21590159d45fab12c4cbd1c5f4e790e2d0ffe2c0801f781d9c0ecf07b9960f50c202f896c1f9610514fc3a242c3483bad49422fb8054bb61e0080285964260225fd10ac0b8e02d522a49458c9a0b1b770d8f51b30d9287ffa1622b48c18691ffece82469f219040d0c0d4602b414041186e0588ab730a4a47ff01420b0c8d4900f9d0a4b47ff03a791254057a21ff102a815368a964793a2e3c151407ce4525218691ffece82469f2190419bc0686034401a401a740d4602b414041186e0a2605f90162034ac54e505732272a1bec3ff8997a3e4a0ac80566a2db0ffe07df321a81d3cd8260775b60b880b28af31de30fa01900221bd123faa75104643ff80ac840594579815985f623bc624210f9285252283c80b28a4b47ff02bcc7d00c3c90535891fd1d3c87004381235681abe0d5e03780d3ac4172856607c92fd0a2b741659afb04bdd2c051602116a7220e0b2c8b52873d57ef2bfa0f528afb40eef47c522b3c9cf20f9657e20ef882afa8d1b432081a20afec07515fa107d082bd111ee7acc3b5da92eb63105d38de21fbac2929afc68ed76a4bad8c4174e04b81fbaa2bd81d14850402834d5d8525af528afb41d3061e8224a81f148acf02bd54a3a95bb39fd7e24100114948b2b430815ed912560496049703adc1da457c5450901420141c0a0a03a221d490eacc8821d5f0eba452523ffd159e4e7903af22b2858ea52b029dd21d49171e108244bb2f9a16a3c10050b2c8fff6a4d15e5110540932049981da8103e05a62a4bb5e701d7685d429dd225f915940d8f436523af91ab40d63053f036e80dc442a614948a120507025ed1d148eae422d1039d71ec1005149485966ba2a14e814ec053c03de0206c168e5785428401dc10f6085d493a30f6644732292d1ffed747456501ec11ec6d7564234152400ee085d412c5a36f91b7e86e04371235680d5c0d5f06b1835fc0e0006ba06e981be81ade0db606f781b283614102402252224d282e0be3447fa1558178c091b2baba13010a6c89df04ef0ade822e504284732292d1d26892a02bd02a591b7c86e04370a35681abe06b006bf835bc0d7cf4a6a6fa8b8fa93f0a4b6acb212e0ad024cbd03e501ef90ba84eee07c5a50b8ae643cab4495015e88b321280202185d6dd6242cadae240f1e6b70151c85fdcce82469f234fd0d4286a243208321819160c8e066f01a180d100690067183258195605680d2b0aa280b4089ca05f98625410bc85462ad455978200a292914968596461b3462490144ea224090b42c437a547909b9a86381e1c8efa51642356845b809b70364236491b7424a945f121ab81abe06f406b7836d8089488934220951dc0b548bca42e20315818cc0a97429b210780a34044042400b6ad117c3cd616a225079049429291ffc0fff44e715a441e66a1bd2400921bc9e400efa49b9a14441ab406d104e595a90ad6c864106490325c194c0cd306710345c1a36069805933589089480c276b46a2fc811740460217702ef8a61a08db478722179127f579a08008b2b432003378acb689ca02a302ddc0814d44342508229c89488bf304eba15c819c6961408d904004595a34f91a7e864106430190019bc068606a31596d19c609ca02b40151816ee4b54420521282a21c11840c10568d582e8d3ea2520309da8868bf205458c0018062864106530345c1a3642ee08d90a4a42cb230d91ffe8550273fa2fa817d60bee03e22175074480a7e16b502a5d0ea08f9f4545028480b1055de6b0aa10051496d66003c12b53d087c0a6b02253537d1ade885660b90a4a42889596d0c820d3eac8d047247ffa19000cac0cde034301a201a8c05680573b404134ac0461045f06550a88689ca0477ac1ed16141d3e19c70fff46490325c194c0cd306710345c1a3606980593358d908c2060802362309d17e50bba14948ffe079db589089480c2745f902c2d85dc0bbe046da11b1117404602986821791e2689b7a88d04724595a30380c22544345ab82d6c502cd5e604eda1910114e09060334010ea401c3ca98fbc55e703c1358390c820d3eabfb040142392292d0cac06860344015a015ce88ba0230822f81e7688ef56ac027fd0a008480ab77061a47ffa325c194c0cd3068b8346c1a6c0b266af88ad4d0c58309e16568608060703ceda886ad5805ab82d6c9d1455e61e2705e43a5504004525226dc46740b0b4a41210e9105c8d5e08028a4b4595a18691ffeafee6acba182018160f3b6ad403ca98fbc2d582adc830a93c0c4080461fa2d880b600d4646a3a1904190c0d17068d83448164c8b0b6a3321200117409ff42802148010ac963608e4861a47ffa34f90d4086410322019580d0c068806a3034780ad00c3f459322b9d16146c6a81040c2a469f234fd0d42864106430322c19bc068603440338c192c09ca02b40625479fc2b9ea9c6185214948a4b42cb21869186c8fff6a6a21540a9f807c42a1fb4629171e0ee242841555114d60a620533024a83614a5081bc7a1d291afe95854216152408e0c0d5a032021909190e864643c72369c0e080641064301910191c24e906530346c1a7c0651069d81a901a4e062a430a230a90c680bef202a81831187e8b73031606bc1164c85b4058b027a9118e045108d955526a480f7e84732292914968c3647ffa1d2987fc23f9094003df90b10552403be226e8aa44078e422d093a424fe046e4315218d0aa64860807992232c119405211ae1823fd4b1aa3cf1aff0a4a430d23ffd829c414f601c01851187e864405932145019340668066b410b821f06e1aa8f429291374049c21fe551882cb21790aa0885f0454301708d7842929165689ba024e01444876c0614469f234fd0c820c86066f01a180d1006900671827280ad01a56183d05a0821f011290d6c8d6e46ad01ab81b8c0dcb9cf90a4a673cae8901ddc8508053f15360a9e6857aa9ad0fff4a4222a59171e0a8a2a6a81d4187fc40aa079523e7d0b1054e50ba08f3b923ea18201a7c8641034301a21184c1790087c044a435b235681b8c0a9fa8170a4b449501d41a9203e7e1ffed49b6a6822b2a571c29290f940ee34284153241d2cd4901f170a4b449504a000af40f8b6a5183c79a9688b8f11792833866dc25b545f1b4785794c069061eda10d8176e06418cd9549f4525268fc98d8127f0abf84f5c87b6908204dd0127022380be245f1a4e3487f810d787b340aa5a741333c2afe96965c3e4e87030a34ef06155229c3df41590159e0acea39f040142cb224c81266049a049b01daaa4351050a90ea2f243482349d0c820c8e065301919f9e551caa42c169a9d2c56157f7415e8152c8dbf437021b850d5c0d5f03580359c1ade06be7dcf0a4b4535c7e18200a16590b42054123e18a9783202321d0c8c86410322032381a7c06a40693c55b87ffa2c9949c6346e1656861a4573a2bad0ad08c0e060581a191a1c8d0f43208191019160694035203498187ea39d0b410401447323ff8082408260435021ac11f6047e071f01c811c8e54351c2f53e049cb04004437010604c942cad1ffc05a04cc685ca8200a2399a846886a0435838f86c44542b0707b50d1491aefbe14948e17428414df56d9486b646ad03778210438ba14948a1229bea38b921048dde46ad01ad934042929a7e48e7b1b12950080e9c8a1203e1350401dd485d40d21a1bd91be48d5a06b181ab01afe0d72513952c20ac286ed045e42fee1f3704014356035fc45aa882b46b7210f00d5c0dcb0ab153fe077521f090ba86f6a14948a4b428410ff81254235445c783e6d9d0a07c24793215ea0554100511cc8a4a4525b4f4d14240508050702828a7aed3dc4227022780e548e5b472f2271849c886bc6513235681bbc92c276f54f660af43674376d52b7273c8ee28525a1c98358089c6a0f753cfa78d0a4b44e3017529bec292d138e537d45c78b87c9d0e0c2a430a34ef039c4292d138e537d45c7939e45c3e4e870615218511efc8fff42c4487b8200a1659a326537d4495824c81266049a049b01c281c9e0e52075b01d701d8c0ec7040f81698a6fcd3a5456753a4a1b30ea68525230d912fc8d8f46c9235681abe06b406bf81b580e000d6f06f78409017c68be25f9501790178c07544315218d00bd40c730755a26dc3614089348a3022390a04090f03ac252b8146c0a5f4edf8b56c677d2b8c75f410050b2cd3544537014e814ec0e2b039a03adc0f420f6a07b594dbc95c63d8e0aa00ace03d822a5d1b7c86e046ad0357c1afe070006b7837bc20480be245e583ffd36140893422083d990b100594468da190419f40d0702a705628200a2399a690886a0435823ec08fc070628b1a2b384d00a48d45c70401447334bd9112c044e044f0227c08f808fa03940399c0e74532f425c14b08a66e4ae31cdd05500567039ada48c3cab509901ce1529f4c260e548e6b698021540159618f4297f8f2ad14948a7e054ba1ce115143c724322034381a26056827f783979a6060e57698681cb1136e0fff42c40165115ce8d1b445f019043c188cfa0a9d0a4b451f8259873104d6a1ffeaf755049019595a82945930a90a4b4ed7229ad8b2d291873742b3849ca86bc46bda35681abe0dde0380037bcc90d4b550e600eb303d003d38a2f28ace29769457076f54b081e8c8a4b696c81d211254040156b5215e84b6a8dbe4370a965008780d5a03580224d0d5806be1976082b8ac286ed045e42fee1e9708e6461b34ad90af80aff02c0816081ce6076203da01888a56e0ee743e034031a01a0e9a695d256150c808c874323219040c880c8e068d834fa8f046ed045e42fee0f9904b8a0f75206295783dfc1ebe0eba28c551cf825c519a823921869a50c84b828ca9466915f4057e057f039c80ec20474119021e411a36868e468f21904190c0644032001a20193c0cf60340019500d40459903a6346280f8cd1a00567875359024077e45dd8c0f80aa488db453d84568200211c91494861a69159495515f40afb057f039c80ec20474061d03b9946408d1b434723479807086410643019101a0e0690032601a001a640654033301a804b6ed25d03a62f39052fe88db44dd146280f8cb078441988738595b49583a9a85ae02d8149180aa41f1aa3762cae0800d25142041462a8cb41659a472524442bd055fc27ae0acf054d22a6d66b820ce8a6b0acb0c7a2d6aa92114628771d4628159e3cab43af0b87c53fe22f20ac28bfb87c5c1001165685502571abf9035362c75024b024b8125e049804038202c16672f6608008b2b4537814e014e40a73039903d9c166e518a07b1255f51a36868e468fa1904190c0c8e068381a681a8c0680067981ec91494861a47ff03ffda02085880993230dc5f1a056042f4213449f8e297e08008b2b68dc94738a3c28a6f029c029c814e60b3f0399010101ebed18a07b1255f51a36868e43208321819bc0d46067181a00159e51e4074921ec91494d01067f793f48144c439d5b750a4b56e0224a89405462a8eec1a901a4e22f29d1151d628cb12b8c1dc6ae1f117913a147c5c1001165684960497024bc09300e4e9d254ae30f7d04724595a186915f60afe03b083d9c1dcca320601c2346d1a3c864103220341c0d2025b745f98168116fc0b7a157f04724595a18690970519528cd22be80afc0afe03b088c811a36868e468f21904190c0644034401a400d0006a028c501f19a33e05a04d2b0f978595a2fcc18548b5a05ab85528200340190810518725718736839903d9e83dc1001101e04310705838480e220714071b145f99cfa292e901e409235a0334e1ffc08960398039cc0e78073e43a04e7f852522838c3c4100108e4880e023b516ea8b98fff828501c441d6607a007a703d4a8a4c15e015dc18860ca623a6e66fd2b8c717c3ff81d9c07d407d992af07c943ff81d9c0faa07d9919887c9410c41c2607120715038dc0e3c51480e3108e64525230d91ffed07b450d81438143c0a1f075981e801ea40f5a047b0312c9a428610031e1451c0f48cd2095c70fff68a222bb87a5c1840159c511b43562356d1ac48d5a03570358c1b7c06f606bb81b401b5c0deb037e0378c4960512c1e8d0a4a4507028280f18c5861e5d0596453f0b5a8152e874847a5a2a28a1a03c724467019101a1c056827f783cb913fe8b8b183d0f4642ea010050b2cd0a203a434381102c041602a0143e91bbc8ddf46ad01ab81b1e0dbe06bb836b80df8097f454ba2e3815140f4b44670307878e489ff032203cb91a1c05689fdf04014525b43b50dc086e26388a357c1ac60a6b06b781b280980883b0895040047ffa2a5d15140f4b5e3921910190e0d0e0689810290ad00460224104014415b42c4a18e8d8f46c921b291ab40d5f06b18367c1bbc0dea06f781b88a056840142cb2214810ac0548026c016a917ac05e117bf0a4b42cb2130112feade7285ba35681bbc05aa42f088b190dc08d5f06f782f8d14d742620d880d9a06df08b1812ac85e436c1480a285708a62815c16591b1e86c846ad01ab81bbc06f2053f02a5d0a9005aa42f0af4b8525a24a8350204016847820ada13086ca46b181b896b5410050b2c84c044bfab79c085005aa4449a963d163410f05ad4a58f089504014525228381414078c47972692087fe8d8f4364235680d5c06d6036a1329912d408cb09fd08e64525230d91ffed006457f816040b04076203da03e981f5c06222424a18400c7850080c6781f01a0188acb03e0340e4a0a28d8f436421b291ab406ae06b1837781b9606e2053f010050b2c8aae454ba17840b5485481e17082b8200a130112fe8a7e2820820ad129c083b041f0252c155e86e646af81ba81bec0c0715bd0401440b02158152e8dbf680d21ab81b9740aa0b2c86ac46b1235681ac60d8f06df037281bc604c044bfb40a80b548b8e053f0a9782cb217840b702aba149485964507028280f22879a62c3269200d9085aa43570178414fe95160802859646df21b891ab40d630356037780d943bf01057061a461fa302c944c15ea805d2a9c7c742b2c29088a7e5ae50fff457707cc82002292916568fff67e2a29bc0a700a72053981ed80f740404020302cc8166e4bde4308018f01ebe85d427f5a62190af04bda78e4846103220344c9e9c29290c348ffe27e803a4914244e7f07b126a6c2afa8d1b4347234790c820c860322035180d000d2f02e5030a90c28cfd2061fa31a8980418695fec3ffe1ffe87b262cf0f1c91e5e86440304016201a262b9a157e899e0ac14f8542bb13ee49f7c485b202ca1840ce043ffd0ba84fb765eea2bb875fc3ffd9ca7218e14948fff67d5218400c780578057713eb887be670229b2cf8707cf119247c5cf5281f1494d95717810050b2cc5990abf90eb95cc488b30c7790f15105686ac46ada357930ee8d5a03570357c0d880d8f06d981bd81b7607020260225fd2f94902402d082e2830b0ab4e12ad0acb19ae3fbf852523ffd9d404f77431d031d80c780a52052b8296c14bc405942ea02b3d12453c4490c64bdd1ea5101650ba84e7f07cb2ad7046622fe4242fab5498ca244720cf5a19101a36868e46870344c0c820c86032b0341c0d004f4a27a581d45159f3d5e0ad0057a43130a4a4525a24a824fe12800d1f8cdb4437a3cb9088e03c1953e2ec4e9e90bdd61494852c9b5d0a4a4595a16591ffe8acf02c4015a05514079e50de920049e40137350c703568288c0d7f038003c1936144f2902d022d580b54896b09ad236491abe0def1d77a44714f8c2cad1ffe9a5545bf02de8182413ff456322c1de5c410050b2c902463de092610e009b5e483282a5d1ab405b8041d81b101b1e458612ad04004595a18409e0684960497024bc0930076404038202c1666059c273fce8e8595a18699dee8bae05d78176017640b2f02cd018709cee4e7f1f1f4ef542a84aa7a73f81ef90ba80acf1df10b87c53ff3b8614948a4b450902838141421bd074b23c791e66973a0495068fc34eb160214948b2b47ffa15a0285c0f8b56a0816515aa4a94f068da19100c820cdf03390344c0d400cfa06838351834ac054e02d022d589d888a12050703a59971a3c7a08008596430d312915fe80608060583ccd13940c3f462b086f48b3c05aa5e55a25ac5eea935a67508363d0d908d926436810291ab406ae06af862540d580700037a037bc1e3cafa38807466b9037440408010a4a47ffb21910c784bf54322032bc1a3c0594459533a509cfe3e4e08e4a3221fff0807040582ccc0b38075e57f20b1d435372f621496896635b53fe618550d3e51c486a096a9219100d40061460410c2a84e30292d5a902d96513d05e4021f1c3285658b6b55f510fee0aa00a4a4525a3ffd9caa891e0248829580a5c3eae474da1959195c8caf44e381904190c0644066981a10190e0aca03e0a1001159e1280093f90ea41dfe898f421c010291f34854626130fff672922bb87cd429291496cde742840271c0f828fff670e22e3c21048dde4378235681abe06b6036093900159538f2149489ba077fa2b3df34411c914948fff671283a6d159e3e680d85011291126a32c077fa10d808824e1f4ac28900d48640b160320890b00cac24d5131f12d707ffa2b3c11268441119b03ffd0b2890d9291104004525a3ffd33764e04074da2b3c12544df209400cdb446580eff47cd21620264c859442a301a3908148c86021c024e80cd4263a4658158507cd210011ffe85880993216510a8c0d1b468f210290c8206440328019581a0e065446370a4a4525a26e809b80eff43c4296b8457a8a630533829ae577c29291496877444e313711142407c142ea066ec08008fff47cd22b3c9002058809932165115140546068da1a391a3c8a97565fa1904190c0644053d019400cac0d07034001950154e882e46370e9b47cd21f050ba84db30cdd921dc9b74860822cf0f3687ff03ffd0c2885ca4697a19101a3c6cbe14948a0e050501e498b303cda14948ffe269fa11a01424050402830283c910e4bdd261d936811d8c48660fa90ffe07ffb35dc56aa8fbe47af03b5c0f3c9d30474303efc0e480f7a07dd03dec1d0e0fb203f0121205f880f8a6422aef1815de19eb468da19048b0c9a4806c7a36491ab40d5f0356035fc0e002fa3056786c2877ea3aef1e0d0ffe26ae83eec0fbc0e7e076783d581ee60faa03ed03c9d0f388eeb5dbd03ff82e900f8645798fa4548fe87004381235681abe0d8f037845808200a292d0b2c8c365ea5224c812660936075b03b1c0ecc076a03ac23ab91d4c89c605d3812f91b1e86c846ad01ab80dac0700036a135040c54852151830a4b4517a46187ff1332d0aec4d2d4495838481c9e075a075b01d701d8c0ec703b303b3d1da6076a269004be21b4c3ff89a3e4d12428501c440e600eb303d003d381eac8f5a26900f5287af534507ffc3ff81ffe843103830384c0e240e2a071b81c811c8c43b7430802bba33cc3ff89a080fbb03ef01cf81cfc07aa07b981f501f5407da074f321ad0c21328e14948fff666ca18400a100a0e05771301499becceb267ba15f01ed5339699e04ce5471b039cc0ec407a607d74862838a039981d6e0f3f07bbc862844b0382c0e500e62039d01d06431515e51c76073c076501ea00fa532923112188c0ca50be6c1d1e0e9f90c50a4b61cf10f187a94075147bd83a1c1f6409c721dc8f8a8525ad9d12104afa890f30400423923ff8997884080409023a811d60e4f039f239fc997c3d4a1d0d06100cddcae385252292d1ffc4ca742be038dc0e740ec607a703da80fa407d443eb121990e988508050703b990f2089c625c68f7f8cddcc978415a252d14cc3ede3f943ff81f760e3f0390039f81d9c0ecf03d503d581ee40f7307d548028200a29290b2ccc2e244392f7498764c5b45058281c98cecc7a4499024cc126c0e52075b03b1c0ecc076a040f83b5d1d768e8a5b1883ab90eb08af705d33768a02890e78878c405964320f5280ea28f7a07bd83a1c1f640f5e21e6331ac3cf511ee021c292d138e43b81b398f0687ff01f781cfc0ecf07ab03dcc1f5407da07df23e191d3cb5081e4f0ffe262781f781cfc0ecf07ab03dcc1f5407da07df23e1990d23a7a1496cc3a202890e78878c405964320f5289090075147bd03dec1d0e0fb207af1217d8ca23cb921dc0ef3078343ffa44543ad81d8e076603b503b5d1d768e8a47532d8c4174e0af704e33f7585252292d1ffc061002840283814144c1744958384c0e500eb3075b81d881d940ece476901d110ea48756475d24fe4138d166614968ffe25f79301495c685f2072301d041da60f5a07bb83eb81f6e0fbb43bb23e1d1d3ecbf60f290a4b47ff029b81c540e6703ae01e800f680f6e07b923dd81ebe8e92476fa3c69138d2e361656861a45f302f9c0b300b36287f0a4b47ff014280e240e6203ad03cfc0f4c07a803d521eb00edc8f1743cb21e891d1e89c697733d4a1ef50ffe049583b397a943b5a0b380ebf4cf5b11c88ca23c72468da1a391a3e8644032083218191c0c9f0329019c80ce80cf706870344c1a5e069c034f0195819b406760326019a80d000d3206a7033ce5dc417522cc429291496856825be01d11975685080507028280ea487564757a271a4414292d25f04b8c03a92216c12544ba203ab32e3475d4292997124b984295014445ccc0ea749400cdb5171e682a08e4861a47ffa275913ae88aa45f90239c187e88c6058919ec82ea4599a5bea2e3c97063aea1494861a43040309d13ec8bf2791b0a4b449502b3c085c336e163b8ea78217097785252292d1ffe8a122577212e0138e0eba429f02b3c0b104b5e03ab32d8c96d08b8f0841230a9583e3e681d4f0fff65a732d1c962a0b0756a7061a47ffb2cd596548b075b3f0a4a65aa21498144c051202888f3718c2a8873055f1891830d2275913ae88a605f90b67d1b0c2738966a4b4725938649553f04af81d5f0a4b45358298814cc1b0a5284035fd0d828d5a06af81bd80de025ac05f1a44701d4e8bb712a304c68525218690a54097665952302c0c220c3f52bc818b8145466a61494ab5345152361852521869962a2b53583022b990c288c2751ac830dc08c20973062b878b914be8aba055d8269851f429291496861a460581820187e8eaf657c0297d12ecab70028d018441d4ebd3d428b096b8176e1b0419342224d4d8a0d7f422083aa91ab409a6437b02f2c5efc2929149689ba026e03a9d1d54851612d7028fc36089b160c348ffe02e5030a90c288c0b061fa2fc818ae195e042f08db8200a29291496859647ff12af112640933070901c281c9e0e52075b03b1c1d9e8ebb645706a6c339c2b5c17f21204533d68ea6468da27180ba80641032b12b111425224a1d1484be42bd0363d1ab40d7f096b82b3df8cc3ff8954e0e3f039001cf81cfc0f5607b983ea8915c1a9b0ce70ad705fc848114cf5b20081a36c66203209224c74f4100511cc8a4a4525b2975104c04310435021ac11f6047e0383038f81c8e08170717322b8353619ce15ae0bf90902299eb5e392385d1a36864404e3017500c820d0e06898195894f48a120507028281c1e8e1f4567824a84d009a9346b7a25ad25ac292d1656856824490383d0af4150b4567824a834789a56035b235b91ade8d725246827380b408d5a03570357c1ac60b5606ef01c001b140d9206f9041fcc0d4292914968596461b322e5097009c6246b129190b500c4e062781c880e841a9b0ce70ad705fc848114cf5b19881a36c93b0ea104014473229291496ca11420a01138113c08fa0705839ec103c08f30735a6a6c339c2b5c17f21204533d685d4068da19040cac4a2045090283814140726472da397949c886bc435f235680d600dde06c9c40c8525b22480e4c857a023826329159e092a035e235ed099c0d5a06af81ad01ade555e0b2c8c36650022d380c500c52071d919888fe41a9b0ce70ad705fc848114cf5a1d399128346e0802859664e1a14e814ec071403d083dac10360b4703d826a6c339c2b5c17f21204533d685d4068da19040cac0a4b64e8922481d26857a02a622b3c12540dbe46dfa1b810dc286e246ad01ab81abe06b006b181c001b1406be036504090815404c0483b8956852522848141c0e93478da15e80a988dbe4370a35680d600d7f035f04b5e0554239914948c3664c122bfc0b000581071b01f01353619ce15ae0bf90902299eb62391194478e48d1b4322019041a1c0d13032b1269d14240a0e05051a3482b401f9991240e9a5e5c815e8159e07e147e723f2d1fa48fd347eb23f5d0fd88fda47eda3f791fc487f247f3a3fad1fde8ff347fb22cad0c348fff42c4069580fd085a043ff112911ff40c0b09df0fcfa4a3a1c441e8c9a9b0ce70ad705fc848114cf5b11c878e485d4068da1a390c8806410643034381a2606560340035380ad04958244902cad0c348fff43a422b3c4b6a84360d2b0168189488c0b17fa030fd18548b0702ee02d68555429291ffe8a530509028381414464403a421e311e5c857a022d069202e74047042c4022e98304292992740716233106a6c339c2b5c17f21204533d6874a468da284a44a41750926e0e3290c50a4a6027867a891b6491042960294c14240a0e0ce8a383856b819eb62390f1c90d1c86440643034381a26066a06a7119100ad004004595a3ffd159e481202c4069580e8c8ae642d0215181776040a529c010e04c9523a833d6c4721e3921a390c880c8606870344c0c98068006a7015a014948b2b430d23ffd34ac05a062523191118162ff4061fa30a9160e062e05150145016b40aaa421b02b3c437a24980439ab469082cb41208008472421902198086808060595a18691ffe858802ca2346d0c820d0706a33074a3312292d159e092a0940402b8200211c914948896044b81130113607300733039cc0e78074007352175091868a1205070392d8b32396a1cdec8c01e4f0e4b87ffb16780e5c860802c401651250615d2915ac8b02446922b9112c07300733039cc0e79229a0e4407402325c811839503ba81dce0eee076f01dc24535017877142929911a488e6027867a8913885080507028288c6e6b029122488f15ae0bf9033d6c64b068da3a2d0c8206561819af758234114cd7fc0394e1cdf218a14948e1642843fe183ad01ea97a941eba08028ffe020910edc3904f5287bdc292d8c86c5c645358298814cc19d949612ff44be98594853102998cecc11c91ffe8d3e4350219040c880656068f486892d70fa251b1e985f77eb0fbe457b43c9857bbe7d82ca2c1e45954f5283ec42b3e1c14f5287dfcf5283ee429291ffe863c9023484e07ff01f390f99216653d493d749613b7a07a583e6c0fa08a4b463f81dc9174e0f9f1fbaa2bd874bc29291ffe8491908b0ec707d52f5287d94292d7a9409c61ddf0ffe03b0120703e743ff89064a47f438021c0936bc8d5a06af8363c1abc06f004bfab57845840f27569a48319f033e36852523ff80e0087024daf235681abe093706c7835780de0097f54540fa2445840f1243c0a1e71136e0511051b3b489ea507d0a33a2363d1b248d5a06af81ab00e000def17d1911c84a3c4758308119e6406c1c0925b0be8e1ffc0e3323fa87ce86df21b891ab40d630356037780d950ffe098413228cc4bf0a08028dbe437021b891ab40d5f06b181ab01afe0d6f036506c28d3cc292d138e0f9b8fd30a4a45094687837b237c91ab40d630356035fc1ae4f4661ecc46e3456791bd48e16076023bf91f7e3bf46c2927964dce1f3f1f6e129608b70d9e09e783e601dc90e700a4a63ea91dda3e1437791bbe86f046ad01ab81abe06b6037b036ec0d820f4b0200a16598f781b0a05f12224d0b88085215250a4a47ffb1bd81e9647bc23d70e978200a292d14c60a6705358409149309b04038126d7911268d5f041d821489f0c29291ffe8aca0abeafe305fc819ce0d4d8ad701a36868e468fa1904190c0c8e032b032e8198c0ccf066d033781a8c0d53064f019680cd40ce3067b01a001a6e0d4e067991e001e3ea18e09b9a8b70288c0d5a05f122f8d1df6870008520b1118e82aeda8d6af86a0ba81dca0f98073807cf81dc91e960a4a50de91dd514243a5e14948fff637b029290b2c8fff639f235681b1e0dbe037b02a5d0a820542074ba16a91594157d57f206a6c56b80d1b43472347d0c820c8606470195819740cc606678336819bc0d46064f019a819c60cf60340034dc1a9c0cf323a0235794b5c0d5f077da1c085888abb6481204470136e3c3e0802ade710570a4a47ffa1ab00e0010240a2303a5d1df68aca0abeafe305fc819ce0d4d8ad701a36868e468fab1110c820c8606470195819740cc606678336819bc0d4606a9832780cb4066a0671833d80d000d3706a7033cc576cc6b504db83c7d1e1ea2dc223906e043712357c1ac60def036513968525214208df00e97637d2bf812b0a86404643a19190c8206440647034f80d480d271179469c87ffa2b297ef429291ffe84911d2f0a4b44950100511ccc6e7441381138113c047c047d01d08081804782340046e83e601d82336c12e00ba8fc660ec007c403e6029291ffec69e4234012441424405e073583d181dc499bb17f20673856b81a9b0abeafe301a36868e4320832180cac0cde06a30354c193c065a0671833d80d000d3706a70bd258d6a078e430d2afb8607ab04603be230fd8d4c06061e650472452522cad0c34affd0477ac15c0c288c27625202fc80b408c3f42dd01479e4dc292d8d348947028b092c18d1e0dde4c4d897b87a591a2074bc18515fc430aa8b0c8d8f4364235680d5c06ac06bf81b505f461b0a23472c1884b3105a8525a251c0a2c3c020da322f1cdadc1ce2331519883a7454880f9814d947a581d801ecd19d61af48d7b61e101ab81abe0d6706b7b5c483b003d9829b287cc8ce107388c9305964260225fd094c62da0e7015228cdb054287870f4b8cc50cd3213d040146ef2378d1ab40d6306c78358812febbbc09810ffe0234119250fb48f9b47ffa2bb80f848aca0525b192c1dd489c602ea10f74525c292914b513de1924864a4320819100cac13055aa50a4a4284448c8525315ad0a100a0e05054637a2728b2b822d119004961171a11cc8a4b461b237790de0c55946ad0357c0c04694a8b1abb7a0200a23998c240eee077123b691db6c61f4841237790de08de346ad0357c1ac606b6035e01b041ac412d7195d22a4cd4c4292d1254057a0abf85d0527ae06bc46ad01ab0159e82320c348c3f4605ac1c8200a292d0b2c8c3662f022fa817dc0b4605a581884188e07c4479da3ca90ba8092a0567868fc8bd88d8f4364236491b268d5a03570357c0d6006ac06bf81b500de80d6f035f0f3951126844a4533842e516b4935126b484c043562356d12cc094706ad01ab850b00deb05eb0bdf84732292d186cc5aa03c723cc98b8ca4b046ef21bc11ab40d5f035e036cc0d820702096b8409008b4046e62aca23280c0408ff4315228b8cf6c100511cc8a4b4d24110312e740d8f4364236491ab406ae06af81ab01afe06d1038001b501b6c2fa3096b8116808dc88ca0465823fd10568a2e04a5afdf8525a17508b320f16449502b3c347e12800d40886382e74458e5b330a4b42bd04f5c2e74092a2e83057a76471a48220625ce81b1e8d9246ad0357c1afe0def096b82b3cd3ac3ff80fbc0f864775a3c9d0f38bb7a8aff040144bfa13018b00896a04a590029d13859682cb215e808b413d70c580b8f5d13c3ffd0aec0aee07cf915b576f4456e43b9217505c5e2e461e3f0ffe0f9d0ffe21ef8f8687ff03ffd8a8e8576057701f391f3e0f7e4525b0da8125409c709eb855fc25001082299f061457fa0c2a8200a23991bbc86f046f1a35681abe0d63035e0369c0d820d62023722328119608ff4415a252cd5e43ff888d6453303e723df91496859661b5015e8125409c709eb855fc347e1280084102a6915368be242e212f28cdd911c889183b7a226fb13dc339c2b5c0d4d8b54933d686440347219281a1c0d130697832187972056803400353889c68a4a4595a18691ffc0fff4605830385fe80c3f42d0230a9160e25792251a2d5c16b40b8f0c94014400a540aaa421b114081dd6876c5731c04387ff113f40f028f2742bd443c97318292d1254249816988b40168d4292916568a560982a1959195c8caf4320832180c880696069f01a981a240d0e0349015a089c68c0e225185a087ff0185189481a560b950a4a4525a2cad1ffc0fff47c323b89125405882261a247c260a86564657232bd0c820c8603220346c1a7c0d12068701a480b22856809e3a69581816c1be14948b2b4ce70ad7035362d524cf5afe3077c40644068da1a391a3ebcb902b40344c0c820c860647069581aa60d4e0679816818948aff42251a30a90a540b8f171b449e98370b2b830d2302c5fe80c3f42ee3d3d85252186924fe1a3f094006a0420fe111c05f121df10f0c8bcb04db8a7d553a60526061fa302c63751050260b105a0b2c845a0471ad8b11af48d5a03570373c1b1406d406e982b4813d4856e42da149b89eb908282bd055fc27ae208c56c4218e92d7013015f46efd61a8c8d4b4320832381a360cb2098299eb8525a3ff80fbc8f9f43e2310681ddc89c602ea066ec887219ce0d4d8b54933d68644068da1a391a1c0d130320832181a8c0d4e0595a15a00af4444b030a2309d0b581a56362d0b2b430d23ffd5fe80c0b0607030a9187e85a04583895e416ae07824c9403ca9128e045a171e84c0852522cad0c348fff448f82958260a86564657232bd19648acf0320832180c880c8e0353034481a1c069206a5815a00af4157f054d22a2888368c0b060704f1ca58c69107ffc3ffd88281305056508d3c45e5010a195e8cb24322032380d2425b760a7a352d7fa4165926b4ba2509810a4b47ff0271c7c3432bd48eab58e0844f29e0b2c85aa461b25f203154bee16af41af146cc35ee87e6b5925b169d920841237791bc68d5a06b181ad924cc100148faa48c069f234fd0d4089764320832180c88084703200333c19bc0d4603350338c19e4040a4417be848771263714f5424a8159e8d521ffe8aca1df50fff45650f3387ffa2b287a3c100116568a6f029c029c993ac292987980eda45070eef85252142014163cae1ffc0fbe4bd7be919ea50fba822c022cd2c6c22cc2b741af11af68d5a06af837780e000def08410409083fc2b3e1d8c2b3e1d6cf528725429298750c08206058149a1cdc4f5c2afe108219ae14cf8525a90dc1254127f21c01b7b8525218691ffe8aee20410302c4b6e8644067901a90bf34f5283f042728114c13b208e48c2a52dba34f91a7e86a1432201904190c0c8b0677033780d200d3a064f0338c199c09ca21bea13b113aec37f024f028f911ce22aa7cd0108266dd3e68210506400667c3758595a3ffd0b40860c449f02bb813aead6018550b2b45bf82de80800af7244bb21270093c04c1020521089218c2b3c7bf43b5d6c6234b87eeb43641f5a4360852523ffd0c74063c86490a4a4525b0cad14c60a6705358d8c518fe1024463d86c100a1007014703a1ab81ac60dae037e01b0886640472447323ffd0ec08c1e02c4027f80eb08608201c1053d164c8594432202b28195e0cf2075f2224d282e08ff44878111811de8eab42423c068525226e809b807544755a954117ae952a1494c32542840283c1daec3201d15431d076ba3aed174c0af37eeb0ebb45d302bddfbac2cad83040e8a475db08210c0842ac215c08bc885d0c30121868561461fe24fb12ba05a087ffa1901190e86410322033bc1a2e0d1b065781a90465c8aca47330a4a47ffa26e885a487544320832981a2e0d1b069f030a917de42ee046da561580f62558075f22b29196411c91ffe8906182d82c2d159416520c348fff60a410b2585a4864106530346c164c8c6b182da30fd1a8e86a44643019101a760c870ac28c3fc49f625d20c19061a4320035182b0a0c3f587f818181d5cc2580eb142c44320819004aac95854ae9061a47ffa33281a360d3e0593231ac187e86a443220321c2b0ab5a60c348fff434821a495c3e8641032202b281a2e0d1b035210624e97411c91494861a47ffa30dc84fa862c062f02c28160e25b7475f21910195e0cf20477b0a3418548b8f11792c66c0d208d2743aa21904191c09ba06530191814be9585534b04724525234f90d44864106470190019561585046d26b345edc0912075721d6184b0297e1656c24b4320819000cac0690069d035182b0a22f2187f8bb641d5cc267061521a855edc0c8b03ac21831199c4258472304724595a3ffd17de05f8202a816810eb08b7f212c0be603b84424e046d24fb059342929149689ba026e01d511d568516051f8de1d7d3a6c2a5f301afb611288db852522cad0c348fff4653033bc1a360d3e059322ca90b100b16056503af9842e0c2a45f78316817e405f80757308880b409d514607856150858407b03ac219094ab00c8603aa21944137408c7052fa11b10a34045120ea89fe820021a491a4e86440647032bc0c8c158511d686ae527ee236a08e4a2f242e401a450d248d27464301910191c0d3b0657819180c1888ef4ac2a5d28239229291ffec03820a71053d0c880caf0679019f81a140d1a06a788cb915940ebe42a71065d83720b2642c402c5811de8a2a20ea21904194c0d3e0613a185117de0bf205c788bc91d5cb19b0693a1d51191c09ba03230297d2b0a051a12e90236d11b487584228822e809fca55913cf04004595a19000ca006900ac288bc861fe0614469fa1a850d44af6e06430322c191c06610667032ac11b688da4463a212812ee9ad442fc02d7d1cd410011656861a47ffa2c780c580c5b0613a34f91a7e86a1435121904190c0c8b0647019000d200c9e06950333819561585117908e9511b6841a0d97020d816cc097742d0216f80b802b1e0c348fff461fa1628164cc1891179018511a7c86a24320832380c800cab830706904693a1904191c0ca603230561529d411c91496861a47ffb03988070414e20a7a1910195e0668066b033c81a660d56119722b281d7c892a12ac1039c8274c0b603aa22fbc82880c3f42c502c9982a6a2f245c901a410d228d2643208321819160ce2069b034480ce007606077823bd120c3e840bf90614469f219040d11040a0d2500ce1a8c86a44320819101a7c06928065061a47ffa1620807876c217e40eae422d0279d1b4e86d446ad01ab81afe0d7a5c6f0a4a4525a2cad0c348fff52dba309d0c880d3e464d032bc0cd00cd60677033c81a3c0d3303520353c1aac0641119721a200d200d2b056508bc81d7cc0b60495095600ea8c102461b8145014bec10b062fa2c991774055a058b02adc0b4085c144ad8257851f418691ffe8b1e062d82c284a6204c204c7a8c2021d418691ffe8c3f42c502c990ec08472452522cad1ffc40ef0477ab68c144e090702610297d484abbe4131f0a4a44878147880ca0c6e447122ad811742bae0af43aee14948a4b605483ab981620ebe449509560816c0754424e0144408e48a4a430d23ffd81888bf212dba1910195e0668066b033c81a3c3c0543b021620164c8c5b05850131911de8a3a09850a4a4525a18691254255803aa21444815825b74322033c80d480a5f431b0c3f85252292d137407544495255887ffa2b284b62957d49412c1585f9902003b041168471c3aed8120857a2052278183b0411c914968fff52dba1910195e0d1e035208cb915940ebe449501d810b100b264585023bd08b4090f203288e383b02292d0c348c0b061fa1a910c8825b742bd0116817de09e7436a224aa03e42fcc17e40b2b430d230381816771a2af2238e14968a660d85224a81afe8e8a46ad056151b4e06404643a191909e406410322032381d5c8d3e03520349c45e42fe20c2908e6435e235ed1ab40d5f06bf835bd29dc29291ffec057431e03aec1ffc40471f0d0fff456540538595b011430d43ff880963e1a1ffc3ff11c7f061a47ffa34f933c41a8214948ebb2023a14220234f5287c54ff807bf4303c0c0cbfc20af4cd62353625b14cf5a18511a3692fa5fe90fff460582c48164c8d1b468f219040c880690035008bc830a43ffd164c8d1b432081a204aac2bae08008472452523ffd101c080f02190219810ce04340403020287fe0bff1431e1005d0e2c99bb16d68e2f85650e2f9ffb03859437a289e0717afe3056360716442f0863826e6944606ad036581b3e09862002815e870743ffd1c64858814fc016511c3c8d1b43208341c1a8c0562583622f2c179e2a041c350a4a428401c595b163fe11c5f3d4a0e490a4a47ffafdd41f9c872443fe018f07fa685081ff2871697da861487ffab62c1c5e8aca071923ffd0b1019ea02ca28bc81a368d1e4320819101a8c06a012dbabfd030a416591c2cbf8a038b2ff095c5e218e09b9a51181ab40d7f096b868fc34c2bac445f1217117d6c29291c1c8a127f6f0401517d88bf079b00a9b454d225fd0a808a521ffea1bd144f038bd431c13734565051181ab40fcb558d836581b8c0dcf04c302a781f8e8fca5fc60217811b487e147e923f4d1fac8fd743f623f691fb68fdf47f1a3f990fe887f643fc21fe8419c0be2471922b48179607e64571132686492b008325429291ffe891e0248814a014ac052e0707268fc24fe21bd05f122f8d20fe111c05e582edc0e188e1a44d3a613cf12429291ffe86101f600fc207e723f481fb5238481c1c84917a950a4a47ffafd887a948491070781c981d26a16e08028a4a42cb23ffd1054092b0499024cc0e140e4f072901d680eb80ec6076583b4c103e05a60745212f809220760475323aed7e763f441d7d0c3646c7a364973d0364e14948a0f07ffa162015942d4115ae0bf902b0abdd67e5a9c9f3615040142cb211a07e46bf251181a1c281ca4081a040f816987a78fbca7d520c325f77830d91bde070205f128ac45f1c10057e00165a0802bf1e420881048104cf0ae1d7604015f8d2105133c41ec142dc23991d4c84be571ea363d1b248d9346ad0357c0d600d7f06b781af81126844a44712242c893cfbf87d7ebf0303d8099e1f55c10050b2ca303429d029d9cf6c10050b2c882a0385039481034081f02d30c6441d14bd3c075dafb587dd8907746af81b780dc0d13a7dc88d5a06b301ad80d78044a4471a1160220430d91b740a92054d21b810dc28d5f0358037bc1bfc0be245f1a30c918defb4214fc2d6a5cf6a36f915248d5a1b750c3646e781c0015a4062a45fd831980c640c3346fdaa3010d5c35d006e98d72908b02b6e7d66faea14948fff5ea5212447102f26a14948fff5f5a0f529092238810e950acf1d770468056783aec1cd607b045e3061a430f030f8982c1ec01c5cf0420dfc8dfe46af81ac01ade0def0370811296b802f8e0e28f0421e7e0f6a260b0c3646bfa1b010d848d5a03570358c1b3406d007038265d3b96632e1ffc3d4a071f81cf81d9c0f7207b98fa0df404292d137efa16149689bb5151143612ff3d4d14950ffe07ffaf9f1c4e43ff87cee3e7b1d3d3e782f710ffe0bdc24f5c69d63e1a27aed3ae149684681f058f97d0ac83e6f5dbd21381f1dc3ff85f12bdaf0775af8ed7cd034eb7b430dde43782378d1ab40d5f06b181ad80d820d6264d10a4a57c4af8dc7c6c97485a75a283c1bbc86f046f12378d1ab40d5f03580358c0d6c0da706d9837e80d820da606b106c2814968ffe1f1dac9a10acc0f9257f20f86811b68f274228818000a2ca2ba14948ffe03c0a26e9c36426d9eac429291ffc140016b60f8881dd68a0f1f150dfac41188f2756ae3e1687ff0bec40acc0f9257f20dfc11ffc2aeb0f9d0ffe1ed7a15981f24be1a0793a5bb15984ed5a149485061886850417ad43ff81bbc86f046ad0357c1bf40702193301f390f38a94f53f10ffe1ece0f6c01f0cbdbd0239229291ffc0fff5ee12bec40acc158507c9250001dd6ab1b1ee90ed587aa48f2746ad014180e001ddb46ff2b4e50d60093706c9825fd515022c20a0583c490f38878144db828d80a223b48463b850411a8c8d4746a5a1904190c0c8e0649032cc19760cb217fe823bd60b6045e4c790ffe07ffa37790de08d5a06af837e80e040c32593301f390c08079c42308162054dac1821ffc221f4643a191078e41f3a1ffc17485a75a56151bbc86f046f1aad701ab40d5f06b183e490acc926e0ac8f6ba1754e93a1ffc0f865ed0ad3ad1bbc86f046f1a35681abe0d63035b01b041ac4f5564b2813df16b60f5553ae8823214948a4b47ff026d87aac864043212321d191486410643019101916064e0653032cc19a60cef068b8346c1a6c06a60689032bc0d480d0f0a08015a076f48a0f042d03e196ff604e0026f01e051e24bd7119328dfac1f248f274ac63c05823923ff869d68dde46ad036f87ac6958c0a4c0f01411de84560236222f83e7411c91ffc0fff47c9229f8152c8a8a03e7216205b3c1b1a15cf0a4b47ff3d508ac2bb7a87ff03ffd0ac8bea61b1e0dfa7a013b7a5e6c813803c0cf2640a22049c359d04014525a165918fe3d25429d029d80f420f6b03dc01ef0138e34247a59193a1fff0a4b461b2298814cc12d75460035fd0d848c324619a35681ac606f6070382f8d450c2f8a7a543d260f610ba60f6108934a0b8449c47142bcdcf6c1659186cbd0645d9817680c500c52071f039ec7a348ba60f8537917a2d0fff516a82b283e44d89417bc86f646f7a37c91ab40d5f06b181ab01afe06e006b901005361407c24567b2359e4ea2e9879fa871c073b03ebdcaf41301779a25fe08c0217a0b2c8c365e5822fa817d60c4f072381d08168c062105678f3c015e6185a1bf48dfb437f235680d5c0d5f0356035fc0de80d6f06f78d87d904456150c80864105678f2811ffeadad056507c68239223bd117c91120988e5ba1b1e986059db0400452521869117c0a3a048b232ed0cbc8cbe465fa32180c880c8b0647033ec1a8e066403370342c1aae054e061fab629179e042405458135118dc860a12c729d6080104004220810881126840a5257220b81064f00e14968acf1e54238981cc6e5721c1e072671cf0a62112712f872eb04240ac10a4a426e026e81e1c909b1df5049c13170d1b464114e50e4d2b1b08d93c874735bc8e8ee38fff9c430fff8525218690a223c05424e0f01813b6851c0261030fd18ae8cde1e8cf2320a3830fe0f8807c0071703ffd7820e21a78543c4f497c01f101cd40f4603e005d201f0e0e6b071703dfc78f085641df03c0f87af81c581dc4bc7142340f0b1190c1a91df1c1e881c5c0e6b075d01f040e94840147ffaa27853fe0f7e43df2ef880b102a6d17f2015a05aa4ace543220344c55140f3248328aba91bbc8de34d9fa35681ac604a406c78358820b64d6a1496bc3f4713838a80e640e6707b381ed00f6c07ba07bb03b7d174e09c611908ef7c7494292d1e8c13fb03e2039ac1c5c07c0075d01f040f440f7f038b039a81f0e0ee244e308c85dfb42a1c08782abe15ecef6e4642383e0f8207a203e003ae878300f46073583d7c0f880e2e07bf81c581cd40f871e08af0400e94a9ff2b0b056407a3038b81cd607c4097c0f039e07cde3d08d0a5da7818b3020d82ac6d77c128c945cb8a2dd476e0dde4d68a89c8b2e8a4a85252282d20242edc5554402d1b1e86c846c9240f91ab406ae06af81ab01bbc0d9b06b7901697a4874a86c7a36491ab40d5f06ef144196f385aa93402949c38c429295abc135a426021e314584050602888a80079742d7c5df450416a941a1953fa343a5f04b3021ebe0f46075d01e897a4c239908f808fa0393253955c5a06bc46bf24d6909808d5a06b1837781bfe28a10b2d0ffe1d9121590778c3bc2456787da87ff05d201dde85d41f7d0ffe1ddd02b3c0fbc0ecf07d53bb884a58259c415c3ff8159e3dce14948a4b47ff0edfd0c740a6a053582b3c0e400e7e07ab03ef91dd6a47f438021c091ab40d5f035e0363c1abc06f014540b5780980897f478923c9d126e22c2028881e71146c0a060bfb8297d19de86784679a1904190c0c8e032b01a401a8c066a068f815986ff68f9242bb0ed2076728e9e4439023891174b5121ffc3b255dbda2b3c7ab4edd914968ffe04e381388775c3ff8159e0720073f03bad15e60ffe1da58edb00acc3e4a14948ffe17f20ad7076a8157d468da19040cac13df0bdc0ed391d3c85060793a5bb11bf48dfe46ad01ac01bbc0d93747b3b2b1d972d5e85252296c28208d4b4647032c81ffc17b81bf60e9e87ff03ffd2f70e2720800847245252297d19de86784320832180cac069006a3019a876728872021c19978595a1869131689924b6da2eec0bbc04d002d0230fd1826b0721b1e8d9346ad3a6e8356235791ab40d5f06fd01c0912ec3ff8159e3efa27aeb91a14968ffe1d4603b5c1ef60fb2072503bbd1f7c8f5e07dd03a1c0fc005d404e3029297558218e1d71a15d85b1621bd07cb2bf1026e68d5a06bf81c0036143ae50abea346d0d1c86410643019a875d80f2b568c21444086c3aef46af836480980a8a8049b81e291324b65545dba4ae86b7837bc6caab6265abca2dc06c9244701abe078a46b7b65585252296daabc165975b08dde46ad01b101b1e0dbe037b0130117c685b6733d059650c704dcd1ab40d7f1d578eb295abca2dc036522f8d17c48d630371227a8795aeb140ea2ab55133ab105896b81659347e1a615d5d82f89098085c403652695c54d410050b2c9a3f168c2698517c4883b02d082e2812ac897f4bfc0d8a8a6ca4b5c28fe533e14948a4b431d029ac204887004381235681abe0d8f06af01bc045900f2b4260225fd51500511116101e290f3c8a06051b05fdc14be8cf2432201950751a85760de094d99106a3908525a3ff82e903a2203ef01c801cfc0ecf07ab03dcc1f5407da0775ae9c10c740a6a123fa1c010e048d5a06af8363c1abc06f010caa15d815ee3a3d1d3d0a4b42713a6d8a5a352d8200a16591ffc3a50074f22bdc4616226f1d19235681afe398b096b830cd1864a27346dfa1b850dc486ae03580358c1b1406be03650238d0980883e05b789569d26a15d82800888a14948fff5d23231d814a40a57052da24890de8e90c2800e8f61b1e8d9346ad01ac00e000dfe3bb70a4a47ff0130112fead5e145408b081e4e879c569a0a804789410051b1e0dbe112ca130112fe8a9b454d2378d0840085627c504c044bfa12996a2c36f946cc1b8208028a4b42cb230d918fe39fc4499024cc1d6c0ec703b301da80b480ea644e3012f91b1e86c846c92364d1ab406ae06af81ac00e0006f406f7837f817c68be25cffa2f180c548c6f05798c32861b22f290c60e6de08028a4b42cb2e6d91c56073403d083dac0f7007bc040d81040168e077044e339e2861b215291b7c86e04370a35681abe06b00380037bc1bfc8a2a4b168dbe46dfa1b810dc286e246ad01ab81abe06b006b1835d81afe0d8e036b01c001b140db606f781af81bfc06ca05f124d69098089565ce1a2bdc25ae08e344f10c33861b2e6e00c548c6f063985f59185c84ee04ef827fd30b0233a0bfc0af318670a4b42cb230d973348bb302ed038f81cf605a20775217b9138c06f646f7237bd1ab406ae06af81ab01b140d9203700130115e60401454d22a6d453092da14968596461b2e61d17d40beb06270313c1c8e074205a3018841ddc89c61909a4db896bb40183a422bddba7c626827f4292d7302871c073b03b9d138cb58a080288e64525ae5dd089c0450023e011e00e5489c6424d39740579b5158579a2938525a38981dbc89c610c702bcd42d4292d1ffc04b81bc18e56d1c4c0e63075b01e841ea60f5647ad83d7918fe0f4645d302b3c149689c75ac50a4a4525a3ff81ffeb922431d029a814d636311c9d01f780e400e7e07b983ea80fb40e9e47df2283c48fe8f86438021c091ab40d5f06af01bc069d6393b42b20c9b01ffcdfd215e682e614968c7f07bd83ec81c94075147dd03a1c0fc0193907c52bea0159e14d916d683e595f882fe40d89855f51a36864103e8219597bac29291ffc38e6076b83dec1f640e4a07df21d451f740e8703f0064e41f14b90845290295c282097f706a32352d0c820c8e0653032c85eea1f4225f038f145c7842093bc08dde43782378d0c880d5a06af8358c195e0d1e035201ad80d820d620a6c8b99845aa0f9657e223358a6c8b9980fa08fff56c583e595f88058817f206c4d7344b6b474b4239914948a4b461b23ff81ffeb8bc457f816040e380e76076383dac1f4e0faa47d783a69141e388e03e021e45174c0af3030005bb14cbe8dfa46fda11441ab406ae03560374c0ad88a7e07c721f3115de08db57f221590138ea13a080288e6452523ff87142882702270227c08a00e7e420601c99141e388e0735a396d174c0af30300097552dd88dfb4357036281ba6095342a0856e87ff03ffd6f3238765c4d8c9b074f429290b2c8c365c488e229176605da03a72283c711ce09e1ffe875045778f9f8525227380a22387e64c9387d1c4003ffd710a269b0e950fff5c40a2bbc1eccd4561d26d4561ffeb1901d15049c678f0a4b45d30271c1d76074a43d8038b97bd43ff870d80e9e474503a4c0ea0074e1c36a2e983a54d4543a5429291ffc0a0f1c182294814ae1410533a8abac3b9417f706a32351d0d488d4a4320832180c880c8b06530334c48068ce7066f81a4819a408db446d22e3c09c80451045d0d6e81f36383c1c218e1141f0c8e2e6f170ffe1c1f07ce8200a16591264093612ea8eae85678995d179c292d0b2c8c3645f502fac17dc264e479da18610a600dfa4c4c89ff82cb230d91ffc32631bd20e08d176605da03ed23c990f848ba60567a66387ff0dfa00fbc0ecf07b983c9d1f0cb7f745c78d3ad1bbc8ddf4378237891ab406ae06af81ac01b4e06d0036081b301b4c098604732292d1ffc060003e72deb03bd2097a425e23c49126e0957026f0a2b035782d3809b10ffe02b201598466a3e4a1ffc37eb42b2015985f620f9257f2055f51a368641032b0bdd43e745bb128002d6c64d70596461b2df690b500b5205f502fac168c062103e22d87c185e8acf05d332138200a292914968596461b2b9986f4a8ba6132b88bcd12640933024d024d81d5ca5d544e3818002dd8845106fd237ed0dfc88db46ad01ab81abe0654436b01c000da80def0322013c917c48cf20288014c0145e0a5f587b018a91d568c6f051b027f83ac43329199c86410645819000cac0caa5eeb0ebb6f17040147ff01048104c0e3e03902391c1c5c8ba61b1102b3d149c15d86f2c8af31c5d3791057983ff81f0c87c46f210af30f8537886f1d378b0e95378c4579b78b99b1874a8525a1ec0138ebd2615e63aee1496853644ff262646d9c10050b2c8ffe02340d3646ec489320499824d80e140e52075b03b1c0ecc0ecf43b50207c1d5c8ed75b1883aed14948af705d30d871140e07584525a24a8138e35bf1aed0d7d9b07c292d0b2c8c3647ff0da1d6ea485a806270313c1c8e074203ef231fc0f888af705d335259a8a2292d18fedd2211cc8c36450d814381c4c0e6307a9b47e9b9fa2b3c0f6007c007a302bd80f840e6b071728b69b7c04be048a2373a43d0b6b7847322929186cb72c45d302bdc6c388a071b558cfed1436050e07130398da3ec2bd81496b70703e0024a86e4022b203c3239ac1c5c1a3f093f911c85cf0a2dd1bbc8ddf43782378d1ab406ae06af8358c0d6c06bc03620369c1aee06c106b10db286d8636d04449a238965740446044588cf84732292d186c8a1b028701e311254053646d9a36d91ab40d5f06ef01bf8516e5bb211cc8a4b461b213386dcc88fe050d814381cc607a107a9824a8138e053646d9a35681bbc28b746ad245102cb2dad1174c0b9705cf0dadc0b548dde4378235681abe06b6035e01b101b4e06c103e00db0c15ec36ca096b81005149689c704712224d109e451a080288e64525a21a810d63622049508928200a23991496844e044f0227c08180e5b44a9824a813ce8c2b11bf0734078dad8b4525c292d6d6087341b168f1b85252da916c388a071a8b2292d0e380e7603c8a1e691254da7e6a961e466c38878e4735838b80f80a32208028596457b8da351ab406bc06fd030c91866860e05ff816a91bc68d6306b10238911c688cb3ae3059646ef0d00418648c33430728cb852523ff81ef60fb2072503cad1f7c8f5e07dd03a1c0fc0361c47c52296c140e36730f3d0a4b45358764896bcd3a08414292d125409c70567868fc2500127f1b1e215405f8836640abea15d869d010822a9d0d1b43208d9442104111c03c52d9550d6c8d6f46ad0357c0d580d7f06bd815e995d4112911268436022096db8200a23991bbc86f046f1a35681abe0d63035b01af00d820d6202252224d217204360220820ad2db60876169c078a84732292d67d08f964841276403b488dde4290035684a7823fe14968ffe0767a31fc76bc24a9b15c1af0471c10050b2c853a029e0206c168e907214968ffe04e387da8525a3ff8138e1c8214968ffe04e387de8200a16596a28b5b54499024d80e14081a075723b5d1d768ba6057bb5d48525a30d96bf48d7f436021b091ab406ae06b181af01b660dfa06bb8381c0a6c8c324619a18a909e00c1b046788df84732292d11fe8a2e6bd90a4b44650d7b50dac8d5a035e036cc1bf435d611bf08ca09fd08e6461b223fd115e09e346d3a1b511ab406ae06bb01c001af40dfb046fa30c9186688cf42ff17e18525a28bc0bfc28c01867053642780c338525a24a8138e0acf6b7708e6448d82468112688e24ba60d6f8473223fd1afe8d5a06b301ad80880112a1496941745171b0485558a9b8525a14c048c088af4aed35b64b0f22f00f318750909848ba608b46eda11cc8a4b5acc238ac0e6807a107b583ded1e3687b045d302bdc125409c705678962d1b7c86e04370a35681abe06b006bf835bc0d7c08934471a2389091842d66aa40fb2072503cad1ebc0fba074381f801f148a4b44950271c159e127f0d1f84a000af40472452523ffd69d01082088e0cfac67d08be343c522edc0fa0954e02c40b1d45a82355702ca2b5491a36868e468fa19100c820c860647033dc0d3c0cba066d0341c1a8c0d530340033cc6abe8526051d028ec3de823be1494861a452fa76fd0a2808870ac3a5a3c61fc29291ffe8c7605290295d1244292d18fe354a43c8a1f01174c0af7022d265f84732d50d11f60e3e0723838b9174cd45a11cc8c365a9ca286c0a1c0e6307a983d6c1e8c8ba668ff352b03c721f100f840e6b1190aa2dd0de08d5f036084b5c15ecd3a21bbc070044bb0ba6057b8d4986a2c87426a4b0acf66d90401447321659186c8bea0795230cd1bf48dff46ad0358c0d580d7f06bf04b5da6ec2b3d9fdc2b3d179c3ff80fbc0720073f03b3c1eac0f7307d501f681e4e8fbe47c322bdc69f0840144732292d14d6247f438021c091c0e8d5a06af8358c0d780d5e036134dd9a7a85ee169d0d3ae14968a620533014d025ae99d9146001b0969d6190144bb059645cd817442d54100511cc8dde43782378d1ab40d5f06b181af00d820d6204712238d115e08b226eb0a4a42cb23ff8139c0a0b028881270692a8b8f0ef0225e90c881dca4657819a019ac0a521a5d01f780e400e7e076783d581ee60faa03ed03ef91f0c8af705cd81744c4e4d2dd1dae8ba61d770a4b5a4d01f000f8807c207a301ec01cd60f8a47170a2dd1bbc86f046ad0357c0d6c06c1096b8d275099c09be02610262d086c044a42b234198239229295ef01e1a174c0f7b07d9039281ebccd5614968ffe1a4321c701cec0ec707b583e9c1f548faf07d9231fc0f808acf04e3ad6187ff0d1d91cc60eb603d083d5946ac3d7a15ee0acf0525a24a8138e2270029b28a8d30c036ce1ffc3470073f03b3c1ee623211f7d05965a33a2d38169e0e3e07dd21f09159e0af766d904014525a165968883423440f816981dae8c7f16bd8cf1c1d768af705678271c689a344a45f7830cd1bf48dfe46ad01ac01b7406e105490a9a8be30ce6032243afa502c97ee032206b9012f4b3f13a8504014525a16590a740a7603de03ded18fe34240525a30d90f608af702a5236f90dc086e146ad0357c0d60070006f7837f81866b4260785a26f817c68be2431818708be30c9983cc42b3c3d84d05d0ac834181a0f02b3c7c54d071159e39ae678e0acf07170a68571842b3c3e24292d0b2c8c365a0022fa817d60e4703a102d180c4207e0463f830b91bf686fe43570357c0de80def04e388da017942f8e15ee89c21496b3fa4743a31fc1cd6b3f414970a4b59f9a392918fe0a4b47172271d181ccfb19ef4cec4525c29290cd00cd606790b9b052fc4be01ffeb3e345650292d1254128016d688c0c7cb4292d1ffe8f8a463f88c5d4654292d6768ad7b19e38271c14968b2b449504a005b5a230319d823e590aec3398163a855f535c8097a468f275090c8805ac502d0a4a4529050413b940d4643522352935c8097a43208191019161d4246698338819be0cd20cb1289384e54292d1f148c7f53410c7f46070a4a59b9a144409382d7b097c0292d4606092a16d683e596730079e4d1f849fc44de0be345f124470176e10d743c524c554b1c9a6a1494861a4be30ce2519948ccb4ee521904190c051c0667835180cd404c215b80c3f8200229291656a8d0425d26b90095c1d42420522d5c087009924669a19a919ac864106430191019bc067803390659852fc292d25f023030783224a866b296d624fe6dee14968596461b22ecc0bb40e7b07dd231fc66c417ba15e61d460dec8def46ad0357c1afe12d737770a4b453586f04812421dd2d2496b827ae157f41190b8f05cf82e986674857605498cd350af43a7e0af4072603a801d3821048dde43782378d1d2e8d5a06af8358c0d6c06c106b10cad464d02d5251ed87468525acc450be4074203f021d41159e09c70525acc7012540f9f47ffa2bb85ac80f3b4ba0a1af11af68d5a06af835fc1ade3268144e01e090f949de04565019116a941ab11abc8d5a06af81af00d8212d707ffa5d041f3eb2761e77040144732cc25089c089e073d81c992dea420a0b2c8c36596b22ecc0bb40bb607db83ee90e9c8a4b44950cbe10d588d5a035e03ffd2e82cba608028a4b45678271c125432eb46bfa35680d6c06bc0449a4f49109e238a1ffeb2e6079bab59115dc3e6e14948a4b430d227ac65749a3f06bd235ed0be086ae06af8299c5f100d6f03c02ca8822542cad0c34908246ef21bc11bc68d5a06af8358c0d6c06bc03608358865728be605f383a7d1f7e8c26496b8cae81a7c86a1479d2190419160640066722058d4888e689eb81d456564856407ffaca9015943a5a14948a4b430d2ca941d2c8acf04e386c2864d0044a43a3210d8652cca8615960a4b44e3a2d5821b0144409381de044bd25fb90c881dca45f9019a019ac06a4483f28d056b22332919968666466721904190c0644064581a401a8c0d5306a7034780d420b2b430d23ffd64f805a045f98c210184c8b27430313be830d23ffd611a8c0f02c506af461342bb96b242b3c5b5a20ce12ca02f8d17c48f6245db82f2c923c2bbc3e7437e91ab40dde41190a4b427030eb8bf20c3696b61414897c32618d70888018cd4292d64aa8e26073183ad80f420f5307ad83d7918fe0f4645d3311d8525a1659186cb22e45a702d3c176605da0314038f81cf60fba463f81f09174c0bde437b237bd1be48d5a06af8358c0d580d7f0370035c8159e323057ad210050aec1b0a0449a112915348a9b420f213383e422bcca424292d0b2c8c365901216a016a40bea05f5831381c8e074205a3018840fc08c7f03e222e98159e321442bb06b844400319a03c12b53c5eb41f2a0c2c8dfa46fda1bf91ab406ae06af81ab01afe06f406b7837bc17c69b0a144e0224d0894b0e2179508e64525a30d963d68aff02c101c701cec0ec707b583ec918fe07c045d302b3c63d81ae111000c6681dfca33d17ad0f8e82bb285b8525ac78918fe0ed707bd83a1c1c940f8a57d431058200211c91656859658d4a2e3c635c8ba605cf817301dae0f7b0743839280b548dde43782378d1ab40d5f06b181ad80d820d6218da08f6435c2097a425e224f8093c05a044af810290c808c87432081910194c0caf046da2369114c09d30477a24492f54c6c41f2c8acb635f055017e2311c916a8f9687ffa1ec01c5c0ebb0735af798200a16596222b1764499012681d76b1910d70888006334075457ad03af9087cb59e14948b2b42888127035c825ea58c7825e9625e750a1ffe8aef0ec1047245252a46951d20a370477a229862f404ba46652332d0ccc8cce4320832180c880c8b066f0338c19e40caa331709ee04f9027593308235a0802b1704413038b9159e0af34d89040144732c58d0828044e0228011e01cd694d218b222b2d093410f96bfcbd687374c51162bc0f6357ad2c4b47ffc29291ffe85500dce83bdd0a22049c18aaa2bbc7b342cad47b21ae1110006ba04bd49b1944bd216b05cd88ccf4334219040c880ca606438883540b4c47c6280af7a4565adad852522cad6258b12e11ec86b8444002f5a077d2c4950a22049c0d74027ac4bd4897a42d0216b1894415d987642b2988e43ffd0f7c8aca188e2f5a940b2b9b10c8819a208e48a4a4595a3ccd1df4af6551a13114188c22bcd87643ffd61d08b0702c2311287ffaa5cd15942d4f0f7d05640567a97382c730fd876b83dec1d0e0e4a620b0d4643522352d0c820644064703298190e99ae1f148acf0a6c8b6b45f88267c1f2d0fff42bc2fe087ffac3306158059442bb02bbc0ec0c3ce186c8d9f038028ad83e82c35014968f7e47b303bed159e9962159ea16e3614044a5871089387ffab4dd0aec057805778c3743e84100511cc8877043d0441c415cc35025f00760186ba2b3c1ecc8a4e0f600e2e0735af7a8525a2e980f600e2e073583aec138ebdea159e9c72080084724525218691a368d1e4320819100c800656065d0331819b40d07069d035181aa606540333023bd187e851e0cca81029114e049e046b261a40974845e024405a30259429290a22049c184fa190419940cd30677874e109748a5f45dd852a0cdd411c91494861a432001958198c0cde03480351811de8c3f428f05f0d3b9425e914820665435c812ca1494861a47ffa2c9d160e0c3f42f30304c0a3831ba1494861a47ffa16380b140c3f4513017e80bb8317e17e613b217e6275e0b08448616568ffe02aa250d4553415810ac4b06c45bd831a80b408c2742d60614830d23ffd187ea89b458381a39190c0cf6034001551154c85dc0a7d0fff42ca2346d0c82745228364d6a08e4861a47ffa2c58a1642cad0c348fff57f1030a916ec05a045ab8c130187e8b073251061a431b01818332a09ca0c4a885e8595a18691ffe8b07181f2315c0bb81e5c1855303608010400430d23ffd184eab53462b82c1c570a882e04190aaa8595a67ad5aa48d1b4347219100c820c8603250327c19ee0d0e0689835180cb4068006a7015a06018301b030a2309d0b581a560b4104004595a18691ffe8c0b06070bfd0187e85a0461522c1c0bb80b5a0555220b95c2c29291656861a47ffabff446c28c0b0607030fd0b408b07051314348595a1a405982bfe2080088a6023626b64108c217a0d0c056825130b07062b85528595a186918160c0e061fa17e02d04bb650d2086924693a19040c880c8e0653032bc0c8cbdd6194cac490ca90b2b5275861a91ecaf7397e5053691960b87c3536157d563a856141a36868e468f21904190c0644066303518193c0661067b01a000ca82fbe11b70a4b461b227a913c686020e9884e687ffa2b287cb429291ffc0e9e45090fbe852522cad45e425b156b4abba830a416590b9c05d20b55061a47ffa2ca9271e16521ffc056402b30ad707c942a69437a06e246b1af9c916aaf8a85cf82f6c0bd80bda02e61d40881221c010e048d5a06af8363c0de08b220d94b57a1ffe8e8642bc0e4b8653232a919569c8e43208322c191c0690066701a8845e4bb6a0c348c5e0317055285650f9287ff0f868200a36281b36099a44cba20ec255435fd0d8286c246ad0357c1ac606f603781d8187ffa9a6d7a4c28d8147423f411df0fff4577aac891792f578595a25e90978893e48c70472469f21a890c820c8e03200195819562f5911b505110d74012704bd485a0425d228dc13dc28e902d608d74477c66ed33e411784ba423be1656861a4d6488f640c288c2a45f982fc80b408b7f060506ac061fc3018094c2dca14948a4b5780abcf01f148c7f167481ef933762b5c179ea296d670cbbcd733c292914968fff4308018f014242f1408120bc81171e24b056a4037790f7c8d5a0cdd8369c56b8157d4d4d834794cf40c2a432201e3958d68bef032a2ceb944f01ef933762b5c0abea34794cf4064403c72b1ad0ca81c915a9d0a4a438021c091ab40d5f06c7835780de024b00260225fd286e22c8145408b080ef8878e43c32a804799429291dc48a0f17798bbc90d2086924693a19040c880c8e0653032bc0c8ca6a255d63dfa5dda856414ff82b385cce1efa5d8ea2f2176c8f7e826e0bb980b408b7f35a904004595a1869165c05f802d702d88187e995e44bba1818080412ca5c0612f21656861a526f830a90c288c0e0605816810bf00c3f46a321a911a968641032203238194c0c8755930a4b47c5231fc5d6a86404643a19040c880ca6068d832bc11b6847247ffa3df9412408ef44831d70973381ef95d50a8b745cb837790de0a3b706ad0357c0d6c06c1513905e436d10a4a517d8ba7909b809ba03c321df14de205e40dcba6c587bf2a16d5d28077c421f017905afe9d37056982a7d19ec10015d0808db446d2ab2153f02092023001029114e041a0229020cc4c90294913129880852523299194e8654465521904190c064406458333c0d0c0688033501a3019e40d1e0667015a04a000a5f4eeea2cad5cd81e470b410b2b45ad88ba5532812ea5a82ab223376b1ba0ac82e3255ae02b3d71b410050b2cae3d0260225fd27442e5246ad01ab01b1c28a81161020ad12de842005c7054c8525a1af01ba406ec0471a4b5d124e04920360a96351abe06e8296f045a171e88b210d588d5e46ad0357c0d7806c15c6f0d8f46c9a35680d600d7f035f04b5c471c1ec01d742c6e5c610acb5c630acf056707be9710874a837824f54badc363d1b248d9346ad0357c0d600dde0380037bc1bfc12bc0cd40bde856704be170ec1a4153fa1a4a1d740ebb03df2b79846621a9b163a8b801171e0b2b430d2b81827f68f7e46152185133d68c0b06070346d0b40864102fc186884bd212f152ee8b2b46152a5e430a455f51a36868e468f21904190c0644034301a201a8c0d370595a186952f0ad6907712a74c187e856807bf2302c34aa0c2755a9a2fcc2d0412d89ad4292d14d40c7f081222f6c0e00870246ad0357c1b1e0d5e037803e290f7ca3310d4d8b1d42afa8d1e468fa1910191c0cf3052523ae85ad20ee24daf250dc26b4a2c8145401df14584078e43c3214442cb83cca4b6a857a1067010d817c68bb7154f0fff56d683d8915940b070abea1a39190c064c034001549154c85de10e70a4b44e3ad9a823923ffd11dea447032b219041a2e0d1b359f0a4a4605828ec4a281852181630fe1ffe8b26457322c291cccb65c525c130145844d6a5b168a630533829ac20489b0403812381d1abe0d6306af01b0944e48bed172c2f3c563c44703c5440910e00870246ad0357c1abc86561ffe8f5e42bc07488525a13840bc81d3739e90640464525fdd0c820c8b0665033883a70867032cd0dbf43570372c1ba606fa0c968aae86df26180a3b415e8a42429290a10a5fe0bc804cc4d949b39924628d0917924f88579a85b857b285b8671a321869fc13013e7a25fe14bc99d60c82065606a3232e836b236b91ab406ae06c78356ca02c32bc1a3c06a4560705e4532b0a4b428b0251c367809ea43011b5d85672d4684dd0ea79250a4b084b585aa82392195823ea5ffa1ffe8656465921904191c0d1b06a5850402ca468f86ff4111847fc3ffd16549b134cf50a4a42830141078b4100514968dde46efa1bc11bc69b3f46ad01ab81abe0d63035b0363c1b660d6a03608358812fe9b0a0447a14d9085009ae53e113734f808863808948d6e46b7a35c9495c86ae06af8358c1b140d9206f9050dd341c35991ace8d5a035701ab01bbc06c845910a4b567da12503502137346ad01ab00894acee45912cf846ad086f49b9c100511cc86ac06bf83778105688ff444508b210890a58e1b250d8f4a128d92828b0251d21a42e9d44f419580c880d1e46490f87165c23d181d760a4a566003ae81ebe074a473581c580f4407c107bf839a80f7c87b00717014180a080a0f119881e391e64974807712ad351efc957d468da19040d0c068802b40692155cc66606ef42ddc2d04a3287ffc10011656861a459d81678187c0e3a596b0e6a07bf81f0565a4ad7420541c580f7c87a2163c21d291e8c0f5f07ffa3ae81cd6077c475d81ec01c5c0aca052523ffd46622b5c0ac285d201dc48f7e4abea1620529e0d1b43472347d0c820c86064701958197406860344035180cb4066a069b8353819e60568154503cc95904078644db856304c8076fe12cc097f46c7a35680d580d7f06cb0367c1bbc1b0a55070eba58e70a4a44dd04ba86652b12433341d291ebe0fff456506c4c535c55f61abe06f0516f0a4a430d23ffd58ae8c3b039083efd1d3e863c050906ca11a7c86a04351219040c880c8e032b0347819566c2e14948fff475d03d7c1f14874a438b01f041efe077c431e0284836261a9b588906410322019581a8c0d1e466b0400430d23ffd2afa8d1b4347234790c820c860322019400cac067c068383518193c0cf60340034dc0ca81ac2046daab205702195e4201010e0106c1b2e0d9a02aa9160e0c3f55a9a302818d40a8f158d0a4a42fe214515bf418691ffe8c3f42c51d3d83d101c5858261d2a17e60bf24aad04004239229291ffe8f7f15ff2225c08980e77073f83a190e6c863c0509011b1194c86544320819101a8c0d1e51350f5f052523ffd1d740f8a47c381f040ef887be431e0284846621a9b15f703b8956b8561608008a4a4595a18691ffe84b815b6855f51a36868e468f2347d0c820c860322032380cac0cba06630333c19b40cde06a30354c193c066a0671833d80d000d3706a70195019e62bb64527814a8136e04c215df220b8083004c845dd817780b40a556061fa1798ee3c10010814842204230667108d888a615c0ab858200211c91494aba142888297d574a040a421102118328e046c4453023bd3b6c85de05f90c5f8200220bc127e198608d904004239229290c348fff55c08ae150804082f0417020c80830046c4555226391324a33a0583813090a4c08ef55a9a30fd110e0bcf026a211781814258e0800840a4caf0211823642eec0bbc255656a70472430d230a90c2885fc461b81778099088720477a115808d888be022f060c8525217780a28131a14948fff43202321d0c820644068d834f8195e06a405952165156ba13eb47dfa2848d9448cb07c7c1901190e864103220346c195e06a4466b0a4a428319d18595a1851184e9b2802d605fc84c98bde91908ad29560a1c020b2cab0d158aa16845666894a02f1012f91b1e8d9246c9a35681abe06b006bf837a81bde0dfe0d8502f79185c903e060d8bd68525a30d956088d5a06bb037781bd4097f46c92364d1abe06b006f7837f8185cab02060d818a92ae48a3f0d75262d511160446119d0ca6432a219040c880d46068f289b82cb225fd1b1e8d9346ad01ac01bbc0dfe55d90a4b461b2180017f6062a460d8148435ce8d5a06c7897f91a40fff8525a1659186c8c335577830b9097c8c1b030701b210c5485aa4357028bc0bc006f2070502dc915a652a60b2c86000253053c46174ab50525429291ffe8eba07af81d290e2c07a207c381f041efe0e6a02488a2a50aec0f7e544f01ef90b100aca11988aabc558c8a52052b8296c14bc14104bfb835191a968641064703298196408da54ba88db87ffaa53c0b28a9f8068da3cc90c8206860344015a055722a5546ad2a9882cb225ac0b54aa1246fd237f91ab406b003560364d461c16591ffeaa5546ad01ab054da294f02ca28cb01a368641034301a200ad02a8a07992aa614584096b0260216a91b2694b454250a4b42cb230d912fe8d934358037f8542405aa43070936d0c000bfb0e989ae78200229290a0804610573a11b10848a95a08e488e642cb2a2a11b2686b006ff0a848541805aa481f02f4c130c1d7344d9aa8100a34091b022083cc911fe94e147b50400452523ffd18ec0a52052b8296c14bc14104bfb835191a8e86410643032981a360cbb116024f1d117c1587423621108105e102a14948fff46c781bd81bf4097f44ab8a8e518ec0a520a08235191a8e86a44320832180c880d1b065d834481a1c22c042b404f1d541808be0ac3a221c3c34292916568596430d23ffd529e0594468da1a390c820c86066f033980d0c068806a3035380ad02a0c03c32a8480b548b7305c5025ac0b408bde479922edc0a080461051b013f109f4846c43050139109d019bd187f0b2b45ab02ff80b408c2e43021a5582cb2259809680f3242d52118417fc23f50ae90a4b44b3028fc4d941445285428d8bfbc1901190e864103220346c195e06a4465d0a4a42820118446d429290c348a5f54e99d3984db878a8200a23991056883b0447a246c4474a7754ed4100116568bf2062fa5f4917741dda44178168116ec040a442304fc8525a3ffd18fea65a1ffe94ee09eb85f814cb410c10804217e25b01c0a14948fff462b031dc53448b0714e321440144c051403c721df1128e6d761ffea9b354da0673816548d1b434721904190c068603440353852f08b2b4a1a016810ad01a561efd29981fff074a47ffaa6901654a32c068da34790c820644032b0195011b688da54ba8f7e848908da82bb0a2a4ce04a2783df415d9461429291ffea97303a52a6690c78a5e21ffea99342bb0a30836ee3e2a49282f8e133e130a1ffea98c432b219041a36059442c40f7e94c3219041a36231907bf267ac3df41a401a8c23854322019980d4029774595a8bc8329ca5b7430a212f116c4918a46423e2a1f148af6516d040054af04728200211c914948fff549383df915de293614ae2294814ae14104bfb835191a968641064703298196408da446da82483be423be080084724d898a53c11b488db50490118008148452020d023bd4c90a4fa1ffe8ca6432a219040c88065646a3040042392236911b6a09202300102908a4041a0477a98700cac8cae43208321819940cc7025d261a4259410014cea1b131496a1904194c08da446da118133543ffd0cac0d460d61219510c888d421ffe8f7e45778118411b48ca6432a219040c88065606a30347828208d2208008a4a545ca77282fee290443208329819c40cef14782297d114e141042052351d095c0c86025d266bd19ce09d245e104004525233981a8c141012f52297d0cf08cf246430191019c6065414782229c11a4040a4257012e913a413ea080088d6445f81029093c04ba427c09d6820022cad0cac8cae4657a1904190c064406530332819c40ce706438337c51a099660ea1274e10b780b76024f01029117e08d644e909f78595a25e90978a205449f28b285ff85aa856507be917da2e485252283c140e074a51c20f32916104c0823428b6860d89fe8525a37e90dfc8d5a06af835fc1b6c674a3b9417f7440b13e40b2d05965178a2e78172e62720c8c895e06470349c2d048ff4617c772c3154239914968530327113df5145040142cb225fd098084b404b39412944f28968619a30c90b8c50e6159c24a14a3f0ace45ab1410030d23ffd16549a190b2928890200a4aec29be17e045ef237e950aa8d5a03800618d129c18441057040142cb230d950e0285e46ad037782fc08dfb46ff21ab80d600d8a06e981bd01b2604c05164016d81794895645fd818c8107c042015bf0a4b461b26060178e0c324bf0237790de08d5a06af8363c1b6606c10381013010c548993031c250186fd0a16117f630ce4dd6a13a11cca849186d059646c78379cbfd4165925ca85aa46ff22e280d600d9312ff08e6461b2a0b5506026594287028781896040142cb23d194eaa206145f1237791bbe8d5a0357036f81bf40dae037e02a6d15348c3242a10171010568856021526c6861b2314c4e389ce608028c3653f589fa00b2c8c365407a312c1dbca81444e709c511bbc8ddf537f035680d5c0d8f037b037ac12fe8be245c50bd6866f819c8bf449e840f188600116426184619c9c70456423070f3582f8d17c4984d46fd237ed0dfc8dfe46ad01ab81abe06b006bf81c001ace0d8a036a035bc1b261b0a0c29811294fe8a2c84d070401476d29fb9083c083b045b997482cb2110141c26af208028c3653eca314c4e380791532fa1800116e0c334415a37e91bfc8d5a0358037780dc2138d0f8127d647ad08bcc7c3c9f4d0e2222f30e2d0a4a53e7226e80ef422f30ef927cb428508bcc3d149f211ea422f30f8327c5475988bcc75d41659186ca7b213d9a27384d888c4613aa89ec11e8c8be346ef235681b7c0de7054da521016d62f2a4f429ec20e6022f31cd50a4a47ffa9d5417c68be245db82f2c25ca8dfa46ad085941ebe232113ce212443a54377945648d5a03c6237e8b76429291ffe92e546fd21bf91ab40d5f06bf81c0042ca0d6f07a303dfc0ef8a321118386c282148074a43df2112911268786450782b28086c044113b7856144d2a0fff53bc05b6d0c820d1b134d957d85252294814ae141044c92351d3c408c8604b917ff832021909190e86410643019100c9c0cb306698338819d40cef033d033fc0d140d1b069b01a9819760cdb0342034ec0d540caf0352050413a9c79ad417c3d1a1ffe8be345f124b951bf486fe46ad0357c1afe070010b2835bc1e8c077c518386c28214807be42252224d0f0c8aca119aa10d80882168c2e5d08e642cb230d945dc8aff02c101e454cbea33d0300022dc18668dfa46fda1bf91bfc8d5a03570357c0d600dde036e0374c1bde06e110460601117c68b6b0a890a4b461b227384d88871c073b03128138e9b9226e68d5a06fb89c151abe0def05f1a2f8925ca8dfb46ff21ab80d600d8a06c9a68382cb236480dfc097f4619255680b8c307e08028dde4d9fa35680d6c0d8f037b037e812fe8be24c11226bc107611220d6c8d7246ad0358c1bbc0df2211d06ac46b1235681ac606f606fd0378ca9cc10051496859643e028abc419c0be250b2a35681b7c0dfa105ca896515348a9b4619229881bbe8de242e2015080d5c06b00415a36b80df80da6042b010a8139604fe183f109208032659133c08bcc4d228a4b44e388ac8460e1e6b05f1a2f89176e184d46fd21bf91ab40d5f06bf81c001ade10a412a309a0046421b0a07c381d2914948fff424883d7c0f7c877c43c323ae80f440e6a07bf81f040e2c0aca4d350aef1efd044a4449a10d80882109e4669a19041a8c14102db70a4b44e388ac83cd60be345f1261351bf68dfe435701ac01b140d93077121659098093962fe104014473221a810d611222afaa32c068da943868f4100511cc844e4cd30a4a45290295c282097f706a32352d0c820c8e0653032c8d614229c2054100511cc8a4b4228011e0138e84960bdc860006f7a8d70619c2399186c8aff02c081e450c008d06149684e145dd040142cb214e814ec0f1b42a5218000dc294b418670596461b22fa81e549d1e4a598c338239297604c38263b432081958197408ef47ffa3df9117c0b1304438916820022929194c0ceb06778346c47ee88da452fa10084c5ea0921efd047247ffa23bd195c8c8603288231d4c4c8aca33d72620452523ffd295c851405892544830d23ffd14568c5e3ae1040042392292914968b2b430d23ff81ffe8526051d828e847c608ef432b232b9195e8cb24320832180c880c8e06530332819a623f743288321c1a9608da42010106848068c3f4463a12e930d2099f02d023d181c5c0e6b07c328ba40b580b5703be29101138e0b07117a87be92890a4a852522cad0a2217c352f02772812b61de942d605a0852525f180938051104e50297d13ae99830cf10a4a4256028d92e7c1800186694b313cf0400446da6bb046d410011494a5c2432081938194c0cca06778236d09748a5f44e98106822b411c90cac0cde0673023bd08bc1582427226b8449ce89cf09750692035025af8525a24a80af4259408951a9b0ce708bc861543579333e688a14968a6b0531029983614a5080dbc86c18a4f208c8200a15e84b28044a4449a21e84b32885204278222831ca2a6a080288e64415a9635091861de0d6c8d6f46ad0357c0d5882ea0dc08d5f1adf0401496d88e68200a16590a740a76152f0a4b42bd0116811c68d7a46bda1ab81abe0d67036a035bc13c6844a451704408525214500bbc317e11c69daf13c7256a469f21a850d4486410645832380c800cce0655a4018595a30a90c288bef05b102fcc0c08097a4e4703ab9491808db446d21d6108a208ba0e4809e78c4c8da782f225528d85044a8595a18690d200d4649af043e0db804cc8525a299c20489b5f132f069211791de08525a298c2048991f13651afd14950dcb155d047247ffa76fc11de8b26432b219041a2e2c2e0d6c505e282e23fe08e4a35a11b704004595a321c0d24040a425005a092628a4a830d23ffd1a7c86a0525fa19040c880d46068f093a861fc1ad91ae48d5a06b1837780e000df21258141a9167094611ab406b6037b08b5531ce506a1afe0700116aa6df4a0d411c9499e292a14be97f70677a33c90c820644032b01950d6142929136e939e149687004703a35681ac60db3036106c2829b429291ffe8514051382c2ce9fc2cad165c0c0a3be10b2b430d21959195e8cb2432081910191c0d3e03490352c0c288c2a45f924d885850b268525a2f1921342929146c92d21496892a08dd0641034301a200ad02b9e0d44a4dc46470cab90491dfe8525a31fc174e30ba17e60c3f460505a0851388ef852522828141c0f3b4a028f2a869f2932d0c820a27300b0a4a47ffa1a81497e86440248145d851b091f548e806a0498281910a2ec11c914948d3e4350219040c880656067904c1496ec10804ab4506c4bfc297d2fee0cf24a4ca20d82cb22e6925141ad91ae48d5a06b1837c81bbc07000812016590be08be342e1017402d5437790de08de346ad0357c1ac606b603608358916ac292d14c60a6705359d76837b237c91ab40d630356035fc1ae48b5648da292e0c348cca46672190419160d460350830a90c2886060607830fd0bf075a21496a3ff186d0b2b430d230a90c288bf305f901818181e771a0c881a4a165686564657a19040c880d3e0349246785318299c14d61b0411250f3e07b3930586152185117e60c0f0b41095b0b410b7f0b4105fe09e508e64525a30d90a6005200290823fd1afe86c246ad0358c1b4e0e070279217f83154292d0b2c8ffe05a7038f81cf607da47dd231fc138e8f0608e4861a521c8fff8239219581974091611df0472430d23ffd1a3606a605932317c16240b1327850a4b4535831fd1c7c236d08a227aa44008cde08008640066d0102912b4269a0cd48cd64643019101a7e069c3bd50a2f368f04724525218691ffe8b0a0483830fd13168a3b0985045a0525a31fc0c000af602b7237491ba68dd646eba35680d5c06b006b181b441af40dfb0363036ac11be8c2f44a98279d13f6139a0a22297e194c0cca025e28e484bd418f818f418aa1496853644f3227e827341c114744382a0c9c0ca6325d0604185d0472430d277813bd2a3cb432203329199697ee466b01904190c0c5704c92337819c60481359d0472452521a410d2486410322033bc195e4b760c887782090023be0d2086924693a19040c880c8e0653032bc0c8c6b0a10a48f3208780d5a035b044a821e082b8239229290c349de04f1001910187e8caf0679028ecedbc292d0b2c8c3645d9817680c500c5203a7217c1125468fe0b2c86ac46b1235681ac606f606f1816a9173c05e117c7047247ffa32981a360b26446da236908a44fb208e488db4d611b2486ad01ab80d580d7f06b722d5830d218b018b62d9a2864292a08e48a4a430d230fd1616863602420a5f917c840085bf84bc87d901d451ebc0e4a074383ee80fc04a020c820644032b035181a3c8cba080288e64525a2bd80c00045a09ef830cd1bf48dfb46ffa35680d5c0d6306bf8373c0da80dd306bf04b5c11be88ca0465823fd15a4082b45170620c2b7437e90dfc8d5a06af81ab01afe0d6f45ab0472432b01a2046b223be114c8d6e1abe1bfa4560236e120c2c2e1ffe88be40c5083311b70468057b1794871f039ec347e690e1a8c0d1e46910fff434821a490c820644068d81a90165485944239218691ffe8b12058993e68619a2b6d1bf686ae1ba705e405f1a6170db4411c9120e04841325049c336105881f350472430d23ffd282067120d2499ce4322186487ffa50409f9411c91ffe86404643a19040c880d1b065782ca90b2885842935046845e30472430d23ffd15f40afb0b251b2e0d9a1488856704be045f60a4b4495049fc347e141a46ef21bc11ab40d5f035b01b0516ac2bdc44de89ae0ad02b9a1274131a3cd622b205f128ba8a0d42bdd149c29291ffe863c11792297d2fce1a42320036fa1ac49066459d08da446da21280834102a0bc81b97371312f84527157a16570af62f57220f16570aee1e9522b20f3582f8920fe985a309b0b2b449d825e916ae131a3b2422d5435b235c91ab40d6306ef01c001be4506a0dec8def46ad0357c1bbc0d9245911d2d10570401447326c28282e044a4449a765047fc1ab11abc8d5a06af81bd80e04506a26b49f3d09810401453f8253845282a5e080297300b2d0fff4565016202c94426d36148d7f4360a1b091ab40d5f06b181bd80de00e0720ff2291186d0bc62537198409d905964356235893ade8d5a06b181bd81bf40de305f1230cd453430ca0b2c8c334619289cd0dc08d5f06f782f8917c68b87333d08b213c7040149ad213011296085610570c365142a37790de08d5a06af81bd81bf4070205f122f8d18668c324318129b82cb289651ab40700113c21bf91bfc8d5f0358037bc0dc24d421536934c15350c33461924af044e697ef17c50596454da894854d48990200c10051bbc86f049ac13418200a89651ab40d7f038004b5c44ba8dfe46ffa4c810d600d630370835f898941659186c8c3351280c3282cb236f81bf40a9b454d230cd18648b6e05c585aa85ff817f8975c2cad093817c60e9c2130816ae66c21ffc221707dd838fc0e40073e073f03b380f540f5607b903ea81f660fbe4a0825fdc15e60d4646a5a1904191c0ca606590887c28000ffe0bdc03a7935840f274300030cd1bf48dfe46ad01ac01bbc06e14119219546ad0377910c43ff8280017b8074f256141dd6a1bd0a3b208c9109a1e800f68210e1ef52209428501e98421c1eba16ec05bc13ed0400446da2369114e6bae43f28f5207d3084383ee410010978897a4257012782054334d0cd486410643019000cac0ca7358504004239287a5112c08970226039cc1cfe0e864a0822bcc1a8c86410653011b02f56392e0802a12f50c0039280e480f5e07d903a1c1dac0fbf0a0825fdc1a8c8d47435221904190c0644068d832ec1a240d0e02b4086b90af407d043a8a56141ddea18e10de84dcd1ab40d7f0d85086fd1bde8df246af8358c1b240d7234f30be250dd8be3837827c70d40c3ffd1bbc07000a0d042901f2c878a4565016200b2493c74443822f848b4833817c6859650c481d452b0a0eef50c7086551ab40dde03800823120fe0dbf437121ab81ac60d8a03650130112fe939602db07cf44ab410051b1e0dbe04bfa2a6d15348856283f06ac46b1235681ac60de326e70fff49eb855fc41188a9a4c3ba1f41151408ba22410a4b461b22bcc42c28e36038e039d80ec40fae0311083382fee0be245f1a85951ab406bc06df037e842800a9b4619a3b9d15ae1585074d224a8471c1ab01bbc12e54a2fa08c8200211c942a0843104330219c1c16071103908833828208d4646a3a1904190c0cd3066da0cb861b284351c4c0e63075983d68188c17f710670850c1dbc95850bd5874885f122f8d4212040142cb2363c1b7c0de70260225fd29080a9a42db02e2810ac106a17950852105707280393256143954100511cca11242270114008f808fa023c03a1d15e60c3647ffa2c6c3cd60be245f1a61351bf48dfb46ad01ab81bbc070006e98376828341853056da18c8587c841d1eb40fae07dfa2bcc3cd60be24c26a37e91ab40dde40c304014473250413b9417f706a32351d0d488d4a46a5a1904190c0644064583238194c0cb30669819e819fe0d1b066d81a101a240d0e03490334819640568106c223ec08fc040e072522bcc3cd60be25070184d82db095382cb237e91bfc8d5a0358036e80dc2202d153504004239282c510cc08670388838d80e488af31065a1bd91ab406ac417d0c3645f122f8d17960bb704d3878901c34870c42f502f1c0bc419a70c5506f646f7a35681abe0dde412906b606df0100515368a9a42a1020ad10a4224e11cc8a4b461b2815d40c0209946ef235681b6606f606fd02f8941388af30c26a30cd1436050e075981800400a14da1ebc209309eba08f903783d781dac208b1049a0918370208c82bd208f845f08da9046255fc0ea288da445f07d08a10840187ffa1ab11abc9d6f4d11035681abe0bb7078321bd80e040be249b985068179610a40777a3e590f149de0458b02b28110e0592426a2158912e4055113250af31030a3ffd1bde9e6b46af81bf81864955a030203cb91e96846205898574901b8be2861b21d8818940fb24579880b017c4a037502504018200a11c9186c88ef4240080ad0ec40c4a07d922bcc40580be2501ba37791bc68d5a06b181af01b7c0dfa06b1030cd0c0007914d6103a6915368a9a42a102b5c1056842a08e105964972a37e91bfc8d5a0358036e80dc20a9a49c681710549480782cb423990b2c8c364faf87f4515e61fe1450d81438143c0eb30623080490dec8def46ad0357c1bbc0df7037001bf82ab40c32460fa2e2c54d4292d17c48be345e582edc40048dde46ad036cc1bf405364619a18000f189ac2049507488972a37e91bf68dfe46ad01ab80d6006ac036b01bd01b2606e10ff201e913fe20ede4a1b9e2f82cb27bd00ef484c102f1042380b54878445c382e2809a489fe02560f2e82cb229f80bc274460b2c9e6b05f122f8d309a8dfa46ff235680d600dde06f501c000dc210a405eb2171054d430d91ebc0ed60fbe82f8917c68bcb05db87e283f7a86f046af81c080c548bc605e383e591e0c9ef40d409e4684732292d3f3887004703a35681ac606b606d9836f80d8408ff49b9879193f460f964f7a013041e0c908e03c5213493f3e04ac029b214803cf4165914fc1e2c42e20a978f7a03c190994112a16568596461b23ffd0c54907f0eba817801e0c8f9642d522b2810e413c705b982aa913248b630b411b0a4360a1b091abe0d6303780381c3f021f203c8d107f0eba83c193de83e5a11cc8c36437b237b91bde86f846ad01ab81abe06b006bf81b440e0006d406db823fd0c549b0a0525a7b2c0ea29ac2046da3cad08a20a2f0301014d913cc852009cd08e64525a30d9189606200f8ca7c681dac1f39437b237b91bde86f846ad01ab81abe06b00356035fc1bbc06d806c9036dc11fe943704bfa1301148e1f3d0795a28cc35840536496b87518200a1659129604a6280f0be245f1a2f48176e1f30438027ba81ab41a8126e7040042cb23ffd3e401a810eba816a920fe0f9645ab03c19278e0aca043902aa92e40264a3e008d5a09b9a1bc11abe06c136151f110b2d0a4b42cb264cc3c8c9ee74531029983e068af30f3582f8917c68bd20c26a37e91bfc8d5a0358037780dc205aa45b58a9b8f7fa1bd91ab40d7f36150be245f1a2f2c0bd40bb703c527ba83de69ef407cb27648d8547a9c7ffc100109820f0644d3a41fd110c19d9020526cb83a8c381d1ac606c2361505964f58813043d800f064f6e02f8917c69eca45e901788c8ec2399149686f646f7a1be11ab40d5f0358035fc1b6e08ff4523814d90a2c0f2b4d6101d450af46eee17c4907f45e5817a81bbc878a46ad0269d0d6c044111270af30f3582f89179605ea0c26a37e91ab40dde0380041fc3c7807784779212b0269430d909881de04f51079a115e614000f3582f8918e67a1a278e0872056502aa92c7c667608008b2b42cb230d90e00870246ad0357c0dec0dfa037802f8917c68bcb0637817a817a405aa45ab02da80b409d384617016f01274078a42052221826a4292d0b2c9e684579878f03cd60be245e9061351bf48dfb437f235680d5c0d5f0368837780da806d806db0139830a605aa429b22d5814669dd43a7112af0a6fa4c40d91410013cb6857a03e8277d03a8c2cad095817c6025d2139016b609f645bb05a08f2b03e593772141a4e168dde8595a3ffd278e087204852792c17c68bb704c922b2816b6527608009e144d1f877cc3a8c2dd8d2ac3bbd15e61e420bd58e8b82002236911b684520205211803b94306c18648dfa46fda1bf91ab406ae06af837780de80def0a0d02f8d2a702f2a1ffe93af16550596438021c091ab40d5f037b01bc0254e2f8e0800847242190219c4c7c2cad1a8c86a4432081910199406920ef0212f112f48e1a44ad949f837b237bd1ab40d5f06ef01c000dfc1ddb0fa10fff42ca24c991a369dbf4268932287ffa30380b100b2b430d23ffd0c5805f83a8b04004239234f90d4486410647019000cac0cab0477a236d11b48452283b0c0e0b41061a461fa35190c820d36069f017f0615425e9127604004595a25e90978893a04ad82568ee64321c0ccc069204bd224ecee4c2bcc978c2cad0c348bba062b81681181e309a08008401449b824e813ce840a445b81084415c757c2d0417a84d945efc52542cad3ac016820b1431ba0b408c3f43492191035242cad1a369d581a3d047245252346d1a3e864106470195819e614a511df04724525218691ffe848a028f05f50593455e436a410f8089486b646b9235681ac60dde0380037c8204875d6080288e64525a76483b149d754517037791bc688ff46ad0358c0d6c0d6202252224d0878088a10570d7f499381b050d848d5f06b181bc01c0e75d633b210820ec024b5d1afe86c246ad0358c0dec0e0728350a4b4cec814d921040db346dba35680d600700037c141a8d82044a8841141a897b86f086cb0367cc7ac22c8415c162059341ab11ac48d5a06b181bd81bc6108217c70b2b4665233390c820c8b034801a84365016823ab810021a4e840a4647064684bd212f11274095f08150641032201a400ccc06a002d02753825e42cad1a7c1ab945bf8614823922cad0c348fff457d02bec0fa20fab05932168135a0346e16568ffe331f1b230b2d1a11164d12f9164d061a46a30354c18dc30fe147630fe1ffc664e1b8c86e446ad01ac00dec0e062df505210c5519390d600eef897d8b268200a20e8107613d208028a4b42cb213840a2c1d1a4499012681d8e076603b50741c4cbc1659186c8bea05f709e682cb230d93a2a8bb60db19a43821f1d0f834301a200ad015d20b5485c40a951d0a473b03dac1f5e1be739111cf20e79a1d08e80c36691b368d5a035701c001bdc6f4a39ee8d5a06e501bd80ab09b39481223819153e86b00dc90dc6038004090153e646e399a73ae08028596453b81ef036ec991b4c2f8dca8200a73801336894f0415a1ab11abc8d5a06af837281b8e70ca08028596461b236691b3686ce46ad01ab81abe06ac0380037b81b54082b4d9ca22dc129e102445f509ea8200a104039901cc34e129c2f82cb230d917d40bee06239cc18d9ca5170c8dc292d39781b394531829ace5a437b91bde86ae06af81b501b9606e00e5209e68e4e82799116c1ca24e53235681b0c0dc606ed870dc38648dcb4357036fc54bc36f81b941484456b0ab384732725c11fe94844c2c8d7f86d3a36a91ab40d5f06e301b98e1942399116c0ad6047fa2acd324035fe08a2236e1b4e98990a010ca6465521904191606900667194e8525a6fe839088a6b372f0a4b4e18829f838a81b394d1101bd91bdc8def437c235680d5c0d5f0358035fc1b2c0dcf06ef01c000d740d8a06cd8374c1b240db7029b250dc38ce8ad238c70c364d9ba6e880b0c18aa11cc8a4b461b221f810fe045c047fa291c0a44062a44c381618132e8ade430084aa8200a239914968a63063d840910e0087014381238191c0e8d5a03570357c0d600d6306df037281b0e06ee06af01b900d841c32443f021fc105688ff454ba10051ffe8b1b021502148db4c2a7c2ac470ac377490244380235681b7c521211cc8a4b461b229f8384a1bb23673040144732292d0b2c8a63081221c010e02870247032381d1ab406ae06af81ac01ac60da706e501bd81b5c0d5e036901bc00dc806c205efa2a7c155c85584587015a815ac087e047fa27a913cc882b4254013990b54846604b702e1c280c239914968c36457f8160814fc0aae46e52372d1b9c8d5a03570358c1b2c0d6e06f70367836728a6b36df08e6461b26f6437b41bdb457f816040b040791453f011680af46f4637ae6f4e0af463fa1e54857a379b0a4b453584b5d26506ce60af46f3a20486ce6155c8ada4c8d06e68de09bc282cb230d917d405f605f7029f808b4056e44f32375d1ac636ae20486efa0e048d5f098a93368d9ca37bd1abe131526951b3946f7a357c0dc05212290890bb11c706904d888692837b237b90df08d5a035701ac01afe07000705036dc368e053643152291c3744887f11ff19190dc1a1ab81b2e0d9b360d040142cb214e814ee0f6342f21b498473230d9087c0ace05f1a1bd91bdc8d5a0357035fc1b961b0a457f81608559410f8159c0be346f92358c1ae4112a14968c36436d037b80a6c8c7317bd0df246b18d72883ba68fc1abe06f020ff0aee1efd040142cb214e814ee1562087c099a4db28d9b8567010f811248bdf44cd213584c3c163024742b38087c2aca1b9686ae06b7044a86f721ab81b36043e133512f51b351b3e0e011b3c0d9f0239914968c3646bf81b440e001b0a0315213011b248d5f06db014d90a420a470273023fd116c278e159c043e3237058629530d8f4364235680d5c0d9606cd8261c4cbc37791ab40d8f098106d4435701b202604179015962f8e15960a7e02f2185e823923ffd0b100b160d8293f682c4059482392236d11b48452024408ef8a1c0dee8595a186917cc0be7184f090608ad05aa46ef21bc11ab40d5f037b01c08204817c20dac1406117c23be16568f6f07bb85a08595a17c81f6c16820c808c87432081910195e0fff46530346c35382caa11cc8a4b44930125047fc261c4cd41148477c292d0d6c86b846ad01ac00e000db735a504dc04dd07788239229290978866646672191019160cf206550297d0904236e0b2c8bab42d5261806f341148117e102a1b2c0d9f30df1ae135c906d1036b0272c4ff429291374049c30d30cca46672190419160640032b032a8d61428fc4ff429291ffe851202c2021bc485410013566292a204814da1ab41ada0c821a4216162c9a1394275a08008472446da225c1a7c86a24320832380c80065606558236d32a8236a14948a1202840e8b85f90c3f8525a28b8116c27aa08008a4a465301980199408db425e225dd08346a7608008a4a46a321a911a968641032203238194c066006650321c196408db446d212f112ee841a0caa026e84a344fc02ca43ffd1a7c9a180d41044a4449a4498105688b221bd0e2e45679a8f84712554c86e4100511cc85964435038f81c8e070e422521ad91ade8d5a06af837781b245bba08028dde46f1a35681ac606b606c7835880894889344bfa50602604363d1b2486ca46ad0357c1ac606b406bf836e80e000d6f06db01b882048044a4449a2f8917c69126085210b482cb25d6c2aac05aa481202f8d0b6c0b6b0260262c854dc358c371430381ffe858805458ae6835e01b040e04046e4812018a911940521047fa28b8cecc37791bc68d5a06b1959482c40ae682cb230d9176605da17bf11a322d506b006c984c08200a239910d4070e4225211681ade974c11c70a4b47ff01c701cec0fa707d523ebc1dce8e9a43c8a1f01319e079a4495011680af4175b0b9d08e38356235791ac48d5a06af8358c0dec070206f1907f858392fb8320819101a3c0b2a42ca21610160e0472430d23ffd0cac0d46260f189b0d5906ae1ab70a4b430d230d90c288c2a44bb8182018160bef03a923abd187e8c5605f901d5908b4051604a3827a91b4e86d446ad01ab81afe0700036d04b5c2048062a42908536860585748ced8fff830d23ffd0d2086924320819101a3606a433bd06410322035181a3c0b2a42ca22c1c94242ca92794165214968dde4378235681abe0db3036084b5c29b429291e568a121d1d0472430d23ffd0d2086924320819101a360caf035202ca90b2885840583930787ffa3e290af01d2a1ffe8b0733330aca1fff04004cd82427909848872021c019a133048644025714838cbb0a4a87ff033280d2c04ba425e224f85c9c21cc55544a4c61b416590e00870246ad0357c0dec06f008450be28c22902485b505aa8cba8b2b823921958329e5ffa0bf4317e1ab437ea081488ef4221022ecbff433280d2c186905c9897a82d022e4d0d2086410d2d0a4a42890229814be88d644eb227bc4e54329d190c338e14948c9706698338810e68511026326589098489ca43342191066fc1444263464f029f4292d1ffe8b1b0300030cd1bf686ae036a0374c1bb409ea497502b7d145c2c3e127c1962425d227b84e542cad127c09d742d6097a823922cad1ffe845642c2012041554853e42d802d686154100108e488a7045301029117623be1656988e12f50fff4a5b0f9687ffa38390af01c9208e48a4a430d23ffd27d605840583823bd187e851e045d891685b182d684bd42c1c62fc64c0525428fc0a4408ff4273022d84f3410011656892e324b050805078751822b08db82cb215b115b48b6a022d0c07852522fc8144c317e08008b2b424b012e83a944090a0d435686e541b410d5c1c060b5496f90e05185d0ab10d5f0dd50a4b42f50291817bc8536437c21ac06dbc30d91d56876603b503aed29088acb06df21b811ab40d5f0380037bc20480be245f1a17a88544358c703c35681bbc509e0b2c8c3645d9817680f909484456581b812af02f7e130c26ca1b7c8d5a06ef01c002048509e27448d8f46c9a35680d600d7f035f04b5c9c44381d1ac61b0a11cc8dbe4370a35680d600d7f035f023fd08b0237a1e8c63661ffc18b01f0d05964717039ac0f600ebb03e101f101dc48b9a02e8189c87ff03ea91dce85d40f810bc70c55040142cb2209c08280e7b03a101ca90e5894e5435e235e90d7c8d5a035701ac01bbc186e46c98150426b484b40b5506d1036b0272c27f41b891ac61b2a1ffc0720073f03d581f540eeb42e918a587ff03a2d0e9485d41d3d059647ff01f781d9e0f7303ed03bad1f0c85ce09eb85aa86ad0d8f86c7a356836b43ff80d2c0d3e31250400420c020bc4ed4172861343ff80a7c0bbf154f186905c905a087ffa3b590af01d121ffe87d842bc074c87ffa3de90af03a4a0802883f021009ea832b219610c820c8b066983348c33c3c6909383bda0a22275a0d588d5e46ad0357c0d7806c1096b88e282f5062a84c304d88200a2399089c0450023c143b8c330b2b86a30c3f8261098b84bd216f025d41a90a0841301257894b41b270d5a1bbd12f520490ab345f1a372d0d5c37ba25ea37ea1ab436fa11cc8a4b448b8246829b44a0859541659186c8bfe05fd9079866d21904669c30d918668c324972a2fec18de06f043152357c38141005149685964c0c860891bf48dfb46ff237fd1ab406ae03580358c1b9e0dde035d0374c1b260d7e026024d691714085302d522ff8094c05b80c02060991254238a15a408e642b7253802b6430cd25ca860005ff037791ab406c406c782558260460491bf48dfe46ad01ac00d580dde30010596461b230c925ca8c6f05c3837791bbe8d5a03570363c1bd6100b17ad065611df08e6461b22bfc0b0215b21b2650de19b6135208e48656065d0561c477c2f290b6c13020d5c1b22149486404643a19040c880cef035217b982db09568a0e0def86652332d0c820c86066f0338c1394275e0c8233be187e8a2614bf0c33461922fec183618aa0b2c8c33461924bc517fc070042d5235680b8c0d8f26b505ea05e9096f861fa4be868dc292913b68ce24671a1904190c0d46033c17b982cb253f82d542f2817a42f7a149484ac051b029290a22049c025d233290ccc864103220351819e4141014bf0ffe03ef01c801eac07da0a7705ebc2e92976f25af04014525a30d914d65e8208028a4b461b23ff82f2807de039003d580fb4092a0ba4a31e80c7c062a438021c091c0e8d5a06af8358c0d780d5e036114778200a239914968c7f0bc105dd110d4086b071f0391c125409c70447a1ad91ade8d5a06af83778a6dc239914968c36450d814381ea60f5b04950271c0a6c8db346ad037782a863d1a149696f30a77030c912545daa0d8286c246af8358c0de052e614968596461b25d25176605da05a501890138e175845ef227ac0dec8d5a06fb8c1f86ef24dc11ab44d7e14968596461b25bcc2e968bb302ed03cdd17bc892a06f7a5d051abe35ee1496892a09c2146287ff05d101dd68ba61dc50ffe05d382ea87c34239911c488e344658232808b013d211ff040142cb21af10d7c8d5a035801ab01b26135a4260225a812d6504a08008b2b47ffa2c9d0b100b1602c5052b82e3e85de062fa2649155485b0041b853e8200211c914948b2b430d230fd1a8e86a446a5a32180c880c8e03240336c190e0cdf0349032c811de890a4b70a2eec0b408bce0b7f0297d09a8846a04b10256c0960040a422a0a13852522938146c09ca2df1102417c70d5f0de10bf60b75a1148579411c124f8377a0b2c8c3645f501d4129dc30ce098084a60b55060018670400420522a3812c409a644c50275c115688d20469884e820022cad13248aaa441b82d8c29f4100108e48a4a4595a18691ffe86400647819400cac0cba0663033681a0e06900695834e81a8c0d530b3e21a391a3e8c860647019680cd40680069b8353819e6168c0b50823bd144e090a4b54030fd0b140a3b05e7831b914be8ac6426a22df8084c04f602d02258d08148bbb2c7d0b2b42ef0264915548c5f427502d8c5fbc100114948b2b430d23ffd162c0a3a0ac3a5a3c187e851402ef026491554883705b181029109655d216568bcf0b3f8c6e823922cad0c348fff458381610295013eb061fa23bd179e0c6e4ac3a2b1909a885722b2d0472430d23ffd2afa966d42c402c9d160e05840a54030fd11de8bcf0637215c0ac3c100108e4861a47ffa58cd28de8b1602c504fac11de8c3f4a57017782c7c040a44ad165b8503828d852fc57552b0a164b434021a050d048d0646430191019160c8e033c01a70196e06a8033615928595a2aa90aa8960502ae0317d109c85b00469014f912148cf743220cb68200224e813248cd743362322c191c0cb7068302429106c2aaa080084724525218691ffe95e2451d01498149c0a36051d852a011de8c16061fa2c9d0bbc15f30555215510ab8055e0aeaa584d0804045204190231c121488d6432d23218653c100116568ffe0205257f02c0a0c5f42d8016810a7c85c1467b22e59190c34ba16568d4f43542191019160cf7066b814f916c6264a1656899f04b10263d0b408cd742d80322c0d50317e08008b2b4340a1a091a0c86440645832380cc40cb70354019b012148c5f44c922d8809d4574a08e48a4a430d23ffd2b4408ef42c20289c164e858a061fa17782b8c15d146430345857941068251432780cb4066a0340035381214899245552317d083804ea11570a4a4ad8024290cb48cb6465ba1971190c06440645832380cf0069c066b81a081aa40a5f44c922aa918be850602d90bf7852522cad08d4045204530297d0cf08c860330819a81a9c0992462fa2d8825142cad0c348fff458b0561d164e8b07061fa2f3c18dc84d44563227cc0b80305e1b1e0d62280b0a4a47ffa161029308a270235090a82392292914740a4e0a4c08ef87ffa2c5848b410010858085a08150a4a4256028d827d436f925ce51fe1ffe8594458b157785c914af83570d7a86af8def87ffa2ca927c016520c3495701fff059642d0956e8ab104ef8ab5c30d90c4005e029710b2b47ffa558828200b27468da19041a0e06902ab70b2b46a3a1a91190c0644034201a4828e02b1a0b2c8c324a790c33844708938381244e51abe4c56080288e34471222b8119620ae11cc8c3647ffa54a91436050e07a5a2bbc15dc074847af2292d159e092a029b236d91b6e8d5f035801bf80df012e517c50fff458d8150417fc0c3346fd237ed1ab406ae06e78374c1bb40ad20587856c8a8fa36f928ec0d5a0a6ca53bc1afe14b547ffa38cd15dc392a080288e647ffa53c10822086a04358103808f40e33457782bb81c1e8e4a49da8542825e286fe46af835bc159e11220b2c87004a7e0356808e08dfa0619230cd17fc0ad702d522e2c2a641504152415320b2c87004380a35680d5c0dfa06bb830c9186688cf45ff018382d542b3ca67c52ec7ffc10051bf48dff46ad0358c0d580d7f06bf04b5ca3bc100511cc844e044f0470823109168487045c837b237bd1ab40d5f038001bf8978c3ffd29aa0e9742bc07d087ffa2bbc15dc1d461ffe8738457787268200a16591ffe938d054da2a690a82054202d52171017c486f646f7a35681abe06ac038001bf8105692f1039c22bb8743c381c978c2f585ef422cc9ce415e074b44b5ca3fc1ac06ff437ed0d5c1b52187e94340b4105c80b410472452521869144e05142785060218cf0a4a451d028ec9e3c289c52fc11c91494861a450b0285c52fc24ec2d0449f035642aa9127414fa0a84254e162c23be0c88195210e40a4a4595a18691ffe8a2702c20297d12148a3b0453030fd0bbc0c5f44c922d885fbc2cad0c348baf02ec0562856594148643840a830d2317818b6264a08028dbe4370a35680d6006ac06bf81af827104b7a1b7c86e146ad01ac00e000dfe25e30bce0b410a4a4595a18691ffe8b274583830fd179e0a3b026a2429c18dc8b7f182f13dd09da85178200c42e86ff44ef496f433c852fc2a7d0dec8d5a1b8d0472430d23ffd162413ca0a28219040cac0d4627cd0472430d232981a2e0d3e046d2236d15c6090609c48c278a1ba4dcd1b248d5a06af81c001bde41fe1ffc0d2f0350017283094374c1bb44e6616de16aa0d5c366e26b4940b09810b5e177f05dc02fc0c5f85150c5f854ba2e3810ac2a4a1ffe85881f1708ef465921628191c0d4b187f0dbe4370235681abe070006f7941a854da4e340a8420ae0c82329a08c0102a1abe1b821abe364a17c691c717c5083b28270a4b424a021ec225429f854dc10a0415c16a9129c20ae1494861a47ffa31d818ee30fe0802859644a5012900b5484b61057040149ad2130112d4094b10570af327bf0b2b430d21668166c30fe1dc48ba71f15075242ea0eba8425040a85252235d11b68504118f0b2a49f5859482392236d11b48906048988ef8239218691ffe8b1602c5023bd161430fe173c0b970b55100010570d5e1057058a278f0d62483301ab11abc8d5a06af837e80e044bc60de0938446af81b0496bc1820575410051afe86c146ad0357c0d780d5e25bd0d5a1aff0fff458982c4808e4861a47ffa1610160e08ef461fa32c9191c352e160e30fe276a08e249c4211901afe92a506ad037e8978c1af11afc8d5a06b181c001bfe4bc608e4861a47ffa346d0d1c86410643019581a8c06800477a30fd1614154a0802859649ad22158096c12f20a990acb02a102b48186c8fff458d92e18525a1659138c135a426022f89129c4d820c580c6b187f0596454d22a6d0a904bca0c582c2e11cc88e24471a119094f4100511cc8dde43782378d1ab40d5f06b181af00d820d6204712238d08b008b3047fa1190415c16591b1e06f626cb040146ef2378d1ab40d63035e0363c1ac408e34260220f8415c2f8d17c4935a4260216d8171416aa080286bc06c78238910a60a4b44e3097f86ad0357c0d780dbe036082a6925ae042a11c50a9a454da2f8917c685c405b585aa8200a1bd91bde8d5a06af81ab01afe0d7b0370132b8200a37790de08de346ad0357c1ac606bc06df01b041ac44cae0802870043812381d1ab40d5f06b181af01b7c0d5e036102a6d105692d7262d0d7f46ad06f687ffa1620261290d90b290641068385608200a37e91bfc8dff46ad01ac01ac606ac0370835f8868c20fc471c10051af606e00471210a854d41bd91bde8d5a06af837780e0006fe25790fff42c40abf8477a2c5c61fc11c914948fff448f81240477c18691ffe8d0706a302afd0b1430fe0c82351a190c1a3a138e292e1abe1b060aec4bd21ab41c02149689c725a705410b550596461b230cd18648bfb05ff04a30315430d917f6063215bf0d5a06bf92d782cb230cd18648bfe252b0ada42b7218c4587c44fc415c297d147423be11fe882b4360a357c6af4239914968492049388ff84732292d186c92a642490249c14d608ff46bfa1b050d848d5a06af8358c0dec0dfa03780381c257a929447ffa2bb83d944a685f1c4a7461b430d91bbc86f046ad0357c0dec0dfa038102f7918668c3245fd929b861b21bd91bde8d5a06af837780e0006fe252705e10b55129a250308e643802381d1ab40d63035e01b08945c116047fc30c925320c6f0c550acf1ebf05964619a30c917f40b870b550f7a4619a4a400c6018aa0b2c8c33461922da8183416aa11fe845811c7061a47ffa1a201a8c0ae645890c3f83442190468dc49ed20488700489ca470d1ab41af2080288e64933237790de08de346ad0357c1ac606b6035e01bd80d820d620449a112917c68be245db82f2c220444ae08028fff48e0a488c2272116a083f82f8d17c48bb705e58471c21480f62478522b28248e86b646b7235bd1ab406ae06af81ab00da206d406bd820ad245412430459846e8449a11290882043621eb08e64525a1659186c86b646b721ae11ab406ae0358035fc0db006f406db823fd1194091a0273014d918cc0a3345e52254811640b6a13cf048008e4811c90cac0d070477a221c2b0c100508e488e647ffa468c17c68be245db82f2c22048d5f0359035ec1b2406d206d781ba0238610a407852471c1ec48aca08fa2213c119604640449a3cbd0f6486b648c9016201ab40fda055fa35fc0fd80684447fa3f5c190c048003f5032b80fc4888711df0a4b42cb211b923980893435b21ae11ab406b006bf836181b640dea06db8476923c08a4705eb217101714215e14968c36429b2123918cc0c720c5508e64525a1659186c88ff4243022bc0a6c89cb063982f590a488b8705c505008220815851a0e86410649042e82cb230d90bc20bc620f3040148d708e68200a23990fc28fd247e9a3f591fae87ec47ed245bd23460be345f122edc1796110246af835ec234a87004703a35681ac606b603610224d0894884f2249111f08ce8f2f8200a37c9222a8d630427835c8449c2f2c2148110247852357c1af60d9203740464811c4857a1ebf040147ffa2c6c109e04640429810a8112687b24569025fc0fc886b642c401f991dbe8d5a0256037181bb60fc6454f82c680fdc8fca43f421fc10ffc0fe347fd83f991fee0fea43fd03fc87f7444e422d40be345f122edc8af4100511cc86f646f7a37c91ab40d5f06b181ab01afe0d7b06b9112d84732292d0b2c8c3647ffa2f2c2148114146af835ac1ade0db60449a11290882088e421b0246c0a6c8c66031522f480b5485e121ef08e646b5835bc1126848c111d06de0370113e845988e382cb23d7d215885c402bd0a9a8200a23990e0087024703a35681abe0d63035b01af01abc06c20449a11291056883a043b011b9091823fe11cc88cb0445011b9121623fe162623be0b102b9e223410ed087822f8d21482f8a1196111505f1a2f89176e441a11cc86f646f7a37c91ab40d5f06b1835fc1af60d7202372224d0894890b044508ff85e583d7d22048d5f21e508e647ffa35bc0d82089342252110411140436047fa21ec1ec48aca0553a158521b033fe1af6057a11c510ed05f1a436c5f14100511cc86f646f7a37c91ab40d5f06b181ab01afe0d7b06b9020ad0894883a043b011b9119423fe1ebe857a21af0d1b43208d078200a43391abe0d5e06bd81b80105688e3441f8a9b8200a35ac1ade0db60449a11292180082b43562356d1ab406ae06df036ec85a410051074041e0471a2a6d0d7c86b00dc308e644658222808dc88af11ff0a4b461b242b117a4062a4447231980a4014da0b2c85aa45b582a4854bc2f1831542929146c04ac09a90596461b22f4c0bd405aa42f0062a8525214440938264a0802908946af835780de0108e46f92358c1ae4089342252222c10ee20ae0b2c8be345f12178817a616aa11cc8d6f03608224d08948446043d08ff82cb22e7c0b9816aa0b2c8c3645f1a2f890bc40bc702d522f483154239914968d6f0360836d81bde0893422522f8d10f404ca047fa246c29b410050b2c84a404a5100386b18de38200a1c010e048d5a06af8363c1abc04c044bfa129012d420ae0802859644b5025ac209204c042e8016a91bbc86f046f1a35681abe0d6306cd01b301ac4410608028d8f4364235680d5c06ac06cb0366c10568987043b899684732292d186c8d8f4364236491ab406ae06af835fc1b3e070006cd835bc1b6c10200812014d90a440a46047fa18a910f40bc70447a26ac4cd4292d186c8c7b063f062a84732292d186c85180519014c011fe862a4223017a826d410050b2c8967025a020ad0b548877025201788111e89aa0999040142cb2130112fe84a404a50259c096805aa4415a378d1ac6358a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21415 25510 == pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21415 25510 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scIncC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 84, 136, 145, 184, 206, 213, 214] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106 b107

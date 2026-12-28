import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760605864921497911300)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61027123585067) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135801968418983)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901034094726) (leaf 128107668906181))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 130305886871749) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))) (.fork (leaf 61028331806791) (.fork (leaf 44535523106831) (leaf 61029271347279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028331806735) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 64327672045589)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134704470319301) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907539)) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68726792429613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4342099) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4456959) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 13087604776)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 12080341044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa65154482acc12c61fd50ef685ecc12860af49194c77c413a639c90fff4d4a63d0e25298bdd8291a72532e711494ce92416b131298b5a87f72425324c906734f8a617a609631b14c29942f65262984008567413aa168c9914c7ffc44530aed1c144f0a62d5a0c75060085ab4659138298ef88274c3ffe16ed1fe4c34243d960c1d044585cec17a52bc98f1a8790267930c010ece827d415ea1dc104de8f12273930aed0b768e822639332090684487263f8e0c271764c76ec10f6161706738f68255930c751964cc7c41a6a1e409e64c282c12952cc98598832026993087b06134932610f609869c64c258c2f6528c98ae08dd2261931fe50b9487f842b212f49851a831d26e9316a10f2049d263fba1ee90f204ad262fca09d30fff87bcc13e60bd29aa4c2fc42d0e0d870edd829ec2c0e0c071bf082e242b6209f09d24c30043b3a0ce904748f1263fba0a990f204d12618022e7105ac8226415d21e409024c567413a60c5d052e82f4a4f13172106404ee26133a25890f4e4ce263be21f710bb8831246b1316c90684496263be209d30fff82874183a3e898684857b417a5368984418780c3fb93a8990008790255131df104e987ffc11961e3b068482f4c2dda096311684c22659a2084c9044c307442113f0985b9826525e1315bb0fdd876ec10f617e7048b8dc4246130a6711788b42610f609071bf0494262fce16d29c84c57c417a21e409884c76ec2c0d21098ef88274c3ffe09ed0f768e8261a120bd31904c7b2c1116173a9e04cffc413e236f10f588581c43c21dbb0bf38dc427fe317fb0503876ec3cf61617050b8dc4267e31fe50ece835e45ce20b590f5187ba47ce129f184b982f4a63e31d9d043a831d4136a2f109b78c2fc413e215f10f588cb8265e30a0b04cd48bc618020bf104338299c3cce1dbb043d879ec2ff609070b3d827c42be215d105e88cdc617121eb10f204f5c63b3a16870fb38268c72e31ea3173882d64157a3e718b7e87f725ce31fe506bc835624ce31f290ff24e9c63b76087b0bfd87f1c120e08751bf08268413e13871843a831d43d4609a3057e832f43fb937b1860087d9c19ce1dbb043d856ec2c0e080706138bcc24b630c0104338299c3cce1dbb043d879ec2ff61fc70483859ec5e6132b186008585c122e0b170edd821ec3cf617fb0fe387eec1a0e2f31863a879046fc226309d98c76ec3ecd2b318fff85fb458622b410f4e4b4c6180217e7060b8285c3b760a7b0f3d856ec144e0a0711a0498c62f8215f09d18c3004100e0c271118c27c4134208749618c7ffc2fda0c0c9218c5bb415da283186848587417a520318ef885f943ffe0a290b148342277a309d30fff8246c3c760c0d16e8c307417a535d18ad882e224ba31fe505bc8804253a31fff06768267416ea31610bcd4db4614161e3a9368c574c3ee608f30f164cb462e160a3a9168c2134133a2cd1854d8782c2f3524d1854d826543c161eea9868c782c153520d185bc87f927ea30d0b0fcd4bd4618020bf10ee88274464212b5184e98593419360a9b05058782c3c76083b05e98344c16a521518ece892442ba52e51860082fc42c2e0917058b876ec10f61e7b0bfd87eec1a0e3e909c28c300417e217e7050b876ec3cf615bb0b038281c7d212b91860082fc410ce0a670f33876ec10f61e7b0bfd8241c2cf63e9184f8857c43c8215b119f04ea463b7616169548c2ec43d6a09f110a0821d259231e7b05d88b90249231ed30b698564c17262091865987b8c3fb92f11849a87f726e231d9d0ae987b4c2da609e30ef18f44641c20cb29688c76743da616d30ef18c382522309951888c2b941a112111860082fc413e215f10ad88574417a2321185c487904120e087b0fdd4d0462c2e21e10edd856c4602317fb04f8480463fca1f2905468a9826fc30bf10ff2824a416520b8899f0c7b44171123e1845687ffa7bc322e10ae94b7863da616d304f18e7862b260cb294f0c2e4c3fb931e1846187f7243c30bf10b0b82c5c3b761e7b0bfd8341c7ec132e18ae882e2245c316d31a708b3863ee60cb29a70c76743da616d30f718c38619fa1fdc9070c264c3fb93f6185c4857442be1376184e987ffc13361e3b04e688d863fda0bd29eb0c7f742c6a1fb49ab0ce5842d3925618b768313272c30aed05e94a5861a16169a98b0c782c3c35216195308f9867c022e618b0b8f0844cc332a11d30c76ec2ff52a61860082fc45742086705338799c3b76087b0f3d823ec2ff609070b3d826442b2228c119e04ae866b423c2111908f686134636a10f514d6865e4209a30f518a30410f6080719508da825d43091106844da863b3a15d3046182b0c590132a1860082fc42c2e0b170edd879ec11f60d0704c885644154225c09790c30042dce31c10f3d82a843df609909190c300417e21f67067385b9c3b76087b0f3d856ec2c0e08070f7d8ef024c430bf10fbd82bec13220bc904484f08618020bf10b0b8245c162e1dbb043d879ec11f617fb0fdd8341c778309910ac88cf063c8209c10af0833c46b830bc905c44970616220cf104a482e2263830bf10fb38339c2dce1dbb043d879ec2c0e08070f7d833c41322159104a48e30616220b889460c2fc415f6090704c88564416221fe105c44ed0613620b8895a0c2e6c1416091a91a0c79042be217c1063a4d506180209c10ee0857c418ea214186038f90614f60a269720c281c13e1364184e882e224c830ac306594e9062fca1f650ff482ae244830c0116c0821ec3f760a671dc085b9c3cf61efb1fc0c26442b2217110ef08790277031d9d04d187a8c19860a230fee4b60617e20afb0483826442b221f110bf082e227d031d9d06418240c3fb926818ece8574c13461ea3066185b0c59031fdd0611832ca49030bf10ff282bec120e09c70673826442b2209a30bf087f6417121fc9046a4f40610021df10bcf8297c19020d090485884061a160aca9f00c7f942ba60bf30ff9832ca74030c010ece82d641ab208e9067485c643e321fdd1400c790460031e671000c79ec2cf5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c158ac8826441ab228c905ac4a05616261fff0bf6822d413992fe584338799c3b761e7b112c4af963b3a15d306218290c15452de5979088c826bcb0a0b068587e6c133a1e9d04f687bb475c92ee584e985ffc4dcb1e7304114eb963be209d30fff8232c3c7628309672ce8142b7534e58bdd82eea49cb17b305e94e3962ea628e586058c39614161fda9072c7f9410ce0a670edd821ec2d8e090719b2cdf8411a923658ece8574c117a1fb30409495962c2e0b170edd879ec2ff60d071bf085bc26ccb1d9d05f487f743e321e589932c5c343ffd226591928231a78cb23c50bf24b1962ffe092b0fad85e6418b20a690401481963fca08a50f694be963f7624791f0049e963c2a17150b4a8ce96569225b90f1d85cec1416088b04a58a6963d962aa498d2c2e6c3f360a0b06858302c11960b4b1552c20043be21f710bb8835442ea23cc49252c7d8c2ed138a584338299c3b76087b0bf38245c6ff13725845e87f724e4b1fff04ce87a74143a32289192c76ec2fcd3d258b08858c447713525849587d6c76f20803052c4c4963be2159d0b458232c18b60d0906ae858442c620cb50f0c83282584b1721062c4d0961aba08031c12c316c14161f5a9812c5f942f4a095104ca835c44f8b09f9054287de2578b0d4b0f05829aa478b0ba50aec4f7161a120bd30b32897163dca09949ce2c29a47d8a1799064287de27d8b159d0534857e4147a0a589d62c20043be20b5104a88f3161902163106844d3162b3a3ff9052c4e31618760b529462c5f942b8a17c506874fd161002159d0554885124e8b159d062c85e643c7a176891a2c7674169a174d045e85f44182539458bf28358c3f4a17b290a2c20042b3a0ca90bcc8213a4c8b3e011ed04e9163c8e17bb0f0b4c91619661fdd1fac8245a588b31790f7a4d116158634789222c79ec162d3845847283422508b1dbb043388722408b1fe50f788255415e13785846c856e24f0b1fe50b928b7e2570b1fc70edd8219c2c2e3e0110e44d6161762162c92c2c2c5c3cf60d0694c2c5ffc18fe17830b574fa162d860cb29742cfc14740136858af8827c42ba235d09542c76745ce20b590f8c8f6a2590b15bb0fdd876ec10f617fb048389ea2410b1f190fee4fc163fca168706c38d5243b760a7b0594856ec2c0e0c071a7c4d4161a8a2505990285fea720b17e504e9820543f4a0a451702c344c17a536058bdd8331a4c0b0c0704f84e8163b7616869502c5a1c640b1dbb0463488161002174105a082fe2680b080106408218418160a0b0f4548016141608ca9ffccede43ffa0d5c9bfcc574c3da616d30af18e78267f31fe50692892647df12df98fe38289c3b760a7b0add8581c180e3ef99bf08d3e25df315bb0fdd876ec10f617fb04838df8413e13cf99ebc8574a59f3162306594d3e618020bf104f8857c42b620bb105c487b443c813779846c826e24ef30c5b06ae4ede666f2159c95bcc78ec17a53379852c821f42f313d798fb9823cc14593579869d8ad224af3085306594e5e63b76086694bccea447c01317984d1885e62e4e17bb04734b9e66dd21f9a9b3cc76ec3f8d26798ae487b9417a52a7985f887f943b9217c9046a4b1e614160aaa9a3cc32cc48f3087b048b4e1e63d821f711d2c82a2a40f317e7060b876ec14f615bb04338cee2577308cb06844cee61b0e392891dcc77c411960bcb162c834224b7317e506058242c14160d0b0b75834ec447136b9864c85e4c16893ab9855e82fa2557334c906734cae612560d2b05058782c17560a6b1c5cc7de42bf128b984ca8c2e6141616ea905cc282c18153f398fd2826525e731d9306594dce61a160b2a939cc5ecc2f361e0b045d4cce62c460c230acc4f4e617a636d105cd4d4e62fca1fe90fb285f94174a17a90bcc8b8e612560b2b05058342c3c7609eb111ccad2413293c398bff827fc3fae175f0fbf8da645fb222d9176c8df825fb30c010ff28574c3eaa1df30bf9832cc2c2e0917058b876ec10f61e7b0bfd87eec1a0e3ae8976cc241c1a0e087b0f3d8299c5c3132d9843d8201a45b322f114744f3662ffe1f8306c1856ba49b30899064c89d2251b308a506928347a41b33e0104d14fd6610f60a6697acc253c3f2616ce93acc9e64102d3b598ff2822942e4a17ae91acce98410cd3d5985ac8b5662dd21fdc9aacc29ec1b0e34489cacc56743f861773048682ae43d9a2a589b2cc5b143eca09949d2cc782c1a952a5985c2835f42d2522598b43859ec68912c598fff828742b912459840082e842f420c80982cc7ffc3d3a0a1d1dcc4be663ffa2c189bccc5eec3ff52799843d8339a77331fff04ce882243d39239984f487c127b332b490be58782c127525998600857c413e21ed10ed8879027d330a8d0b484ba662f760b069b4cc30042fce0a170edd879ec2b76160705038df8475d12499860082fc43f2208510f7848266116215c89f8cc7ffc12ee1f2d059b49c662c0e0d070edd879ec2fce0b1710a84b4663b3a0c75043a87ad42d6a37b10fee832f413452e19858b8dc426c331dbb05d88c04274330bf104c4856243e1a3da09e0cc29ec182d2c198bfe8357268331df10bf28274c10ca0c651d044806610ca09949ff4c285c592238509bf4c7c3447d127e98fff832b43ffe08ad0fc748fa63b3a0c75043a858d4625125e98fe38289c3b760a7b0b0b8305c42a12ee9850e834226dd30d0b05a549ba63e1a2f489d74cdbc472112ae984e98306c12361e3b053a82f4c3f861e0c9c74c25f42d2528e997848ffc46ad20c009fb4c274c2ba61fff05f68307417a60ab306598564c15e52d699f208305a6ad33c091c84495a613d609949cb4c77c413a61fff057685bb448d20d0911948232c12e60a0b04a587f6c3ee21f8d05a9491a63be209d30fff85b242c3a177105e98dea66da2094a93d4cdf846de2211095d4c585c19ce268091d4c30d418993da9867487f725b531ebd0fee4d6a63be217e504e987ffc123a1675050e830744652099d05cd85e6c14161e0b046582c6c3c7608bb0684898a417a6) (ReplayFast.packedGroup 6 0x3a7d0b858258c14761f529f3ec567418b2326d04be8e39274fb09d3049585cac1416170b0f1d828ec17a61e130ba94a1f63fca17ff14ce8210c3bae0af70fe78257c187e17bf0bbf823fc131e0c1f069288344151a1fe50f948b9847c022de5199e8eaf618020bf10ff28c0f467ba2a5d04b28219c3cce0b890edd879ec11f6167b0ac882644767b0be1058887902667b0bf1181e8a97410ce1dbb047d8264461921fc905c4484f618020bf10ff28d5745faa08d50ff082f842d8e1dbb0add8581c3c820b89058882642607b16071d988ff76120e0d07043d879ec14ce0b17152e4cf7641ca3e811f6e8df842c0e0d070edd879ec3ece0b171ed04fb763fca20e5046a8fa042d8e15c70edd829ec2c2e0ae71ed04d37671ba395504c84e37617e2160705c48264413a21fe10fa48ba6419f53b5d9f008f1744cc2161691aec2fc42c0e3b41139a4d5765faa159092aec5ec43b5a27350462876ec198e17fb0bdd82eec3c0e33f8952ecfa047b41325d8bc38591c6f093c5d860087f942caa3e010b0b8245c3b76087b05a387eec3e0a279d8ee887902773b1fff0bf685a72673b15bb0b3d876ec3cf61f670f338fa041345299d8400877c42fca159d04e987ffc53da0a59062c87ea4543a0a0b0b7582e6c3fb63ab50ba987d4c1aba0963052d8596c12b61e0b06858222c2f960acb069d87c2c17a60c8106b9825cc2e420b2104ca85a742b920a4906844a8762b3a09d3062d835743b4617a31d5a820ec18761e0b06858292c17d60a9b0fcd8b7b4186a1fff067685c3413392ded8fff821342c9a16ed0b684a7b62b3a092b0b958282c2e160c5b051d8ead41ab92aed85b1821a43ea63ef5052c4b3b63be217e50ace8274c795a0a0b04a5824ac2dd63f950bb887dc464da097d0b3e835442c16090b0f058342c2d760acb069d83424159216c904ca85dcc18ca0bd29936c82b41001226d8400856741296092b1fca8d0b42ee21f71052c835742e420cc113d6c256c1902088b0f854ceb62b3a342d05058302c11962aa50ba587d2c2e16088b0b95858ec5a5936ad849585cac1416170b060588ab6119626d49e56c2004181608cb155285d2c2e16172b1056c296418b21fa91b96c78641901272d85058342c18b60b2b061d835745a5b282d062c4d4b63be209d30fff859b43cda169d05b18b8b65bea1f9a9b16c2d8c3ea63a2d8fed858ec1416088b06058232c7299342d8ace87f6c7f2a282d84be85d4a605b169d06ae8c55417352fcd8ace8fb341416094b0fed8ead41aba165b04ad8342c111631cc9ce6c56742ffe342498e6c2b2c3e162aa49f66c5674181608cb062d8aa941aba1f4b1d5a8f3361116163a9666c5d4470f134cd8ace8813414160c0b04658316c554a0d5d0ba58d3d476f13b4d925a87672569b234d0529828b2469b1fb10b164f5363be2294d0bf24d53614161fdb05a94e5363e962aa494a6c232c6222214d84e9878ec1576364d8bb982f4a4c9b0bf10fff8247415ea1ef505a4877b2589b0d3b06408342c1215384d8f058572a509b08011fc685672409b17ff1a924fe362daa09d50ecf8777c6ec13b8d8ff688122571b0be305824ce363c4e0d270edd829ec3ece0d17106c4e6363fb6083b05058782c16360a4b054d8c6d42da20a4c9546c2fc415ea1ef505a489c32591b1fff048e87ad418da0c749446c2d1c7a1a17469046c76742ba60863053182c124e1b15d30fff8247410e61dec9186c7da43e093d0d8edd85eec2c2e08e71c064e4367c020d170b3a829ec1a4d3e0d8b3a8b1125c1b1dbb1b06c789c2ce9260d9b3c8581a741b0b47190287d12641b094b0ba58282c2e160c5b0b958d312701b3e011eda4a036122e087b1d188cac27feb3a311bd84bfd610220a3913fac291c77eb17bb137a4afd614722eb504d148fd618b626350b2d4b7d61a160c3b0fa9497d618021d9d0aea82f543d862c749f7accb442e552ef58b73879ec3df526f5867d8564275eb0c8d040887a4415460a390b5c8336269eb170b0b95493d6191a081104fa4a3d610220a38987acea44188d20f595da834127eeb09b10ba24bdd618020bf10ff28574c3cca1f691d3a85eec3f0e0a470b1c820e42ec215a5066c8288c3e320ca310948796274eb1d9d0f438239c3cb216fd06514b1d6191a08111622491d611ce2529041c4a1d67e0a0b58983ac5a1c3d0e1dbb0bdd85e1c148e0cd9041c4aed62e8e17bb0f4382d627b6b1ec30f868268a6b6b159d0bff8280c3e7a0d5c98dac567413a617a30b464bad64a5208e69b5ac2674796a1e9c9d5ac567413a61da305d182d4a796b1fff0b7682bb475c924b58fee8219c14ce1dbb043d87d9c122e3e010b5149cd63fca0947046382314198a0c25047c4b4d612620d089a9ac5674187e0b3f06ae4a4d62b3a15a3047f835727c6b1f2106404b8d61816090b131ac282c1a160acb1e1a4c8d610221ec30b1c4f0d63ffe094b05cd8a2541339383585f887f941a52172905c44ff563ca20d0897eac7f9411f616fb0edd829ec2c2e15c711aa4f7563be217e5062c82cac2e560d0b0b85827ac2e960995042487dc24dab174b15524eb563ca22ad586988320265ab0a0b116ac252c3ee13cd58bc38591c6ef134d5986a893562fca1fb90bd48ede261ab092b0b958282c2e160c0b13aac232c2e96245495aac2004672a17e491aacf80411a93d5586438231c3d3208c492aac591c72ab1dbb047d4a5562f760cfa98aac282c18b521558fbc827e27cab08010ef887dc417223a558fed858ec1416088b06058232c3e9624558fb88eb142ee128558bf2820943f8a160e9fcac20042fca094b0415824ac3ee23395862c821641982389496cac20042fca1e3b069d85cec14160d0b04458252c1056092b048587b2c3ee21771062c8216419823ac51c4ac7ee42ed1289599c487a72612b1fff0fed8d79418752f1584e987ffc19da099d05cd87e6c14160d0b0f1d830ec4a2b17530fa98a4563c26311584b182f4a422b09f112cc8ed025c2b0c0104338799c3b761e7b047d85a1c2cf6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d30fff823b42dda1f8d164d82f4c46521e3b049d8232414161e0b04a5824ac2dd61fdb0be5878ac2b561f71052c831642ea6088f05d4834943e1a345b06c282b941a31345b8bf287ffc132a1da5056c828743fca359b0ff482e142ede15c9063c828447b371fe50f948d3726b371fe50ae987c7c1a320911065c8570c16f21f2917308ed745bca213d0b5182f944c812c9b8ef882fc42fca1fe504e987ffc6e5617530b09825cc1ae609130f398344c13be1f1f061289fac1a1208cb05058252c125616eb05cd87dc414b20c5904ca87a74111e0ba90bf487694161a17b1140dc95743b5a0b950bca87e543bca25aa93f5c5f943fca1fff046488dac18b2092b059585cac14160d0b0b858592c179609eb0fcd85d2c132a1e9d0fb887694161a088f055885ec42b921dad048885dbc18f215e512ae8cf742d323e0117a88959246d717e91535829641256172b050585c2c2c960bcb0b15826ac1576174b14558346254d70bf10bf287f943ffe0ba917558282c129616eb05cd87dc4132a1e9d044787694161a17b10ed689574172a17950fca896ae607a0b8904e887c142de23eab9bcc85d1a5d5717e50b2582f2c2c5609ab055d834645e56099504f58342c169628ab8fb882ac44d960d390ae44bcae15b222ca9b95c77c42fca1fe50fff87f6c18760a3b0b1d8282c1a16170b04458592c11960bcb0b15826ac15763cb504f587e6c2e561f4b068487a7414b20c590fb8823243dca0b0d0447826541a4a1da5056c89b2c3fd20d130bb78a13418f209df0ed687ca469ba21610b888ae447d0126cb84e98346479961e731165c244419713ccb942685dcc156217390ae44e32e3be217e504e987ffc3ea61fdb041d830ec1476163b05058782c1a16170b04458232c2c5609ab0f1d8292c153609eb0b9587d2c109a0a59062c85bb415da17a9068482f4c5bda1ee50bb8826543c620cc9056c834643f860cb895c5c20043be217e50ff28567413a617ff0fff8c5cc4afa24d5052c831647cfa0ba90fd4825f42c32167d060c878642cc21e6106b087c5c3d2e165705ab82b5c2bae0c3704048282414ae08570ba987e5c184a1fdb041d830ec2c760c790af28282c3c160d0b04458592c19d60b1b0f1d82aec149616ab05f582a6c2db609eb0fcd87d2c69e626f30ee98fbcc19da0b4305ec820542ee61fed131485ac42ee20c3516f64fbce3ffe169d0ff68f3ca4de717e504e982f4c13ca0c6504ca4f3ce2d6217711cc64d3ce13a61fff0b318258c17a62f731fb9c30742d392f738ff285ffc3ffe0ced0fc682d0c3ee20bd906468325c3b4a1f291dae8fb7262e708010ef88567413a629ed06ae8296418b20c5b052d8596c2f520a0b0f058342c12961fdb0f15856ac1a7617530fa988bf412c61f8d05e987dc41ae61e7306898a67412c20d610580832e41a312eb38ace8797412ba08370afb8297453da2fcd052c85ea4533924b38ff28d58c4e6608370afb879bc3cf21f0d1fd149cce10021df10ace87ffc4866088105c885e443c022893041d828ec3c16170b061582fac1536172b052c8e24c2c9a0a4d0b9e8d0ce19da0c349219c20043be217e50ace8274c3ffe20930f808258416c21601058082024141228930fed820ec18760a3b0b1d8282c3c160d0b0b858222c2c560ceb048d82c6c18b61e3b0525830ac3ed60beb054d827ac3f36172b0fa58296418b23893182982bb419da0bd3192982e741afa167d0bb48343416e61fed04ca898a4186a1ef90b264c94e2fca159d06ae829a42cca09950b72833941a3130538ace87ffc2d3a359306ae829a42e7a1e4d042685b442d1a0acd0bb84d64e2fca159d04e987ffc173a1619060c85da479260b730ff6826544c521ef905264f24e2fca09d305e9827947e71389385b18929251271f5305b18a70a4127159d12918f44c1416092b0fed831642ea6097d19414f44e13a60c0b046582c6c18b61e3b1cf18d84c3ea63d63188a4d84e10021fff041d830ec14761e0b068585c2c15361f9b0b9585a7414b20c5913f1832043c32218293f1c200413a61fff066085b04189a1e4d0b468258c46c139e38400877c42fca159d04e987ffc2dda0aed068482f4c3dca3d63041d830ec14761e0b068585c2c3ed609eb0b958265414b20c590b32829a418d2372d06ae4f58e2ea61e1319414d58e2fca09d30fff858bc7e8a092b069582cac2e560a0b0f058342c2e161e3b0fb5827ac3f360a3b0ba987d4c12c61f6318a14fe8e1002159d0fff8948c44860a5d12be8296418b2097d0f0c859f42ea61fdb041d830ec14161e0b06858302c11960b1b0f1d82a6c3f360c81066085b046e46169d0626879342d1a09631dc64dc8e3be217e50fff85bb415da3cb50684881243dca214c9291c20043be217e50ace8274c3ffe0ad504ea824fc1a02085d14e187f6c10760c3b051d8282c3c160d0b0b858232c3c760c2b054d827ac2e560a590bb487d8c2c9a084d062487be415da350294e1c5f9413a61fff0ba987d4c12c61f6317a185da414b2092b069582cac14161e0b0685878ec3ed609eb0fcd8c50a5e8717e504e987ffc10560c2b05158282c3c160d0b0f1d87bac2f3608eb18a1c2f4c1ae6097304ca85a742dda16649d21c2004198216c10b264890e3fca159d10c18568c125e0cdf059f879fc19fe1f9d0f378bf34171e1f2915c1c20442b2208fb0f7d876ec3cf608670b0b85b9c7c022a5c90c1c9bf465060a3b0b8585cac14b23903062c4ca0e3be217e50ace8274c3ffe1f53117e82d8c12c61f630b768357418b6165b05058342c2ed616eb0565834ec7b89350386848971417a5390384008567413a617ff0fff87f6c1076163b05058782c11160c0b04658306c12360b1b04cd8316c13b60a4b054d87d2c554a0a7506ae829a416c6173d0b348b7b41902168d059082064114217210bf6834344dca17cc937ec7ffc19da22fd0b868c25245fb159d04e987ffc2ea61f5305b18258c1aba0c5b0b2d8282c1a160b9b069d8a7c42d39337d8ace8a1f418ba0a5d1f3e895f62e56) (ReplayFast.packedGroup 6 0x1f51186a87dc4752e3caf905c8252a595f3d2712dc8ad243c76093b059d85cec14161e0b0b858222c12960aab0ad5832ac3d9637e7155282cdc2c1e0d0f124b8b35c2eb21e0f1aa788904121d3a2f8600876743ece0ce70edd821ec2b76374e9217c77fc3f1e25b915a4878ec2e760a0b04458252c3d963ee695e7c7f94114a3b59069285894126e080f0eff82bfc1a3e159f1e93896e4569224970f1d824ec16760a0b0f0585c2c155615ab06558b35c2eb20d6f1aa7889043ddd374f84338309c18ea08750b1a878d43fba09b50f204d53e2b3a1fe914b382ef458c9314f8ff28fc3c126e16df0f1b87b7c101e1ff70597877fc15fe25b915a4878ec2e760a0b04458252c3d962aa50fc787ca45bca373714068f682471f37b70ae94f63e15862ce096c7c2f3c2c5e3d271fa24e63e578a1df894c7c27bc3d3e0b0f0fa88ad246f521f709347cd7dc3b393a8f8ece856ec2cf6339d0edd879ec3ece17e70f3387a8c3da639f70b694fc3e17e21d9d0ae98fedc194a16a50f52826942cae09570bdb821dc169e095f066f830cc3c662b4912dc878ec12760d3b0b9d8282c3c160d0b04458252c1ad617ab0f658aa943e1e29f7135b89fde3b3a1ed30b698c2dc184e087b06738d7de3d4609a31cfbc33f46e4929f786008767410ce0c670f33876ec2f761e7b0b4382d1c3f8e1ee70bf38331c17ce167b063a821d43da616d30b5e87bf42c260a13057c85de448ee08af1b3b85c7c42ee1e410ad0826841a892177860087f045cef1dd104824d9de10020c01044287e142ca60a190f5a8320412821e40923bc30045ce20b590574881de2b421e409fdbc574c636e37b784338299c3b76087b0fb385f9c122e2db78f518268c3da616d314dbc7ecc59c131b78ece8f0dc3b761617165b89ade102e0c17043d829ec19ce0a271c384b2de3da616d31ef08c2dc55721ea2985bc767418ea2037043a4bcde526e0c009b9bc300410ce0a671d38896c2666f0c011e1b876ec2c0e16171bf08e8dc526f0c17050b8b4c414f61e7b05138281c44613a378ece8574c3da62fd70b694f0de3b3a1fc70bf3831d410ea1ed30b69880de2d7a1efd0fee4bf5e17c615e31e8849f5e3b3a15d30ec985e4c412123d7840085674492e2ed706ae8813453af161906348291419620c80976bc20042b3a0b9d0f1e8b19465af17f9050c82b4419012cd78ace85ea46a72204d0fac830f478c920d78ff285ffc114a1f250ec7891642b5d2b578f9287cbc3fca159d045287894164a170f058f857bc772e3f9704a58352c2e960a0b0f0585c2c12d60c5b053585cac7d8a249706ae8c15e2f7a087d0fc24fe5e10021f710bb882d4455a93b978ace8302c2c161f0b05058782c1116092b0635835ac12b63ec506ae8586418b217bd0fc24ea5e2ffe2497040187d6c19b60a0b0b8589d52492f0801062c8296414320c6906404fc5e155616ab05058782c181608cb06a589152462f0a6716b38b8525a2f15bb0b3d876ec3cf61e671eb84c45e2b76086716888b5a451cd36178f9b82cdc48b20ab6950bc20042ffe08cb05658282c1a16092b0fad881341216080306608b094190137e78ff282294164a0a97122a8315a47cf1f670edd856ec3ece0ce70edd821ec10ce0c2714734fb9e10021df10ff2891542ee21f71068f830942b3e0d310f188ff54190138e7849885dc251cf2ac906004c39e2b761fbb0edd821ec3ece09171ed04ed9e103a1dcc95b3c30043b3a0ae90b748f1225acf087b04838e0d24acf1dbb0b038e0d252cf1fe9045c4c59e2b3a1fe91a9c85e642ef21e3d0fc28a99e2f7a0d5c9933c76742c2e09170edd821ec3ece0a671433cc784134530678ace8274c3ffe1eb30f318c0b24f4f08010ef887f6c2c760a0b04458302c11961f4b068487dc42ee221a78f288b3227d4f0a590434820042b3a0a59062c87ea41832081919934b29e12160b2b0b2d8296410d22d269853c20042b3a0a59062c87ea410d21619050c8cc9e4f5a0d5c9193c588c2b713d27971c85f925a4f159d1936835724a4f08010bf28567413a617ff0fff892cc55da2eb31563832a42d52169704808fd1412560d2b059585cac14161e0b068585c2c3c760b8b0b5585b6c13d61f9b051d85d4c3ea6096305e9835cc12e609950b4e8219419da0b430b7087762558f08010ef8856743ffe32fb04408764417221609044b85cdc2f6e0c7705bb833dc3bee1e010ff8830244df6330714238282c19d60c5b0f1d82aec1aba257d062c825f42c32167d060c85d4c18760d0b04f589bcc708f0c1d0bb94a11e2fca1fe50ace8274c3ffe094b049585bac3fb61f71052c83164132a17530fa9834dc175217a90bf48769418ca161304be8598c136e0d5d06928596c1a160d3b05e98244c1a2609730f3b876dc3d3a17b1058682fc450361fe49983c5f942b3a09d3040a8f01c1416092b0fed831642ea61f5304be835cc12c63a0786ae82f4c2cb622078685834ea780f159d04e985ffc3ffe1f2b06758316c1aba257d062c825f42c320c190ba987d6413ca083b0ee982dcc3c16169d05c585aac2db60ced05a185b8417b126fb8ace82e6c4e5a1f9a997dc20042b3a09d30fff8ae2c19aa0ad504ea8355c2eae0a77066785e7c17be083f069f834042e02165d1c658598c12c61f6305f78b36c567635bb123d85a7417361f9b05058342c3c760c3b05e9835cc2ea5247b84e987ffc16e60bd30f1d824ec14161e0b049587f6c17b60c590ba9836142fda1e929addc5f9413a61fff1c5d85a745576175304b982f4c683228b90f1d4aaee2fca1fdb061d8282c1a163ae504f58806271771df10bf282e6c10b60a0b04458232c2bd6201906844acee3be217e504e987ffc2fe236db12ed8282c2c5609ab0f1d8eb9417a6169d0bcd87e6c10b61e0b06858222c14960a9b05a582cac187615eb06268296418b2175304ca85b443ce60d13056c85dc41a320cc9065c4976e3ffe0c4b064d82e6c189a169d123485b426db71df10bf28274c3ffe09c90f728f36e7a72169c966dc5f943fca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4704238ebd2e8c30c010f20823a460ea0b58bc30c76742d4609a30bbe9c18615061fdca830c219c14ce1e670edd821ec3cf608fb04838b67aaf431f670b73876ec3cf615bb0b038867a97434ea10ff25ce8613a6092b0b958282c2e161e3b051d87d4c2ea60d130b8982f4c3cc629ecacd0c7f94d38215d2a4d0c567413a61f530ba985d8c1ac60d130b898e81a9d431f950b2a835543eaa2fd50f485ea863b3e1ddf10185aa8612fa0d5ca550c578c1a0972a185f887f942ba615950ef282f94171216070683876ec3cf60b47058b83414d14315e30659522862e0e5a810f83542863fca1d9d0bff8577417ae16f70fbf85bfc10160b7927c051c863ffe0aed139c85a72d643080104e996484fa420bd304688b132fa43080104e987ffcc2421fed05708b13417a5452185d48250c2fb159218ef88274ca4421ffeb890da8843be1512185f085642c2431df104e987ffc3fda081d05e9878ec2e760a0b04458272c3d967000b510c232c179615c90684548863fda081d1d04508863fca1d9d2ca087f7417ca1d9306338d8142e8944218b3187d4af0431f59230056086190e1e9911ae520863be217e50fff85bb415da0d0904f093504132a1665063482b443d8147c185d282652f7831df10fff85a74103a1fed06848d06411a20ae10b2457706594e086906858296415967340b2e0c252c125679c1862c90a0414b169c18bf9877cc196571c184e187f72a383273315769b30462e633ad19be5bb062fca1fe50ae985ffc7d4e30a7057785a7c2bca08d50ed283594132a0cb326a0859cc13c96cc18ef885f942b3a1fff05d28b29c2f520d0b052c82b2c3f9609eb0fcd834ec12560d2b1e939350414161e0b06848316c14d616ed06ae936042d397341849585cac1416170b060589b52ba830cd1067185fe29a831df10fff82b243d9209c920c085a72b2831d9d0ae98230c15863244a8a0cea443ecd614185f88581c128e08c705c4823e47ee9764185f88574c3ffe091d0ba4829cc3bd96a418ece87d9c11ce1dbb0bdd8219c2e8e2b8d0fee5b1063b3a15d30fee8ed34688a0a66a220c316c2cb6095b05058342c1116094b056587c2c48a97f81843297e062dda1648b7c0c23ec2b214f818ff2876742ba60c43052185ccc3e66158f0b5187ca4114a2de4b1c0c238c109943818ef887ffc12960b9b24c0536062fca09d30bd283344132a17f905b98338c409149818b4e87dc42ee21e511ac4506063be217e504e987ffc1a3a16ed0576899e41a11468186238291cb5031dbb0bdd856ec2c0e0cfb134f58a066c5217e4a140c9bfc10017c8184be83162b9030a0b06858232c3c761f9b3100592063fca08a506695e2062fce08173440c76ec10f615bb0b0382bec4d3d40818ef88232c13367701068453c06731e1f70bb80c7ffc12623b66b380c5d443ee2164d18688352ad6031fff0b7683544149953018f6989a3c2da543018fff8302c12160a0b068582e6caa030d3b04ce928043d39790185eb85bdc5bca2be4a480c7e6ce203099d0f4e984063be209d30fff87fb4103a3e88a700c7b0c13462179127a598062f76097aa300c5ea478c97a018bdd85c9c13e96a0186858d5e294031df104e9890c43ffd62018fff8ad2477117c018bbc82112b8031df10fff8302c12160a0b068582e6c1596099d0f4e827b45dd170018b2483422a003086d1b9b8ccda80031fa90aec4fffe3e1a379e97ffc21b47f6d37ff8ad6887fc2c2e32670edd82e4c4a113dff8bf287ffc2be62cff04ca8c2e418b531ff942287f1a43ff15ad11c7885444eb22a5c937fc5dc43ee2172106608320245ff0cad0fff4f3fe41a23fb6967fcbe642b3934ff982b8567249ff0b9b0fcd8282c1a160c0b05a58ff7a5eff159d043482964187a15d895bfc23ec3df61dbb0f3d8219c2c2e16e71ed04e5fe2dc61e4c94bfcd2fc126e1edf040782cbc3bfe3d2712dc8ad243c76093b0b9d8282c3c16088b04a5831ac1ad61ecb155287e3c3b5a15bf1d5f8bafc537e303d1bf089a7c5cc208fb1cbc8f682537f1f670edd8581c6fc22de4975fc59ec3cf61e6718734eafe3fca3b590692858941a3e321f0acf4d2fe3fca159d04e985ffc2b5a086d18af825743b460ba30bd187e8c146e0bf7066f87e7414ba0b8f0f5f898fc6abe343f040187c9465be1dae931fc77c41816090b05058342c12960acb1a2f4d0fe2ffe355f04018cb7c3b5e3bdf1fefc20043ee217710ba88b32277bf094b06a58282c3c16096b05358fb7c3d3e21df0f0f87d443bf121df97f28cc7a7dbf173104224bb7e3ece0ce70edd821ec10ce291e996fc200446be094b06a585d2c14161e0b0b858266c1536172b062c8296474860c810598822841799235f955287dc4542e17709aafc7d6c19b60a0b0b8588ab262bf1df112dc8ad243c76173b05058222c12961ecb182f8303c159e345f8fb885dc41262285f86a88342260bf2aa50f8782cdc152e379f981e8d67c773f08670f33876ec3cf608fb16cfc59ec4d3d359f90e48c39c693e16e70f3d8867e3df6269e9f4fc9d1410d217989b4fc79241061269f860082fc4706a30c90ac882644767a0b889a4fc76743d4609a31ed08585c64ce38350edd82bf411f61fb5158fc33d42b21331f968b8f5c43b7616171ed08339c10f6291f84c38c47e5ce22b6705ac4f87e180216350f74881dc3f693a1f8600893643b39321f84008925c703e39cd102682a4c53ad381f8ace828f45dad301f8400877c43fca314f04aa8c7bc71de0b910f04823dc2bee1ff715a4822943c7632d5069b4c7be3be21fe504848275c106e1e3715a482294164a1e3b064b8215c14161f51116a4e3be3be21fe504e98adbc154a0d4f0b2f87d7c56ae16de95b7c7f945ade0b2f0f928b63a5adf1fe516378257c19be1edf12dc8ad24114a1e250592878ec3e1e171f0ef78282c12963f969637c7f942b3a2bcf11d785e7418ba0aff04c7878943e4a0b25054f87abc755e0c1e91d7c7f942b3a242f0f1287c94164a298f165787e7414ba0b8f0ed78787c755f) (ReplayFast.packedGroup 6 0x4089864689a7afe131f630fa957c26191a506120b053c2619321fdcbb84c77c411962ea111dc51c262ba608670533876ec10f61f67048b89904134543098fff8252c16960a0b0685878ec3f362b491b5a514263ffe08cb0f658282c11160b9b0b9d8ad243d3941098ef88252c1a960a0b0f058232c16360a9b068485a34d6015a0985f8820a417920d2cb904c77c43ffe1f510fb88252c1a960a0b0f058232c16360a9b068485a344ac158098bf2877143d8a09eeb804cf5c43b7615bb0ac88c47cbfe3679104c35bfc62d0e2ec904c35dfc63ffe31a52a5891fc64f4a17e4bdf8c574c2d4e16171e7c832cae7e357a104d154fc62fca1fb90bcc50fc613a61fff05e98307442994df18bb18358c852155f19d028f352cbe327c505b8517c62c420b70bcf8cb1e42fb159f18af28f352d3e371010fff527c62fca1e150b8a832542d2a2b4912dc878ec2e760a0b04458252c8de31ecb3d78c5dc486e21f70b578c24c458b20b710b0898bc616820c80a178c2e9480217cf18fb2896e2b9e30c0b0485933c614160d0b05cd82b2c1a766200bc78d18c4c4620a552098523c614c20a010630543c68c626230b078c2b242ee140f18ace85ffc14060b9d0b0153dc61a866280bbb8c2864103209e4b3b8c24e43eb1477184038d3e2f6e3159d167f8d31480a21753062c98dc6167a6aa0a1b8c20043be238e710d3834229ae33b79068c5d5c610027d51171a945c41416094b0bb887dc416624950a8b8c7ffc11961e3b122a82d2c1a164900a738c20042fca4c311e93896e4b0e20a0b04a5831ac2dd653b104ca82d4456920c81049d828643c1617991632835ac2df234feac38c20042fca096b0f1d8ad24d4a209950f75827ac3c160d0b053582d2ca7620b5104b883204143217990b7c85e12a763080106b8834c419020c690bcc85a1413f175b184008567411960ccb05658282c3c160d0b04a5824ac18d60d6b048585eaca56239c51ce68813410fa17bd0634832041a620d710b7c83112a563159d052c83164492e0a693c185b2c63ffe0cad18d2952c6133a1e9d0576891a4445158b185f187f72d16317e504e987ffcce62099d0f4e82bb4796a2469050588ca42dd63f08b398c5f943c2a33a4bd98c77c42fca1fff04ca8e7149a8234cd0684831a42dda23a8b698c5f942f520ba51a6682b8c2ff145318ec982d12f2631fe50bf38205c3b76087b0b038271c66c941318ff285e546fc220e5138c538c63b3a1ed30b6982f8c53c146318bfd8281c3b761e7b04338585c142e2150b118cffa413e20bb115c88b94442a14c319e93896e4492d54318fc985ec42e8944319b4487672f0631f0b0b0c8222c12b60d5cb818c5f942d8a15c504f7500c6464e0cb2bfe8c224419215fd18600876741ab20b590f8c85c644e9147d18f6985b4c13fa2da8b5e8c3234a0c25a10b9e8c274c3ffe099d0f4e82bb45ba15dd1848a85ecadba30c010ff28767447ce1ea3188b876ec3f8e17e71e1b831d410ea1ed30b698319c2cce0d35057e85f8c2f760a7b0f208331c2ece0be706a38568413421eb504918594c11f215e506a2533463fba0c170b7e829ec1b0e0d58bc68c7b0c10222bf4b468c5eac2cd638b8b868c782c14b550d19a9c87d6413b2460106708250ceac21590bba8cfe0418015751860082fc42ec21f610b4856d463b3a0b5919f88eae2e6a330592e0098d46173648110fcd5f5462fca1e150b8a8ad244b721e3b0b9d8282c1116094b34a8c7b2c48a9495185a883202e2a33c190f6954546169661519fa885a7282a317bb0f835f9463be20c0b04858282c1a16094b056585dc41a120a3125285a946882217e4a528c78c471ce094f17ac85b4c44ca1f44ae28c20043ee23ad50bb85d1463fca545184528bffac8a31df10fb885dc41aa23588b428c309c144e087b053d898844c0940518b2d830ec59fe1f52b7c8c949c2ffa1ffd17e655e46184e6791843d82bea8f230c01190882fc2b7230c010ece857543baa1fb4a9c8c57c47d560904a1c8d66443fb60a3b0b1d8282c2e16088b060585cac3e9679c0acc8c7f942b3a1f530ba98598c167a17630b0982964641a1e4f39d087dc42ee2094f0b28828c4184a3a0d0b825ca46640a0b46a948c7b0ce92162919c1a856428523159d04e98316c3c7640e0a648c2d8c3ea57491840889fd4187164918ff2859547c0230f5041c5a2462cb62cff16535c2463fca1f951f008e9142b717f11862d8282c44d96f119e6687d2a9e230cf10b2282c12ae231727057a59c4611f630c8a388c2fc43ece16e70edd879ec2c0e1efb3188cc324171143118ac89f44652aa1726ae88c20042b3a090b0b2d832041ad20d5ca288c274c3ffe1fdb061d92d8414160d0b0f1d87e6cd5c20bd2af08c23ec3df61dbb0f3d8219c2c2e16e720b08f682b42330e73e08876ec11f61f67134f896147b417c118b038585c4d3e2ef51ed05d046177255e0aa08c77c4bec217e4a208c26544b7216eb04f59204614160d0b046582d2c48a940118bf282ee495c15fe18ff28585c162e1dbb0f3d85b1c1a0e3835046a56f8613a61e1305e9878ec1a76173b05058342c1116094b04858a692ebc33b310b51557863eca5760b2f0c567413a608cb056587b2c14160d0b044587f6c2cb6173b0ba987d4c9dc30d6330705db862fca09d30fed92d8414160c6515bc5ab862bda169ca570c5f943eca5960a970c7f941aca15e305825f3863fca5ce18f94833c2d9c3163b2a708222c3e9554e19c7389e9ac9c30bf10ff2823542e8a09651da0523863fca080b05c18334ac1c317632070c2f4c3c260d5cafb0c7f6caec20a0b04328aee2aec317e50fff830ec96c20d0b0b14895a296c31df10bf287f6c18760a0b06858232c13d6203114885d586f4020cfaaab0c7f0417d165618593979842e4d7961858985d4ab2c3099512dc827ac6dd23f96a8b0c30042d420958a0b0c76741a067060af30c76ec2f7608e72d305d98611f61efb0edd879ec2dce5a6184338585c7c027860b930dd1842b761fbb0edd821ec11f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175d0fe985bfc10160d83065187d9c11ce0ce70edd85eec10f615bb0b9385e9c13ce0c27040b82a343ffe0cad0400830043fca30d51f8b9e96414de5ba9042a92f642f5a15ad13269d904157e1f510fea878d4d712263f0fb88790419c20d4b06108782c19020a8b298c52f663da626e9050954f663fca1d9d0ae99ab6417ba17dd04318318c1a6616370bfb82ffc10160d8305469bb64165a30d51f8b9e964e552096eb76cc234c9db317e7040b876ec10f615bb0b0382bec81116ad985f887f942ba658d906b687db416fe080b06c182a3445fe30d51f8b9e964f1b34e010637563663fca5f59040585cbc3e7e080f049b9fd66c2d269e8afacc20043be2159d38ac82ff445fe4441186a8296418b20a690634835743c320c8106058242c14160d0b04a582b2c3ee2177104a887be41a120ac935285c56618021d9d280c92e643d5215a9117f8c3547e2e7a59332cc293c8cb3081127c45e9662fca159d05d285ea449aa6a51362c82964983239ccae2cc91d413456c598ef885f949ce275b104728342412a247990bcc824ac1a560b2b0b958282c3c160d0b0b8582eac14d609eb0ba58c0928f330c8504c2827e4578a0d70a5ccc300417e21fff3d4c82384195a30d536f482a34a5526cb10fa88c6943ee2094b06a58282c3c1608cb05e582eac14d616db045d9b4c42f2e78d11eda94504bfd17a9986009a464148216810fff832b461aa6de90f3a87c34da321f5118d287dc412960d4b05058782c11960bcb05d5829ac2db608bb369885adc7b6a1f670473876ec2f7616170f838291cbfd25d19380c8c8d2a6330c690f6058c662fca1fff0bd297e02ba33081122a45b4663fca7571171a825dcc6a237ff0f129a624176d6919b4f485f943ffe25f5043782e942f520cad0ace9110461aa3f171a6a9a9446a6a0a59051e964a43e5608ab05058342c1296090b1fcb9a34298330a3d3468964a41a1608aaa20cc7e948e4178198ff2878942da627d70f695c0662c6a1de8a80cc5cbc3e7e080f049b9a7a2bfd31df10ff28274c2ba617ff0ed282d94d4a20cb326a08e7142ce60d090ba188ca417a60ce331405b7a63c760d3b0b9d8282c1a16088b04a58242cd2a169e9854698f2293d31fff0556965a2a3d315d30b238585c80617ee99c1a8564413220c0105f8877842fc238c10f205eba618021d9d0aea877542faa0a8d05da87f1c184e1dbb043d9efc419ce1ea2aa74c5ffcf1d164e985a9828f42ea578e9841182ad42c1968e98f3e82ad291d31df104e987ffc143a3fc8a074ca99c3ea57f698b1087e82bed3159d04e98244c1626576985e98798c1ab94769b3948316c2cb6095b05058342c1116094b2ab450da68b522cff0b2d8256c1a16088b2ab4c2b2c3e167ea8a2b4c56749dc209d2acb4d1104dd51696985a59faa292d31d9d0f818260c3fb96169864187c8c1646172304818ed329cd3094b0ba587d2c641a0a0b0b858222c18b6172b0b1d8b3fcae516269967f87e6284d30c010ece8f0a42f6a0935069a87f743c8208fd0fbe82ec44aba092d067c8253416096069964288c242be23eab0600876742d6a1eb50fee879043fc62398add4c30043e0e0a47051c820e42b821de8a1d4c5fec8c621dbb0433910c29b5315d30b0b895e4c28165a9baf08581a8b5367293670952a418b61f530505824acf95161a98fff822b44a4d7ea98fff87cb4f5e16ea9967f952a29d531df10fed858ec1416088b06058232c3e9662a90bb85caa63d8673f0a954cc994e6a162a98f18971441a117ca98ace8296418b20b3d3f88918a2a953159d04e98e954888217530fa985d8c1ac60d5d04be8784c5b2a0bd2af94c282c17561f78a794c7f8c2dd215bcab94d18a418b167298ace8274cd9c21f530ba982c4c12260d5d0f3182f4c3c760d3b0b9d8282c1a16088b04a58242c8de179298f61893d2b253159d0f1e8bdfccee21798a894c5a1c1b0e1dbb053d8581c180e37e10af85d8a6f1e21fe4ab14c316c99e2165aa314c56743ea663710ba95a8a65e2a22fca514c20043be217e50ace8274c2ffe0bd3048982d4c16c60c03045a82ef42f9a090d10a683484199216e50688580a615322e70a014c782c2b357fc984e987ffcb5120b9b05059f724cf931dd33c648207455115bc98626821343ec616d0b9e4c7f941aaa3e60b1e4c7f9416f275c8bee4c274c3c76284d26e4c244c17a575c9ab6487f92ab9309d30fa985d4c12c62e04ace4c7ffc126238e7040e8252c65e215cca0e4c7cdcdf22080eaf64c20d469996ec98fca859541aaa5ac8ab64db3246f3e1f950b2a96b263eaa3e0117ea8245c162e087b0f3d87eec1a0e4088b664c7f941aaa379eba64c274c12361e3b386482f4af1931fff05768258c6112169cb864c7f0c1a1950c98ace8274c1816090b0f858282c1a16088b0fed834ec12b62cff0fa985d4c16c60963207054d2616c60d5cb1a4c5f943ffe0d513fc05752618021d9d0f208eae4a2c15549ae249d924909145498ff2879e43d86338d1f065252618160b0b12dc8282c2e16092b0635881343f5639c4bb24c834463fe2ebf21249e926e4920c00ad24ca9743d46162323845c92610ea0c750f5a8af2284931fff065682cdab8931fff065682a5a989308270bdd85c9c154e09e711a282bd2b0931fc71cbc897a290931fff065685cb4151d604984c68a5fc603d7f898fd689ba2bf1317e50fe29edc29f131ec3061c8bad47b6967898fb182d4a8f131d930ba25ee26e74252b0adc4cb3fccbc16b8984d1885e413e973899cbc87d9aa7133db50fb38339c3b76087b04338261c7251758985a99562614d61e0b041d51626175a50f0bcc4c2d6456ce0d58b4c4cfe5c1296718985059462611961e3b310050626f1a21faebf44caed412095e8984638331c3b7617bb0b4382eec689146898ae987ab45bc15a898fff826743d3a0aed0b7696482c5130acb0fcd834ecd3e15c898bf2832548fe14c89862d8596c14160d0b05cd834ece7a15889848588404860148898ba88f8d2e1130b590410998043d0d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed2b2cac2fc48e220b89238a8268ad32b1df105f885f943ffe09f30f0a85c5456923d2712dc878ec12760d3b059d85cec14161e0b068585c2c11160aab0ef58326c15b615db0ad5835ac2f56165b1653832ac3d961779308a8253cb22a0d090464954548e2209a3056194c5413a20b89238ac581c3b7608fb0fe38564419ea0c74a98ac57c42ff608070edd821ec118e51e9131083512aa2b1fe50aca9ca8413a25390ac8ac5e24e5421fff0f3a85bb4dc2961159a7f8c59c739a1f5917bf5b8561002159d0fff9b05462ce094f20b285b3c2e5a7a6504688320410321e113b3282ef415716c158ef8856742ffe1fff0fac8bdfc1aba0b43102685bb469fe0bd904a787e2482ca526537f2c5cb42d9d4fe585f887f94fdca1f570b3b87e7c3fbe1f3f0bf7822941b06086d0f9482de4151a5b910fe38309c144e1dbb043d829ec2c0e0afb0603826442be209f105e48d902fdcb78e505bf824dc3dbe16ff040782ffcf5c946e58f868bafaf5cb1fe52d72c2de4d5cb0a8d2572d8f24a0c23e80a972c5f9413a609951c5d8319412222c591cac82f4aa9cb17e50f0a85c54c09178e58ff28229410167d650f6b87ddc3f7e097f06c1821b43e520b79054695d965e6e27f70433876ec11f61fc70fb39cd962b220c7531b2c33d4134543659d1787a8afacb0bf132b28262417ae16372ab2c360cf749656585f88574cf8ca16a50f52821dc1abe0adf06c19431282cb1f9338425f9963e6215c8af32c2eac12d617790bc25d9961056092b1f4f8e7347d4d7a658ace94994409a163d051e87932a4cb08690fd4830d472fd7c6586c1821b4a8ca7ba50bfb99192a8cb0a8d2b7c5919618020bf10ece8574c10c6091f103285f9c142e1dbb0f3d856ec2c0e0a071bf093c92af4b1fe53b1482d548b117ba5854699012b74b0a8d1e7f5ae963fca17ff04ff87f5c13ee0a2f0baf878fc18fe1f7f0b0f857fc164a086d23529669618020bf10ff287d54b3421617048b82c5c3b76087b0f3d85fec3f760d07279251a96954a6aa53c5295292d54b088d280052a963fca1795052a82d546fc220e53c988341ca94a24451d1b552963b3a0b030b4187f72f14b0c0105f88219c14ce1e670edd821ec3cf617fb0483859ec9e4b09f10af8827443ba23370a392c5f943fca1d9d04e985ffc2b8a0ba50bd49cf1417fa2ca7052c8342c1a563d27069d8782c3c2a0a6b2be2827fc3fae09f7051785d7c3c7e0c7f0fbf857fc114a086d058185a0c3fba086705338799c3b76087b0f3d85fec120e167b1bf0857c4b6f216510b4f85fe419ca0ce305e95a09611f60afb0edd821ec2b764770a012c300417e21fe50fc8821442fee4104abe2d1f141b06172ea3e2c360c3e7e0b7f049b87b7ca9f173c585f887f942ba617ff3962835b43eda1ed70fbb8773c3fbe0c7f05bf8202c114a49492efc821b4151a1f2905bc8bcdcd00a1ed30495834ac2cc60a0b0f05992143e5616ab28685cb1617e21fe50ae985ffcce8a16a50f528255c10ee1f4f0fcf8357c2ebe0adf0f6f8202c114a50c5843698316151a40c58ff287ca416f22f37046a89fdc72f216c6b3a2c7f942ffe604504ff87f5c13ee0a2f0f1f87dfc2bfe08a524a4977e410da5a45044687ca4501a2f371b9b85b4c3da678191e1b8c2dc2d3e1dbb06138d4e42b761607043d82bbc15f60879134f569163fca17ff0fff87d54b3421617048b82c5c501a1dbb043d879ec161a17fb0fdd8341c69f216bf0b969a0146e726288b022c7674cf0a15dd0eee82f5c2dfe0a8d043695be2cf0b0c010ff287674a10a610505c087b742e5e080b045292524bbf2086d054687ca4cd0a094f32428598c40ca17e7060b8285c3b760a7b0f3d8771c144e0a07043a827c42f6215b4b342c77c42fca09d33402824ac1a563d2705058782c11ca0ce50465878ec14d60d092ea082f4ac90b68d1195c8342c49aa0a593bfc8e732e10b68b92a185421618021fe50ece857543baa173f0f9f8202c114a0a8d0ff28574c92925df9043682ed43f8e0c270513876ec10f60a7b0b0b8339c182e1ed3288287dbc18f209a30f5187ecc59f151059a9c96012c20b0a8d37025041612ee1f2921d485bc2dc0b1fe50ece8574c840a08630631858dc2fee0bff04059920416f27880b102c21b45e6d42058ff29b014a80a080eb602c7f94c79209372a02c202cc80b1fe505bc9d142f00b76f90ff256016b7f26805840085e6449aa0a591ce682b8ceff20d0b0b358cb5cd1a177f98bf2822ac3d5609eb2c9482652b7f317e504e9824ac7a4e32b9050585b9419c62b78aefcc5f943c2a2b491e93878ec1a760b3b126a8296414160d0b0b858e73415560c6b0bd5832ac7d8a2cd70fbc5dbe610167450ab7cc7f943b3a15d306218290c2dee16ff04058229411461f670673876ec10f616071bf08ffd2a9f30bfd06c1963e4c3520bfeac7cd23e4c352080ea47cd43e4c35216fea87ccfa0410ce0a670f33876ec10f61e7b047d8241c2cf61fe505bc98de2b6f30bf10ff285894422973798ff282de44d3d6379854689a7a86f3159d04e9939e43b4617a30fd187e743ffe0cad0fa887dc41a961e0b053582fac15360bf90b268293418d23432a73cc7ffc93d20cad353c599e62c0e0afb0ff2859e4fdd16a79986a9b7a491724278a93cc5ad4e3821ef4a13cc79d43ffe1f510fb890c24db7217ed0400877c42fca09d30fff87d44634a263f0fb885a7412960d4b05a582bb42dda0a0b0f058342c17a608cb05e582a2c17161f6b04f5834243dca3d252a5c5b6e6d96208010ef885f943ffe1f5118d287dc412960d4b05a58282c3c160d0b06058232c17960bab058d82a2c17160a6b0fb582fac153609eb13149ecc4102a17a50fd28342475ca3d250b4e952e619020c692f6492082f17320d1285c562e6182e16d2b45cc89942da548b9986a8fc5cf4b150b985f887f942ba673390b52856943dbe080b0fff8360c151a0cad1b568fc5cf4b24188b99cc7f943b3a15d329ec827742bba1ddd06218290c2c861e430b9982f5c2dee) (ReplayFast.packedGroup 6 0x5d6d8ff2949b4158a0b252d3685ffce2da1d8f050782cdc152e5d8cb8b6c5ffcccda0c570adb8587c143e1e4f0bf78247c1b0669e8b336c5f94174a70ad21bc569b62ffe0c7f0f47972b4103d526d8bf285ffcbb5a1ed70fbb8773c3fbe1fbf063f825fc3d1e17c52e568207c1b0653ad0ff287ffc195a47f12846832fc16f20a8d2bd6cea3ccf5b7a4923d6c7f1c144e1dbb053d8219c182e4e30a9d6c2cb48fe215ad2846832fabb5b0c010bf285ffcad5a0c41052085bdc13ee17f7059b85f14b95a0d83212491fc43fca508d05bc82a346ffe0976ab56c5ffc3ffe6f8d285692ab4195a1d8ea556c7ffc855a54ad06568563a855b1fff065685e3ab95b17e5057c82e94e15a78b8aa56c360cd15a1fff0656962b6191e5ba4b456c7ffc195a0a0eb856c5ea4bbf150ad8bff95cb43b1e0a0f064785e3c2b1e0d832dd255cb62fca17c53596878542e2a33a4b596c76742ba617ff245c99134fc5a15dd0eee8310c14861f7f2a96c360c151a08a30fb385b9c3b761e7b0add8581c3df65a35134f5f8b63fca159d0bff9d73413fe0a2f0f1f8587c9f9a0bfd2a528b29c10ce0a670685876ec10f60acb0fe582bac13d61f9b069d85b1c120e09171c1a8dab4bb822ced1f538357415de23f5043c9bb029f9b57cd3be6c2c34d96157cd860087674f51a58491c52938c42fce1dbb0add821d418ea1eb50b5a87904166a1fdcbae6c76742ba651cd05ee85f7410c60c63211a93b6415a551cd8546826346d5a508d06c195b343c9e17ef1e7f55b3618021fe50ece9293479fe09a90ad4876a42d9e0b790bf28574ca69a17e7040b876ec10f6164704638229c2d4e1617067387a3413461ea30561832cc2b260cf3119389b44168a164f05188253c3fd21f650bb88f324bcc9534d840085b4c3da6161317ac8598cbc9a594d0fb8835442ea27e510640565362fca094b20848282c11ca1e3105d5825acf8015e4d8ef8834c4143217710bcc8252c82120869050585fc462494a4d860087f943b3a15d50eea8577c176a0b793d748289c2bc67150b226c30042ffe1f81042082f5c3fae163706c19c8d4151a508d1bff8235adf1b17e5059692e34152e17c523f8922e42b5a508d046b52e362ffe498d14629d6343b1e0a0f2ec6c5e3c2b1e0d8324465d6362ffe47f121bc9aa342c3e1e4f048f97232931b17e5057c9aa34bd1a17c523f89da32bd1b17ff0ec785e3cf919768d8ad69ea34f91a508d04df5ea362ffe508d0b5f5aa362fca158f0be2856b4157e49f128465f236da1a5c8d86c185f94911a17c50ad69dfc4161a47f128468577cc791488d86479a7a2e11b1f310640542363be209d30fff8dab449fe263f2d448ff7c12960a0b046582f2c2c560bab04b5878ec2ef217ed340685a742e62620cb686c77c42fca09d30fff8283c2f8a15ad0b67927c46d5a24ff131f96a247fbe094b05058232c1796162b05d5825ac3c7617792a068253c2e6217ed0b4e988362dda0aed20c08342417a61ec906498fb7aa81b08853406590363fca08d505a28c8142d8d680d8400877c43ffe17ed0b4e85bb41a124d4104988f494ee120c810fd4935c4a7e17bf58600876742ffe16712392924d4b5ea1ea904d4876a42b2e08b70fa78773c105e0a2f069782e043c9e172f389a85f9410da0d8327ea85b14129e1fe50f9482de4aa2a7d55266a96752b5eb1fe50ece8574c2ffe48b53c7a82f741a660b330b1b85fdc13fe080b04368360cc8c978f5b47a9ae92b1eb086d2cd25a3d63fca080b27ba5c3d617e215d30b5287a9412ae087706af983129eeb0a8d363a830042fca1fe50ece88344a14256750aea877543eae16770fcf87f7c2fde1f6f06c1821b43e524fd505da85b14184e089f043d8579415f609c73eaa8264411aa1f1104b29b0d2aceb0bf10bf28574c1b06086d27ea85b148b6a64050b5287a9412ae087720625b1d617e215d30f1c981d42d4a1ea504ab821dc3f3e0d5f06c1821b481896075a8508360c8f697fb5860082fc43fca17610fb09c8d43e521e90a3dac30043fca1d9d0436936d42baa1dd50fab85e043e520b79342882ed29b6b17e527ea85b14f74a45b58ff287b5c3eee081f064f87ca49d6951b58ae987ffc123a16f50f7a831cc3bd94eb586008767410da54b50edd85fec2fce16d30f6985e4c17c61fdd0f33879ec2cf609f10af8876c44f3954b58ece8219cc40a16d30f6985e4cb16148b58bf285ffc3e7e0b7f049b8347c2bfe1edf0b7f8203c17fe4fd50b629acd42b3d5b358b7685a72d66b1fe50f9482de4151a2de539e48b98417e21fe531e48fa047fba3abd0433877943b76671105c4524d651b21fe4b89ac7f942ffe0a2f040585cbafc6b15b123c8578d6161a2724b71ac2d1c2e8e1dbb0bdd856ec2c0e1ffb1a7c568d63fca17ff05bc87dfae46b1fe50bff82de43fad42358ff285ffc16f209feb61ac300417e20b890b038241c1a0e1dbb043d879ec2fce0a67058b87b4c746e0805050285e04b3a94fd5860087f943b3a6ba527f287aa4135215a90ed48565c116e1f4f0ee7820bc1a5e0b810f2785cbc1a4a080b06c1821b4caa959d58ff28574c85aa16070f038341c3b7617bb0f3d85fec2d8e17e705fd82c5c11aa16d30f698dfe4196616050ec9829c42de142d585f887f9417120965286a533563fca09b1386a8231c3b7617fb0b6385f9ceaaa16f0b86ac26c41a8950d585f88574c171209d1048282d1c2e8e1dbb0bdd877ec2c2e1ffb0ff38dfe42de216d30f69829c42bc62f38beaac7f941aca15e33c9888192eaab08d50b0287b4acaab1fe50f9482de4151a69952b2a9d954cb2a0bf10fe485f24132209f1196c82beaecab5a553d2a559563fca09d104b294e42f4ab579532ca569562fca08c927ca8253c98aa1f650b2787c441322255504dc531562fca7b9504328f49c132a30a70b7587bac14161e0b0f9582eac12d60c5b0b5585de4c2294f9584d88d41413e157958ff28c32412ca2fd4bdcac77c42fca15d306848232c141616eb04ca87694683279312ff0859ccd142))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b056595402804736590bf25ff0e2fca15c523e05bf0e2fca0ba50ee287d44cbe20994a3e1c324c17a57bc38ae185dcab787168704c3876ec10f6086715d458f0e2fca1d9d0ee287b1483861def0b8f8261c5fca5e89043d8dae419ce2866a4e1d80a43fb971c3840087dc491121770a0e1c5f943b8a1ec52061877ba9d870a2106885db0e56926288ab61c76ec10ce5fd0a361c2c6c99e2171aad61c5f9413a6160b0485896e43c160d0b0b8a831942d760d3b1b265d30e2fce1fe7040b876ec2f76087b043387c1c19ce311f2da88268a818734490b8f5fd0e2d0e098706c3876ec10f60a7b04338339c182e5300ada1c248419016b43a3e8876729687090b350096222a687080704f858d0e111a4d42a1a1c7f942ffe0b7904bc856ba9a8717ff3f2185cbc3e7e0b7f049b85ebc2bfe1edf0b7f8203c17fe41438bc19a7a2fc871fe50bff8f364a10609ff0feb827dc145e175f0f1f831fc3efe15af0f9293e0c2de617550faa966842c2e09170edd821ec2d0e1fbb05339810c165a086d33c18763ac08717ff0fff8a0343b1e0cad33c153e0e3fca097938c155e0e2c6a4f08b3c1c5f942ffe0b5906ac9e624bfa23a1f0b0f85a7cb01242f105775760e180216870fe38f0dc16b20d59063a821d43cce1fc10ad08ea22e3076e8328c1de204a0c248830f6997a0e616e16d2b741c5f943b3a17ff0596856b410da16bf0ec7927c4a0c25a030ee287b142c3e169f2241876ec2d0e748385ac83564c90716e927845120e2b761607134f97fc4f31148838fe39a204184d5083860085f943fca1d9d0ae98202cd4061ea904d4876a43e9e1dcf0417834bc189e0d790f92879642d0e098706c3876ec10f60a7b04638585c19ce0c1704d187a8c15860cb30fb9833cc2da60b450596856b410da094f0b678283c3d8a49f12d01cc694beb96a03860087f943b3a777d0fab859dc3f3e1fdf051f85cfc13021781046e85b74195e0d790f9299ff2900715d305da87f1c184e0a270edd821ec14f6161706738305c5b6d67fdadc887f1c104e0c2705138589c3b7617bb043d829ec3cf61dfb0b038321c118e1de70b0b857ec3e0e174704e38339c180e0c1705c387a8c5ce20b5905f49ebf410da37e10af88781440c97afd8ae9953f419661f7306798cce42da60cd30ad683014140a1745153c831c2a9fb0bf10ff28574c2fa60d650af1923843da615ad0bd68594c3c8a094529708da7c11a9777d8ff2876742ba6557d06218290c2e661f3305eb85bdc135e08a306bc95e82bafb0c01043a831d448ee5560aabec7f943b3a15d32b3e8218c18c60d330599858dc2fee0baf06bc87c949db248e0a73ec78d417d1767d9bf098812acfb71bd353e87f94114a1f250b075a9f63fca1d9d0ae997ef411661ed70fbb820cc2c6616af0f47835e410da43651d479b744745e09a3046195ef43b760867266889fdabf7b55bd39de87c3cef7b086d387a55ef62d0e1fc70f7385f9c10ea2065123b8284ae77b1fe505bc91b94607a3fb704368583c166e5e1139bc556f617e21fe504c482a5c172e086d06bc8fedae37b0bf10bf287f942ce261dd0562877143d8a4e3d255e9ecf413120b9706bc9aaf6bc225750a55ec300417e21fe50fc88214418a21689055b82edc2b6e0d790ff28574cee7a3267279e8268c3ece6a410edd856541aca08c723c4832ca9e7b08c321105dcf62f260c9906ac91cf6540a1f44bd9ec7f9416f2633d04578de7ae67b08fb048398a42c67b63c9219ec2fc42ba616a50f52826943bde171f0ece8b45c5fca2edf1eb88268c3b7608c71b5c87f74117a0abd107a5b8f6c6920d08a71ec7f942ba608b30f6b87ddc2c6616af040f8327c1af24c3d0ad687e4c751e16d31aac8305a987b0c010ff287674bd122d171a248bf945dbe168704c382e1cf0c21ea30edd821ec3cf61dc705b382bec2c4e75dd0fee85e4c15fa0c990fda878d419ea1e410b48856441542179504625d77618021fe50ece82d74197a1fb50ada8248c2b421ea12cf8587763fca1fff2e6e87b5c3eee16af06bc87c94195a47f118d29cb742b5a5f5d065f5cb76751e5f5d065f9a474cf5a081eae6ec2fc43fca60dd0b4482adc1af21f25212491fc4634a5f5d04bb856b47f6d60ddba0e9117484ba63c8afaec20043be217e50ace8274c3ffe263f2d448d57c7fbe094b06a582d2c14161e0b06858232c1796099b062d878ec1ab609eb0bf685a7415da16ed05e98342412624d4120c0826547a4a080d0bfa83204429a15cd0449876342b1a0d5d06b48d6d43db22ccca12ec300417e21fe50bb087d84172e0d792f0885a4288bb0bf10ff28574c3d4a09a504ab822bc1af21f250400830043be217e504e987ffc5a2e22ff314e856b410be263f18d28ff7cb512094b05a58282c1a1608cb05e5878ec13d617ed0b4e82bb42dda0bd30684824c49a82418104ca8f494101a0ba50640885343bde09410b098324c3c82171f044c97a241689629d8ef885f943b3a09d30fff8c6948a3a263f2d448ff7c12960b4b1d178282c1a1609a30f518232c17961e3b04f58230c2b8617ed0b4e82bb42dda0bd30684824c49a82770904ca8853416de0ba506498288c3bde171f17f287f728a3b085f348e99eb43bdd691d8400877c42fca1fff05d29b7a43ea26a51345887dc412960d4b05058782c11960bcb0ae582fac9a82410906849c82415c66349046085c341869741d8fff832b4bbda1fe4a20ec2fc42fca1fe50bff87664f7ea45ed0ec48255c10ee1f4f0fcf8357c2ebe0adf0f6f87c3c101617c52e56877bc1b060b25054688bfcdbda5ded85bc95392dbdb1fe505bc9423410be15ad2bd6517b62fca1fe50bff923b42de61755389a933b413fe1fd704fb878fc18fe1f7f0ec7857fc2f8a59a10b0b8245c162e1dbb043d879ec11f61fbb06839df344d3d4ced8ff28202c3e7e0b7f049b85bfc101e0bff3fac523b62ffe5d6d0b9787cfc16fe09370aff85bfc101e0bff2bb6c8344cedb3fff1f408219c14ce1e670edd821ec3cf608fb0483859ecc6f1) (ReplayFast.packedGroup 6 0x1fff0f458272c17361fa10b4e835045692631918e458c2e10021df10bf287ffc15da16ed2b719582c2c4217310498879c4867a3d01068482e942e8208cb05658282c1a160c6b0bd588552ac17080104e99002c14160c0b046582f2c1756099b0f1d82f4cde660a21064082d0416e20d4b0f05829ac2fea17cd0ae68324c3b1a1f79110290cf280170c0104a59a0cc16e20c210b2887d443c821def05749fa22b7e70c0105f8962ccc79208510628829dc15ee0bf706c0825dc7e321fe50fff82de463fe7833397982adc6c2e0c0b0b058242c14161e0b068582e6c2f960acb069d8ad24f5e717ed301985a742fea6f32b979c5f943fca1fff0ecc87c945ce20b590bf69a3cc176e1ec50b98909ccf6664f72b479c767419324f3d04d187d9c3b761dc70433856d47ac14f738bf287ffcf2e6437305058252c17360b710b4e87d442d2a7633225950dce3be21fff0465878ec1a122b4906a885a745cf20b70bcb9c77c43ffe17f12559929ccece60a0b0f1d88ee4ee122b4928a894f8aece708010fff82e6cd066169d05108f664fcc94a7384008302c2c160a0b3b99509ce10021fff047682bb42dda1f1d37d99f6cc1816160b04858282c3c160d0b341985f2c15960d3b05109bccadf671d9d0b98824c4176e2329064c93cf42ce6338d32b091c242cea1fdd0b1a82bd2fb6708010ef8946cc1a1208cb06658282c3c16094b34198566c16e209213ae9546ce100209d325599f4cc1442091104069a0cc3d6e0a0b058c878ec87e247c305db52ace2fca0ae5047287adc16320bb6be59c354416e15cb38400858843ce20acd0640992ce3e820c4ca259c5adc3ed215b6ac59dc8d4aea208fb0f7d876ec3cf608670b0b85b9c74316f338ef89574c3ffd77338f059a0cc2f960a213f325ecce3ffe1f8b04258282c3c160b9b049d8ad242d397d338400877c42b3a1fff0bf8824c4e24215c9050587f2c12960b9b068582dc42d3a1d9b05a082e342b9a16d52da15d8ce10021df10bf2878542e2a2b4912dc878ec2e760a0b04458252c13961ecb068483544c6920b7106a085884190178338b438e5e4dfe16833840087a2c12966de30fd0580ce3be217e50fff891642f8a0c0b0b058242c14161e0b06858252c1736159b0565834ec5692169d0b768342412620b713ae9c2e342b9955d38b768b4d4830145d3b7699ee94bd2559d3a8e985d5c14ee179f34f45474ebda60a3705fb8337cd3d15ed38f3a9db4adda769930f8753b4e91e20800bb69c2fc43fca15d30fff82a34e32616a50f52826942b4a0957043b8257c10be0b793c6887ebcd3261f0f0f96820043fca1fff218492d0c48b208af0f928b45cc7864953314496a241a160b9b0bcd8262c14161e0b0fc58232c3e560c1b048d8572c2d560a752ca994f8c3eb268130fd085fb4a5c559538bf282ee4c8a54953840085f943ffe1ef304f9878542e2a2b490f1d824ec14161e0b05cd85f2cc4a60b1d2c909ac841aa245f0b129c20043ffe0a9d1194824c42b920b71051098bc2c8a71df10bf287ffc2fda4de3228498a24b5120d0b05cd85e6c10b617ab0b3585f6c14161e0b044582f2c1356091b0f1d82aec2b9615eb297299f8c102a0ae50fb28aba41a12433d0fbc8338c1aa21df8b4c9c7f94114a77bcb8c9c83443fca6a93274995144bd270a97059b98f229d271fe50fff859c4195a4b43254987c94c5256a938eeb96c8a95273617122c82e5cc7916293860082fc43b326abd1bcf82bdc1b020889059b825dc86124b432f089024a91270a0b0f058232c2b966e3ca049c20042b3a1fff0bf6958a49e464de32284903c4c5121e9d068582e6c2f361d9b05ad8282c3c161f2b060d8246c13b615cb0b55829d4c4261e393d0985adccfc61e0d05068aba42f86092106ae974441902083504718350c3e797a139eda820443ece3e990edd82dec11216213840087adc3eb2781306409a04c2d6e5bc31eda9ce2455097813840082884ddc568138400877c42fca0d4105a085d04c6920d09049882dc43e2a091504ec59f8e10021df105108244419020d0906a098d22a7c708010510834441902093136f1c2d0416e14de3840085f943ffe1ef30f0a8325456921e3b049d8282c3c160b9b0be582a74d5e22328b771c20042b3a0921221155b8e3fca0957043b822bc3f5e1f250f868b45ca71152e3849082832c5c71f0f379150b8e17e21fe50ae9856b4fe460ca50b52856942cae09570bdb821dc169e179f052f8257c19be7ea336d19b18ceac608af06bc9e68acec71d9d3fa18ea3cc3460b590ff38305c40f217bb053d87c1c144e5d7d04de831d2eac71fe52cb187ebc3cf20a8d28d15658e151a1fe505bc8ea3c82c670f50f875058e3ffe245906568302c12160b0b05058342c2e16094b063585bac1a761fab15a49e9248f5a1def2e31c5ea4df856c638bf287f94158a1e550f9287894114a0b25045785c7c3e1e1def05d085e8448b20c0b048582a3414160d0b0555831ac2dd608ab069d8ad24f1a21faf3fe19388c11ca09511e805b68e2fca1db932d19a28c115d65a38ff287c94f3470a8d2e519fd0c751e74c330d15468e745e3db4b0d1d760c72f227f6bf51c7f94894608af0f92835e4f5465ca331a187ebaf54717e52e5187ebc17720b6f05469760cfe863a8f2b615728e151a5d833fa18ea3c3b7608671c945128e2fca70a30edc9a28e3f7240a30fd75c28e3fca6c230f3c9028e151a78d0bf91c7f9416f25722b791c7c34aa914f238fad9720411b557238ff296e94164a098d359156c8e15ee379eb591c7c342ba631ff1bf4831d410ce47090b1a876ec2fa615930f7385f9c142608d2bc91c9264166d59238445879aad2470c9b054d8282c3c16179b28c45048ef74a0a96bf11cdfa460027a48b711ce11c3ffd4e238bf287ee4ac4717e504e982e94ff8617a9201185fe419ca1f5905e985acc8c017c23867282f4ab8470bb10f205b08e883a1faea611c34eced8574238b9a82f842de964238fdc9107288471621048685f3418fa2ee4a411c282c1a16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3f0b9f826042f0208dd0b6e98aec16f20a8d253d579ee6d0a0bf0b73dc26542bda3844bb3dc7f942f2a0a551bf09e4c41a0e24452344529ee3fca77bb065782e0c3e4a54babe3dc339c8e22087b0ad894d0ae8f71fe50ae985e5414aa37e13c988581c1a0e16d30f69876ec3cf61f67058b8268c536e1ea2bbddc7f941b065ebb04aa82294164a0c8f0bf790eec165a15ad235d50eee2fca0bb50613821ec15f60ce704d18250c4bea086f0fdc82e942f52441d122c8564418160ce13cf857aeeed760c8f275dc21b4900576bba4019aaec165a46bb8aef92d0c8612606ab55dc56b490054abb84c88c3246b8209f0b15dc2c343fca0d83285d832bc3e4a0d792a5dd6e44cffa1fc70613876ec10f616071c1a89202a1771fe50ecc9dcec191e08a5043682de49005773b8bf287f942f8a0b79219d9200c165a15ad0aef94cee9ed647f13a6550cee3fca1d950f1282c94113e17ef2dc885f943f8e0c270edd821ec190e1787067382664134625f5046c821bc15861fb905d2947a4883a1f6f3e7889162d4771d9d0ae9950ec18860a430b9987ccc17ae16f72a96530eeaf4216a2ba1dc2c344d3d543b85f887f942ba60d833db5829b41ada1f6d045982b5c3dae0b770fbb8273c18be0bdf0bdf879fc12fe56db0f478229410da20d1060087f943b3a0a8d0f948bcdc2da627f704338319c3b7617bb047d85fec3f8e0bc704c8827c410ea0aa10f7e830b42b694edb85ac9ad0c1ab156db8b3887f943ffe0b790546832b42fca665b38ad97224aab60cbf3a6585abc5a2e5e9b18d2898fc7fbe5a8904a58282c11960bcb04cd878ec3be21fe504e987ffc2fda169d0b7682bb4de664e01258d8342417a60a110bfa85f3412220c9304778327c2bca0b193f755556e2fca15ad21cd85abc9c020c6f0fdc949b2e2b717e50ff282b143e4a0b2523f885abc103e6ad90fdc9e362ccb717e52ecd90e6c2d5e17c5122c8302c12160b0b05058342c2e16094b0555831ac2dd608ab069d87eac569217e50ff293dac197e4e01063787ee48f361e2505928327c103e1f512b1151e6e751e17e527009e92418de47ad0fdc9718c103d439b8ff287c94cec55d9b8ff2856b4197e4f6b0b5787c945a2e419b25a190c24c336621b258d82dc2c3375e9b0bf25066e2fca6f1b2f4dc7b143b8a0c9f040f8bb7c68922fe50f518268c2d0e098705c3876ec10f61e7b057d8589c18021fe50ece8230c3fba17930b7e82bf43f6a1e35067a879047d321591055085e544e696f1b8fff9380418de5eeb310d92c6c16e2681b0f8e953aa96370801060087f943b3a0a31059885cc419020c9f04a08790411322e710b438261c170e1dbb043d879ec128e086706738589c3d4609a3046187f742f260afd3b9e89cd43f6a08f90bca833d4e011621b8400830042ca20b410fa883204103e0c210f2082ba43c6a0be138445a06e10020c010ef887f9413a61fff04a58352c16960a0b0f058342c11960bcb0f1d8572c3f3617ed0b4e85bb4de660aed0684828441442080d33f182f4c3d920c8121f8823bc12820c930f208327c113215e53f75d57c45ce15eeb8ef887ffc1816160b04858282c3c160d0b05cd85f2c15960d3b15a485fb42d3a16ed37998342412621ec92539553ae3be217e50fff878545692171d0f1d85cec1416088b04a59d9cc3d966f6b942f82dc29ed7245906058582c1216778b25a15edae3fca1d9d0ae99b6ac2b460863063182ccc186e16370efb85fdc3c5e08df069f859fc11fe7bab054697eac2f1e423535d58234c19a615ad0562825543e4a1e250592826fc175e099f048f85cc43ea27c6b05b88f2bc48b17c6b8bf29b7a4569243790fdc85ee412de16ef38358234c102e087b16c05c1ae2b5a74cb04df581ae2fca17c5122c8ff7abf571fe50452821b440ca17e70edd8581cecf97bab85968234cd75717e7040b876ec10f615bb0b0382bec846a4088b6d5d0b8c8b561d91044b85edcd3d145aba4d5859843e2e165734f4526ae835616d70bbb8297cd3d141aba755832943cae1fb734f453aae955609970f9b82d3cd3d146ab84d88bd42f5571df10684824c4e2414aaba9259b2acc55552ab866883422c5576ed3106882a34f00a5e92b655c7ffc2ce278ab059687cb410be6f22bc55c7f94b4560957043b85e7c12be0cdf042f927c4e9960b790546822bc3e4a658b18d2898fc7fbe5a8904a58282c11960bcb05d5878ec3be217e504e987ffc2fda764b2b719bccc15da16ed2e6e85fd4101a0bd30684828541a2a214d2ce48324c171a1d8d219e87de49e015a2bb915828dc17ee69e8b915c2a34f8561dd7057b98f22f8570c0105f885f943fca7ecb31e48214418a20a7706c0825dc93e274cb05bc82adc3e4a4fcb0f628771495794fcb98d2898fc7fbe5a8904a58282c11960bcb0f1d82aec3be217e504e987ffc2fda169d379982bb42dda31ff3c198203417a60d09173887b94dc4668f3064982edafd971fe50ece85d5c11ae723524f89d32c172e1f252ba8823ec15f61efb3b30876ec10f61e7b04338261c2dce3970ba65c5f942f8a36ad18d2898fc7fbe5a8904a58352c14161e0b046582f2c2c560c5b0f1d82aec171608010ef885f942b3a09d30fff8c9942fda169d379982bb42dda17f5040682f4c1a121ee537118224cb39209110b088324c1aba158d0640834642cd22ccd29f882782ec971fff24f885a7417361f9b05058342c181608cb34b45492e17e215d30fff9674c161a45d30b3896fcc2d4a09a504ab821dc2f3e095f066f8217c3e5a538b0457891641816160b04859de2e14161e0b068582e6c2f960acb069d8ad24f5e61ffea9c5c7f943ffe1d990f92835e45a2e658b0bf69662aab17177906225962e2fca1ec50ee290cf2b31708010bf287ffcc616428b20058282c3c76437315a485a743f360d0b04c582d2c16e20b410fa887e84867a1e21047297992851708010ef887ffc2c4217310498879c4867a4f0b05058302c11961e3b06408342456920d410b4e98c64709a179aa785c20043be2) (ReplayFast.packedGroup 6 0x963057685fb4c2a24050a36bc258c3fca1fff20288342c159609eb0fcd832ec3e5254d7366bc5b3c99af17ed057685a72a9af1df10bf28274c3ffe5f973e3d8253c2e2640d705d99b9ea81af1df10bf2856743ffe169d050e83424c5020a6504a18265413460d8505fe87d4ce7421fdb0fcc8282c1a7a2778a6abdc95c2d9e1dad0ff28274cfcae40510685834ec17a60d1304a787ca4bf2d7e578ff28254c16c64291050587ca43fb65f9704a785c4cab922207358b5c95e13a60913378b82f4a84af086d0ad68283c2d9e4c57a7b59d32ae8af176306b19915e2b3a09d305898244c740d68578b098254c9be20a0b0fed92684ff2f094f2fcbc5ec43e8a250504f85de5e3fca0a5504aa8e0d43e5216070507876ec48b20b4706058242c3e160d0505058342c11161e4f0fed834ec12b62cff22b485d4a932f0bf10bfd8201c3b76087b0b0382becc6216e978ace91a5c13a576978bff94c5c2fad6697867696a5a8d2f1713068995da2b52f1fff04ce82e6c3f360a0b06858316c18762cff35145b25e1756096b2ac55d25e13a66f1705e99125e3ffe09130ff685a74912f0b9b0fcd8282c1a160c5b3f8bc30ecbe2f2cff0ba95bc5e3c760d3b05058342c3fb6165b358b8b3fcf2c16b178ace8596ca6924050a98bd5dec3c6d63178bf287ffc3ca60a8d33739205cf22e1e97064b878a4aef579178bf287ffca1ce0c010bf2876743ffe08a90f54826a42b5215970b9b822dc2e9e0ccf0ae787f3c125e0cdd05079605c3c525c170b675f05e48b27ea8ae0bc5f94afce1e59062791964149e1fb927b591072b02f1f4d04c69f99a902f0c010ece9379ce8a21597045b87a0417021edd3a3d9af9aafcf098706c3821ec14f663e72c5c5af9eb1ce55a70b699539cc7cf15d306738245c3d463d8f04d15379e18024ae70ece5579e17e20c4f0f2c944a42d0e098706c3876ec10f60a7b0b0382bec180e09910ac8827c4129235c0b373d4b9c91ce0c010ece9d14495cf15d50eea9200aa5cf0c010fff8565c116e1e81117f8283cb1ce6fe4aa73c21ec2f8e0c270ada821d2b1cf5f2720735a39eff860a4ea473c5f943ffe50e7abbd878a4b15940e78ff28574c151a1f2921b3831d4f8f655a704d185b4c15860cf50ac98564419663a91047d50d9e17e21fc704138309c144e1dbb0bdd821ec14f616170afd82bec180e0c171bfc9859e2b2270070af85f99e2fca1fff0507878a4195a0d830ad69da9c3cb20c4f0be282a34c4ce1fb9332c5899ee34e245906058582c12160b0b25a18282c3c160d0b0b8585bac19360b9b0be5835ac15960d3b0fd587c6c56922629232c8293cb74e17e712b39569ab74f1df10f6985b4c2cc6161317ac9ac041a124d410f1882114ff861778aad3c205c182e087b053d82bec19ce0a2739b25c69e3fca47f13f1390de4149e1e4f0f3287b0cb8b176a78ae985a1c3d0e098706c3876ec2f76087b053d8585c13ce0ce7060b87b4c6ff20a130fd982a34134564a7860085f943ffe0c41052095dec3c520b3705d690092814f0b9f0bef880c2be4f767b1a0891a242fce0a170edd879ec2c0e0a072f3d5ac9e2ba616070f038341c3b7617bb0f3d8311c3c8e0b17041c88c9c7d0965278ff2829e4c24d79278bf2878542e2a169512dc891649ce16127949483562824f60fb0bf25f89ec84617e4af13d961c3b396e279e1c88c24a94976278ff285ffc3ffe5d870ec7832b4b58e1db905ca87954cd8e4ec72b638302c2c16090b05058782c1a160b9b0ad582f6c15960d3b15a490d0c2fca1fe50bff85f149ed654a5058185afc2cf2087906338299c2cde0aef0bdd821ec2ece1717048b877c42fca159d04e987ffc3c463f690b4e82bb42dda0bd3068485b943f8609112d618e90471d20ab8a763c7f942ffe5a06ab63c9164868566c78bf290d0c2f8a7046ad63c5f943fca17ff262382b1412aa1f250f1282c942b5e169f0b0f87d448c8e0b0d33a391fc486f21fb90bdc9d32c2cde0aef0b5f9991c5b02087b0fdd8309cf49167478ef887ffc41ae17a106058242c16164f6b05058342c2e161d8b04a58272c15560c6b0b758326c159608ab069d87c6c16e22b491314878c49c460d090b7698c64189a0d750f705991ed48e54a4a323d0c24968620d72a235a91e10ce0a670f33876ec10f61e7b047d8241c2cf6743aa623d611c79b27846aa23c5f943ea21dc50fb85e11e111a5182ac23c5f942f8a77873823c5ffc870e0b0d2fc394cec2d7d5f87ac249be1ef492300111f45de1ea94a086705338799c3b76087b0f3d823ec120e167b3a1d90e1e968624593bf85761e3fca08a5364387ca4f30e4e86b2c3c5c0c3d061fdcbcc3d529410ce0a670f33876ec10f61e7b047d8241c2cf6088d134f53a1ead0e088d1b9b55a1e8d0e088d179b51a1e2da6206504469220c616d4a87979b97eac2da630b70b13879ec170e4edab643c7f943b720b552fbd85ffc3ffe16bf0b969e81c98460d0b059582dac8686088d0bf287f942ffe57fb04f8828c42cf208790b3782bbc920e0bfd2a528299c3cce78a5043d879ec2c3e09070b3d857148a0f17a92dbc87e643fd2169ea483c5f942ffe5001179b8a0346e6e78190b6985a7ce06216130fb287fa414897a0785869c81ab40f4343220e859e42cdd7207abfd857c413e20c013efd82a0415421eb105f89401c3b7608fb04fd95bec152278a53803c25241861500785f88581c10ce0b892a528252474626791054855fee2ff60c070503876ec14f61e7b04338289c142e54a52f4197eaafbf70c0105f899bec3b7608fb0bfd857c413e256fb06338299c3cce17bb043d879ec17f609070b3d87904b6f209c1387d55beea94a3c36b37dc300417e215bb0efd8581c10ce16170f2095294bf56767d1aa09e0642da630b706138289c10f60a7b057d8301c13e270fb853882f24152160fbab1182e942f522154afbdd5e94a94a4f7b84338d8645721577b860087f943b3a080b351d833542baa1dd505ab87d5c18ee1677046782e7c3f3e17df0fef830fc147e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16950b97896e41b06689f318b822943c4a0b2505078253cf24e1e4eb44fc21b4141e245933985427e2fca1fe521f787e542caa0d550faa9c4d410163e0105f987fcc5faa1fc50b0b8785c162e1dbb0bdd879ec13f617fb05a387b9c198e0be706839bfbc2b3a6a1f05079ec3c2c260b4504a78344c2e26626f3d3796cbc1aba1e6321c887d4c51ca2458b50fc77c417e21fff2df785b3c18a617ed05a28253c3e2648973dfb85a741a160acb04f58264461920b89046487c441a12164f05249008adfdf17e50fdc85ee4149e164f32488348ce1215bef85f898fbc10260d050ed69859ac7df09ad1a0850fbe2fca55ef0fe285f142e5e62ef0507557be2fca1fe5367785cbcc5de0a0f06c19095cc62e0b250f2791964149e7e270fdc85ea448b20c0b05858282c2e16094b063585bac3f566fc2b177c7f94114a0d83043698c5ad9df1fe504e98794ca25e09550eca82154f95e1dd30559981bc8ede0a0f06928793c1ac640510685822ac3d5609eb30d751dbe2fca7d6f0fdc85ee4149e164f28f4876ec188e3234beb7c7f94c4de7a6f3f37891641816090b05058342c3fb60d3b0fa9915a4dd2e1e4f06128253afcdf1fe50ace927a487221e4f06ae830942e26094ebd37c316c12b60a0b044587c2c48b265c0b137cb3fc2ffa0c5b052d8256c14161e0b04458252c17b61f0b122c90da42ee21e930f189623ac0df1df10ff287ffc912e7bf7068582b2c11561eab04f5832ecc35e0a0f230785a742fda0a1d06849cc3c1416094b0fed82d4c2ea60d63167f8793c12b60c2504458253c3e16470eb0d7c5f943fca0d250b128793c129e52912f1b87e94149e40230bd48593c3eb251e904ec876ec19c26f80be57c5f943fca09d3279796fdcf7ee0bd3068582b2c13d66a0f0507834942c4a1e4f04a794a44bc6e0ce5347353cbe2fca6b2f050796cbc3f725291052756cbea192592eb597c7f9413a60d250b128793c129e0d1305e9878ec1a760a0b068587f6c2cb62cff24d0564be2b3a66cf122c8b3fcb45d512f8ace9a03c141e7b0f0b0996b3ccd9e2cff2217928bca19224592d17d6f8487220d5ca517c5f943f7273cf05278282c12961fdb0fa98598c3f1a1f713bcb94a42885f09d30fff90fdcab9e73cf05058252c1736169d04b9923a417a6093b069d8782c1a160bdb048589164b7c25c510f495cf3e13a60c0b0f1d8916417a649e906898793c909e094eaae7da73c14160c0b214889164872169cf84e987ffc12560b9b0fed85a7412e60bd3069d8342c121624592fc459b3e2cb60d0b05659303ab59f1df10bf28274c3ffe1dd332a787acc176615ed20288342c159609eb068499d3c3ea60bfd167f9196418b6095b05278282c11161fb904a587c2c132a2459307859d3e3be217e50fed858ec1416088b060587d2c48b217711f2a93aa415921e4f04a79213c1329654f8ace9ee3c14160c0b04658316c3bb61e3b122c8b3fc93d267290f279c93c3ea60a3b275485c2c129e1e930b959213cf901724f8ef8856743ffe16630f319ba5c1aba094f04be9213c9cd226fb2bc785dc46b12169ca427c5f943fca1fb90bdc8293c2c9e1e650af299034d64e3834abc7d39a47baa4a8f0fb85ee3e2fca159d04e987ffc129616eb05cd87f6c2d3a17ed050e9623c3ea6166304d98358c3cc61e4f314783574685a1713122c82e84ef2e094f0b0594a443c160a4f0f2587ee42d62099505b892a3e2eca1651258782d12c51f08010b2d8256c1a16088b056587c2c48b243811fca89e242ee1588f8ef88b3fc2ffa0a5b0b2d8256c3c160d0b044582f6c15961f0b0f49834248e1f24592e285ec3ef7ee0d0b05659a83a961f72910b825cc3e1002159d06058592c18b62459167f927a42ea6083b051d858ec9d521e0b0b858222c1856172b0fa587dc42ee216b10b908216456aa1e63069e98a028c1f09d30f599483c16a56a0fa6078b3fc2ea6520f8fed858ec1416088b060587d2cb01d4c0f862d8256c1416088b04a587c2cb01f245915525a03e3fca56b7244b96fdcf7ee0d0b056587f2c3d7662010f94979dc9bee09632dbb5efde2cb67f16adfbc78ec1a760a0b068587f6c2cb65f16a1fbc274c3ffe17ed224b8f36a9bef17e50ff28567413a61fff202882d4c1a161fdb0bc582b2c3f9608ab0f5582bac13d61f9b069d832ec3d760a0b31008316c2eb6170d167f978dc3e525291052796ddc3ba60c6504ca9fddc2f66169d06a1877d4143a1ff506ae82df41832161904f25fdde13a61fff068e856cc2bda45110fac82f64800216e0adbbc77c42fca09d30fff82f4c183a169d0b768342411921ee524cb85dcc13e2080d051890602b2ef17e5046487b94932e177304f882fd4146217ccaf3bc77c42fca1fe50ace8274c3ffe1dad0b6785fb4de2e4eb705e99d25c2dda1f2929488293c876e405105a98342c3fb6083b056587aecc5120a0b0f058342413360c5b06ad823243dca2cff238885dcc2b861dc305fa85a8c1aba09cd39dbc250c10d2158d0f9e50ede16c61d8d2adb8342c3b362815358b556de3be217e50ace82b2c3d766289068487b942ee61dc305fa83574139a4029052d53ade12c674b70fff55ade2fca1fe50fff8584cc46e1e4f0f9494a44bc6e0a4f0bd482e94f16e663706b19d2de80a20d0b0fcd876b4d9ad78b78ef885f9413a61fff3e9b8358c80a20d0b0565822ac3d5609eb0fcd832eca9ae7fc30b6785fb42d3a15b30af6857641a120ae50fac5f4de2fca1fe504e987ca4a5220a4f05d2984dc80a20d0b04f5834ec132a0d7305e9584de2ec66857322b85b3abc6f17e50ff287ee4149e1f292948598deb46e0d0b0fb190142b46f09d3069d82f4c12261dad0b67588de2fca1fe504e99875c3f7217b905278593c3e521e6516c09af5c10f61f4705638579c1a0a09050b318353411e24051040987d141a160ab304a7834ec5c096bd785f88b604acaa087b040387d1c2bce09f10af8834142fa22365041c8311c148e1dbb0bdd8581c3d8e2a7905c45875e3ffe4d57236b876b42d9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68e90ace70d062b3a0bbd0fde858337a83174f05af95dec2dbded41860085ffc3f026f9f0feb7d5063b5a9540daa0d5dec1afdd541abbd877fb2a831fe50b92a12034a83577b057f715063fca17ff04ff87dfc2c3e0d2542407a50611aa16c70edd8219c88626ed2d8a0c2fc42fca1fe50bff87ffc2d1209f704bb8202caef664a70f1482294166dce41abbd82dfb1c830c010ff2876742ffe1ea904d4856a42b2e1f4f0417828bc1a5e0cdd0b6785cbce26a0c4f0f929605b64830c010add8359c3c820a990efe709063f8e16270edd879ec2b76086705c3918fb58830c010fe38309c2c4e1dbb043d879ec2b761607057d82e1c706a2c14dc20c35549875d841928a8274b30831fe50b92876b42be1c84186138589c10f61e7b067382e1c67e1e04184b190a4340835969122c8302c12161f0b05058342c11161fdb069d8256c59feb980dbc0c316c3cb60a0b0b858326c3e36262905267ee07110209d2ddc0c21ec4c41db81860085f943b3a1ea904d4856a43b521f4f069787a0419ba1edd0b67876b50b020c4f0fe29da7c40620acb0f658342c1116165b3dfb901442e761613374b9fe5b0b031d990bc19579b7303175322b487d4b33030a5505827a6063b3a0b5906ac85ba44109f1818ff285895a901d181b868856ab23031fe50f9482a34f201c18184e982f4c122643f0df40c30041ab20b5947408226415d22800c740dd20c3b39f6818ba997da43ea5d681b274856732d03165b1080a1a034d03dc81167fa1a063be217e504e987ffc18b6165b05058342c17361fdb069d85a74103a1fed068482f4c14ca09632bcf82d4bb9030acb0f658342c1116165b20289efdc2e765f68ea40c5ec413e194818ece8b9c4c9060b58e240c76b509033f0516fcb02043fca1f29371a94afce27e9f00c440c2b2c3d960d0b044590144f7ee173b61807020614ce2d0927bd7fc06151a50a0df80c30042b8215e8cf80c7f942ffe8f01658082d7b1e031fe50bffa5c0596021efecb80c7f942ffefb016580821fb0e030a2129717ec063fca17ff7580b2c042efdeb018ff2a0c0596030b79312f62c0618020c8d0ac890afce7be0be12e11827c386032915358b60c063fca17ff0beb87bdc185e163f37df876e42eaa0b95062a90d0c12f208790b3c82bbc2cded9012fbd857fbb20317e50fff857cc3f8aba01057c82e94115a1df10bf28274c2ffe733f0fb1901441a160acb04f5834ecff8640230b7282b942d3e0bd3068485ec41566178904f88e9849b51ba018bff8587cdc7e7a3f0bfd87fec3b7617bb06438251c118e1e27045385a9c2e4e17a70400856742ffe23e133ff880c411960acb0f658282c1a16088b04958242c2cb6689120289efdc2e762cff0b318584cdd2e169f0bd8823142fd21f9905d4821a42e821f0506ae8320413a21dbd061096082cfff1fff3b3f82c3498fe1e8d0b869e92417fa51c10b3a9d7fc176215b117a8951faebff17ff3f7f834ecb7ee0d0b0b099ac5c125a1dbd0b8987ad47aaa169ebf7fc5ffce5fe0a0b0fed85d4cab9216130b4f824b4118a1eb50b5a87a62e5ff08010bf28567413a61feb060d82c6c18b60abb053a898a4cefe1f533ebf8205418ca08652a088aaec17a6770904889d3243f866e230b109a3a2ceff17e50ace8274c16c6096306ae82f4c852217c30b729b88afaff17e504e987ffc3ea64051041d92d84aec20d0b0f0585bb42dca0cbb054d8213417a61fd5055985ecc1286264cbb3fc567484be272505cd87e6c912e0a0b06858306c80a26b17053a8258c18fa1e7d1de8531fe2fa260692134551fe2fca17ff051885ec42d3e0cf90ff487d94120a5e6505d48282c12561f98b7dfc5f942ffe1fff36df87664d27e15ff0af99597c138a43bf0b0f9e8fc8c7d43bf8fff992fc115a733eb6dfc5ffc2b5e793f0bf287ffc2be61fc511f0946fad37f0d5d05e98770cdc4551bf8bff97afce67e6ebf0b0f57afeed7e6ebfb71f82234e7bd76bf8bff8587c847e088d215f85644a8be17e10ef0998faa57f08fb18849a092857f15bb177c876ec176215b1047d85fec8f3d64bf8ff285ffc12f2693f0aff908fc92d2287532938ba1411d215bb05dd8bbe43b7617bb05d8856c411f6177b23c885f84ffa1733f8bf285ffc3d2a0895101882b2c1a16165b329f9b77c2b5d653f8bff96e24f27f15ff2cd097dead27f59a12f1391622e27f16171b0c8b942c27f0b6304b182e6c14164290b71fc57c413e209d10ee8998fe17627e34a31fd25a4f3117a3f8add8bbe43b760bb10ad885fec5ea215f0a11fc5f942ffe1fff057c9a77cabbe166f31ef856bc3f7217a9045687f942ffe088d24419cf7cafbe16250b4f9d77c17fa6f86abefc5ffc9ef609f111f485ec417fa75df0b4f5cf7e2ff66881040358f7e3fca172513c293decdbbf4969044688fa2ebbf5b5f3dc45577e151a73c91bcf8c0f4773e3e80b4efc20043be217e50ece85ffc3ffe1f5d04ff825bc174a0c8d24509457c175e1fb90bd4822b43ec650c920288342c15961dcb0fe582bac13d61f9b069d9ff0cc4024d41068485bb419a263190b4e85fe415c20c1d0635829ac19020a0b0f059ddc418b60d2b313456d7e100249a139d087f6c10760c3b0fcc8282c3c160d0b0f108302c3e560bab0f1d85aac14d609eb064082d04824d515f8ff285c944f0a6e5ebf2fc7d8c5c5a2724b72fc5e0c18ea4e7d143a5597e2ffe625f0ad785a7c92d217b1143a835645df23a1eb12fc2a34e0bd425f8fff822b4cd2d5c5f8f208594417622044ba2fd5dec2dfd545f8ff287ca413e217fb0403876ec10f66678b82fc7f943e5273c916fc93dec7d022d18b7cfd5dec126d4f9f84c69d89aef3f1fa505e955e7e3ffe0aed2ecf51e7e18020bf10ff287ca42be2159104e0825248f21439fabbd82ffafb3f6e273b135767e1002159d0fff877ac19360b9b0f9d96a242d3a17b3066682134149a0ac1049e825d418695e9f8afc956243ea54e9f8fe185dcaed3f669f05469427acd3f17e50ff287ffc2de615f30f0a85c54192a) (ReplayFast.packedGroup 6 0x1fe50fff8247566221f29170aa4a44f312d5110b4387a1c130e1dbb0bdd821ec118e1e270ba385e9c15f69cc10ef6826443c8216750b88bd444ac522725571082dbc2e3e0b9b0fcd8217c14160d0b0f89878ec1576677f1c6264a4618021def584887905f1221e8704c38361c170e17bb043d829ec3cf615fb057d8301c2c4e09913fc482a8509230c3106787e24618021d9d05ac83564c05216a10fee82644af223e1ed848c78d417c2a0912bc885643412317e50ace8274c3ffe0c750ed687d8c10be4c232d44a47041a160b9b0bcd8596c18760a0b0f0582d4c3c7608bb048982c4c17a60d5d057687e94187a17b2d988c30042fca0bc504e2877bc2e3e2fe5231f85a1c3d0e1dbb0bdd8231c2e8edcc17a88c22643b620d44ea88c3004f31217d10f438261c1b0e17bb043d829ec2e8e0afb0603824141322159106788570415421e40f088c2fc42fca15d30fff9050c1ada0b6d0bb687db4139e0bdf0bdf879fc1512083367208794c2be623e114c285f943fca1d9d76b0859c4104a1f0d0f3aa178412aa0d55049282894103e0c9f49f0b9f8548220b270b93876ec2f76086704138239c3f6a1ea304d182bf463c1a411857a85bd43d8608c3480885a1c1b0e0b870edd829ec3cf608670ed38589de5c1901186008767417c21e4167f087f7410ce1dbb047d85c1cba920990e7f0c2a64136a09590fda82fa482a20826f3f0c274c3faa43096cb087d8c3ea20b710b98878c44c522b510b268774c19360a0b154464f8618021d9d0add859ec673a1dbb0f3d87b0c118617070b4387f1c3ece1e670fee87a8c2dfa0afd04ac955843f6985e18600856743b3a1fff048e91b0c9e4669232b14973c51ec2ace10b4387a1c1b0e0b870edd85eec14f61e7b043385c9c3b4e1627797087f54146a16350f1a87f743c8277f10ede826d41aba0875310d82d8c18da164d0fa6898a3e5c30c010ece87ffc123a0af50fda831d411861fdd0b5a826d418da74230f206b3861ab20801060090c24efe2272505cd85e6c3f360a0b0f058342cc4361f8b04658306c1236099b0f1d82aec11760c3b05b8829d42c42f7c10640898a412821f410f20859342e32677f047763d863b3a1fff048e856ec1776167b0edd85eec3cf616870fe382c9c134e0bfb0f538799c16b20d5946b087f74c0520c9904fe857f410e21fb5043a834b4146a0c6cf6b0c7f943d1e172554b0635863b3a08c304de82bd3aac30c010b8382c9c15ea16f50f618230c2b820be8ecb0c7ffc163648230b8d6a586180217e50ff2856743cea1f0d4410ab884197e4c232d448342c1736179b0bd5859ac16d617eb0b4d8766c2cb608db061d8282c3c1608cb060d878ec157608bb053ab028535420d5d041e82d8dff421f35046685b35ad020d53060a82454178a09c54150830f4103e0c9f064c91c858482be8110a687ed42d0e09870ae1878d43b76087b0add835ec19ce1e41055187a8c3b621da10f6187e5414222ae9192e823bbff4317e50ff28274c3ffee4a17cd083054122a0bc504e2a0a84103e0c9f064cafa042d0e1e8704c3876ec2f76087b0ba38279c19ce081356d082f4c12261fed0bb98570c15461ea30f6187e5464ba1fc304776b6863fca1fff0576879342f66165104a18350c13460c6f0b2a88c33f34317e50ff2856743b3a09d36da082d4c187a1e3d066687c4c12261f79064f82f4d9e824721040f8769418cabe8117f2831bc2d0e09870fee87b0c3ed21dbb043d8bdd460ea15bb057d87d54eea19aa18ace876743b7a0b134150b6d0416a6087d0fb185de4103ee741765060a862fca1d9d05e282714103eeca1864fafa045fca1e870fee85eec118616352b88792862b3a178d0ac6ba2841aba0b1306a982ef45661e8a18bf28567413a60b9d0b1e824f445fa0d53048a8244c49c9c0a1840085f942b3a1fff5d9087f550e42e82104b182bb4149a0ac1061a82e742c7a093d2ee888bf30e431f355c9087ed3764317e50ace87ffd4842832106ae82c4c3f7a0a7d0ba98354c182a09631dc688533064317e50ff28274c16c6b4210b268213417a6165130808244dad021dcd05e2827141462081f65a08327b724317e50ace85ffc3f8e16276120876ec3cf6081f0add8219c170e0bc548e082d641ab21fbd0601a9704743e0c9ed710c30043fca1d9d0ed69f88c3f8e082705138589c3b7617bb053d879ec2b7608670b938301c170e0b5906ac8cf24157a8221642082f043eaa9840c110c30043b3a1fc70b13876ec3cf615bb043382e1c93861e40da10c7ffc15da099d166898e03484309d30fff96a2417360a0b0f1d99f25d04309d305e98244c6ec188218fd687c344dd20a352624640863fca7fc904ef876b44ba21f55389f8f803bf8369230b2667f063e82164cf7e0cbe948dc9afc1c380820039f83080105a0992cbef831df10bf2856743ffe17ed6da0928a52b820aed183383574187a47213140820541a127aab59e0c2444a7c5d3c18bf287d8c174a0b530f899a34307831fe52f84af706dd926bd0eee0c274c2ffe1dd904ec876cc16858dc18fed972041875b5c1d2e087c4c4c5195c18ace82ef55381a5c18ace8274c3ffed68105b1858f41a26396104266a7062b3a17bd0fde82d4c12c63bd0e8e0c2d8dc08191c1b1448342c1876c1c18ba99d15c3ea5fec18f4e826742dda2ee8cf60c30043fca1d9d0ae995dec3d5209a90ed487d3c3b9e082f06978253c3c9e0c4f06bc82e0c3cb216870f43876ec2f7608c70b0b85d1d05820cb305f2914c305831fe506b292a837983577b0f6f773063c829cc185748b9dbd9831fe50fa78773c105e0d2f0b978283ce26a086d06c182de4c62d84c18bff87bfc13fe17d704fb828bc2ebe163f0f1f831fc3efe15ff0ec78587c10da58f53ecf603062ffebd40ffa0c5ffc11520c2f2bbd82cbbde831df1066485ac39e8317e504e987d8c16a615f904899de7bce8317e504e987c4c16a61f8504b19f08bb68309d30fa985d4c12c64dc8e5a0d7385168317fb0603876ec14f6086706c3a52034683))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e098f1d824ec14161e0b0fad8566d9be1a6098400856743ffefbf10ba987f6c10760c3b05058782c1a1608cb05e5858ac13560c5b0bad878ec2b960c2b0b558356c2db61f9b440485a74f7821fed040e8d015e7e276e12a088d06412421e2105ce8592416fa0cd1059c82da5bb8188098400877c42fca159d0fff834742dda0aed20c083424edc24b611ea68588415ca08b105e18320412321f3906ae85d043e8216d905b187cf3f7e31fff048982c4de7e216ed05769db8499226456f9f8c567413a622fd4b4087f6c107676e106ae8282c3c160b630f1d822ec9ee20bd2e6f8c56742ffe0c03322b87ef416a61d8d04e6697c697426abce2f8c5f943b3a15d356788310c148616f72d1abebc42b1e08256c18826bd23e3178370f8caf943ece16e70edd879ec2b7616070f7d90223dde30c010add8581c4d3e1e41067d82f842f7617270f7a69bc63fca1f5532d48df83f5e31fe52d1aae1042fcab2f1050f82f1523020bfd3f2f6cbc62fca1fe548c082ff42f0609af0fe2b3dc4157e73df0f94bb3c63b5a6e3ed678c300417e217e50ff2b7dc4158a08250fe282f14138ac0f1707887e4410a20ab70adb82edc1af25ce10bfda2d043b76086720b0783c686864ae4d078def0cd881c0f18ff282cdc50aa0d79708877dc63fca0b79633882ff54ee1cf71a61196a241a160b9b061d8282c3c76db40d3b8e37043ea617537db8d84fc4e49bb718600876751fa2c671045487aa4135215a90ed48565c2e6e08b70fa78333c2b9e1dcf0f4082e0419ba1edd46b883235eae18d71bb4f8313beae317e50ae9825642d0e09870edd821ec16f6160704638585c15f60ce71f008268c3d4663e70f6182b0c149e0cb30b398588c19e6164f05dc8e0d4132226210448833141192094f1a0c87d94132a38bb38c485bab8ce30c010ecea01c419aa15d50eea85f543eae16770fcf85f7c3fbe17810ae9879d4191a1fb50fe38309c3b76087b0b0385a9c2c2e0afb06738f80413461ea331f382b0c2b860cb30b11823cc3ffe383504c88988414220d2d0aef85fb43d3a0b9b05058306c12360a750f06601c618020bf15bd885d843ec2098957d8c5624191a575125d08adfb6f630c0105f8a38c43b221f910428831442d121e890f9b829dc2eee168106c082c24111289b10ff283234570a8db16c18bee04166e9fd10b128342c176e7bf70b899ac5b1b631fe56c18bee04166e9fd10f948342c19e27bf7358b85fec16261dbb04bb8219c3b5a37e8c4d8c7f94156e1e750f86a86c5c36317256098686c6100217e50ff28274cbd26098d2c4490c25b2c295311314b8ac412aa092505128ae0c2b6e0bb70b5b9511c3ec61f5160a882e95f7a20b710fa08282c3c622b510ee98aa23c5631fe50fff82474ac5269233bf889c9417360a0b060d8246c3c760abb053abdcc43f2a16550faa87fcc7c022b8317ea826442c2e1e17048b8345c3b7617bb043d829ec2e0e1687059382e9c2ef60a67069382d643bda08910b3aa3585d3023664fb98c574cf0660d597998876ec3ece3d710f518319c8e1217bb067987dcc150e0cc70ba28cce3e66308010f138219c2c2e3da1047385eec2e4e17a71ad4abf0419020b410fa0859343ec6677f0adbba6043d6d9531a6118ff7cb5120d0b05cd85e6c3b36165b046d830ec14161e0b0fc58232c1836091b0f1d822ec14eaf7c0e098c3234f9c217fb0403876ec10f608670b0b8339c4c898e3185f88574de8621ea504d285edc169e179f052f832353462cdd10457668c63fcad8310f87bee053fa20d0b20289efdcd62e1f630b0982c4c2e261def042f85c7c1a4acfd10bd885d14640a1fc6fa18e9f4414da0b7704e782f7d5fa216af0546aa0c43d1ed831a864bee048612580ed418c7f943e52fb814fe88342cf7ee6b17058985c4c197e0c9f67e8876b44282f180cfe8c7ffc3f365500d7e8c7665c221cfd18ed69f88b1fa316610f8b87a5c2cae0b57056ba9f477b821fe4e3e8c7eec1a0e269efde8c252c18d61fdb05b8877e43d0a0b52e5e8c7ffc3fd6091b04edb0d04156a54e9060e8283387a317ff0ec885edc16ee0cf70f7b877dd0781add1ec2094d239ba30bf10bf28574c3ffee1110ec485a943d4a09a50ad282d3c2f3e095f066f85c2418661e335e60857cc3ffe08ad0f29832357ea215bb0fdd859ec3b76087b0f3d823ec2e0e16870fe382c9c134e0ba70fb38249c3cce41616d68aeb43f5a39cd10fee6eb46131af2d0ed68c5f94158a0bc504e2877bd7d02171ef968c7f943b3ac4d10b1a878d43fbaccd149f08355416b20d594e68c2fa42dfa1ec30551733463fca1d9d04928b45c1ab21f550b7e8ac7c1545c4d18ff2876743ffe091d0fda831d5c1a20c6d0b92a824416b20d590ef7a43462bfa2d58f068c76742d6a1fdd0b3a8230c4c99bf518ff285e0d06a20ac506aa85c94124a0a250f87877bc2e3e08010bf290c25b2c21f510fb19511d82a20b710fa085d04f1a217310fd7898a4174a164d51a8c5fe4b2461e9ac1a8c5f9573221f0f0412bb94412821e3552a88219c3b76168705ac82ba582a21deed2a8c300582a21def3cc482ba43d0e17bb0ba385c9c2f4e09e704828341413821fd111b289c342be9c15184009622486121f512a23917c41901ee518600879041842fb910ef7b41442d0e098706c382e1c3b76087b053d879ec2c8e08c7043382d9c19ce1da70b13b89443f6a0a3556287894618021d9d0f5085684136a09b90fee8248c11860aa2d628c20043b3a58892184b65843ea21f6306409511c16e21f410518ac1442c6a1fdd054c835142e3e17311314b7f0360a32c8d0fda741463fca1d9d05ac83564c052d7910edd8219c3fba08c31f0f8309c10f60ce704d187d55f121d7918b838311c3f8e3e1f05f4a1e463d8628f4fdc8f0905a7227989123b8219c3f6a1dbb45c8c27ec168e1ee752c874e463b3a16870f438361c3b7617bb053d8219c2bf6174704b38279c3b4ea5910fda8b234136a1fdd046193ca34b231635051a8204df323083105826e6461802) (ReplayFast.packedGroup 6 0x80d05fa82d4c41327e650fed820ec14760c8105058782c2e16162b062d8dd841ab6172b068c8b3fc1aba158d6874c59a43f321f3d0fdc87d0b81d3159d48848357418b6165b05058342c3fb60d3b6da063da7b6d2a7d0fbb4c9164745a2aa504a58282c18b61e3b167fb61046c5a2fccedb4c300417e217e50ff287e4418a20ab7059b94325f702a041122c856dc83923a2d155287ee4129616b705058a2343cca0c5b05828b3fc884195698bf287f9412aa89690692a9f44156e0b3728648916483921fb941d4625a77cd2a7d0f8b4c77c42fca09d37dc09ac5c1a120d0b069d832ec7c51be698ef885f943fca0ab70adbbee043ec6a041202882cdc1a16162504f582edc570616b70fdc85ea4ff8675df04728339459fe0d091194833454d02b780f134cd53418b5a269860082fc42fca1fe50ace87ffc123a1d994f1487e4410a20c51052887a242d020d81058482224570a83895a94ad6a412aa0d550b9282494144a0b370adb82edc3ec61f5149d4820f41186163532b08ce3413460c7504738339c2f76087b0bd38259c2b4e0c6d0fa6859d415ea2a8d0476856f45706b78105d485adc1aba0ba50b899d6242ff193a98ece87f743b7afda941d4cae0c2d6dfda98bf285674174afbd1050582c6c18b61e3b4764835736b531d9d06ac82d641752a2a974c085ba43fba15fd0b7e827f410eafea90ff282a8c3d4616551f008585c3b760b470f7388d941609fea98fb38239c19ce16e70edd85eec10f61e7b05bd85a9c3f4e174704f38569c3df61fff048eb04c418da0d2d0ff28574c3ffe091d0f0e822442fa609910409a660345531d9d0adb87d8d5652a8a90fee857f43e3216fd0fda87dd411ea0aa30fb38239c3b7617bb0bc387c1c148e17a7066c82fa4ec820a38d454c5f943fca1fff048e820f411860ce90b5b82e959e5217bb04738268cb4c21ff30edd82e9c3bd9cf298fff824742f4e1ded609882acc166e1f510bfc831ac14d60a0b0f0590a4410760b52d594ecca46c1a1dbb1c868f5c36653ed290edd8585c7c022a5d047385eec3e0e172746b0bce2417d1ed298ece85c1c164e1f6746b0beb436a531fe50ae98219c18ce0a670edd85eec10f608fb0fb385dec150e0cc7048b8f8048e1263e72d2487a8c11220cf306118264412aa0d596f14c5d142b319e2985f88574de0521f6d15c2a0e25df82c6290533821ec124e1674e314c7f95c4529a2906aa8b83584519a298ece8356416b216751f0f8ce343fba17750afe87ed3c4531fe504928c47b845317070fb38f6d454baec2969e48c99bd8530c010ece858d43c6a1fdd0f2082fa415320958f214c7674164e17270f93876ec2f76087b043387a1c104e08e70443a6f23e0530bf10ece8574d07820d6d05b685db43e120a890419bce2418dea8494ee482c9c2e4e1f270edd85eec10f60867067d87a1c104e08e70443a4f2537930d5905ac918fc7c3e0be90fee878d5a793fb890fda64f263fca095506aa82494132215913c3082f84ba919dc9840085f943fca159d6da487a3d7592092505128207c193e1f6305d287d45f7a20a0b058d8316c3c768ec906ae85c4c16a6083b051d858ec74aa1e0b0b858222c14d6158b0fa585fe416e21e693fb463b2612d217f90535879ac3c16088b041d87a6c3ea6b5c105a96eb263fcab4c90edd823ec2d0e1fc70fb38356416b2ccc9170a87d541346bcc90fda891ddaac1bcc98600878d419ea1e410b508fa6399931fe5522487d547ae1b4c9860087f943b3a1fff048e85a9c10ce9c490b1a878d43fba82210f20826d4c052087504c38361c10f60a7b057d8339c3b4e0c6d5ba4833d42b223e990faa82a843d460cfd06966dd2618021fe50ece8268c15461f55067e8264415420d2ceda4c2004180217e50ff2876743ffe16710f9485c955c422e15065fa91243b7609474e2487f542c6a1e350fee879043b7a0c21301482a643d0e098706c385fb42f76087b053d857ec2e8e09e7057d8339c180e081304c88564414220aa10b888338419ea0cf104778268c15461651061882ee43f2a16550ae1833f44e6a0c9f067c87d943e260d052d6182ea4190292492769a98242b1691090b85828edad0192498fff87b0419160a8b05058782c429a179b266b6712618021d9d057a85bd411860be10feea08843c8209b50fda6912611f617070b43856441ab20b59231fa72246791a849860087f943b3a15bb05dd859ec3b7617bb0f3d823ec2d0e0b270bbd8799d4f123d7106ac82d643eaa8d6104c887f742d421f19044869e263fca0d550492a4f83f7131fe50ece857f415fa2e7106aa87a8b9713081121889e4a3e7131fe504089e4a49c0217270faa8efd387130ab7257260e262d0e29793c196f626aef6080eeec4c30043b3a0b5906ac856842bfa1fdd0ada8f87c69ca0bc6f2c4c5a1cd1020986e2c4c767489061dbb0b4382d6521a20d58f4c4c5ea4ebbda9898ece85f74873d89898f62877153d81b1898bf28274c3ffe5bf73dfb9225c2ea60bd3068585a7418ca178b045587aacfeed8e898f61820442b2208fb0edd8789c2ceaeef0e344c30043b3a1ea904d4856a43b520d2f41446aa27b902c289167f8316c12b60a0b04458252c3e167c16e144f3225b91182898f40833743dba8d70ee44c91648ed19c898600876742b823ab8e644c302c12161f0b05058342c11161fdb069d8256ded0184898b7482a0c41e9b8898600876742ffe1ea904d4876a4116e1dcf0417828bc1a5e1e810f6ea35c4129ed3090b2c8a81416899f09860082fc42ffe1f81042085d843ec209890ac482f5c3faec7098b1ba97c4172dfb098ace87d4c3fb6083b05058782c18b608bb06ae8350c2f65d309860087f943b3a1ea904d4856a43b5208b70f40833743dba8d7105128253b1a131fe505d782894133dd50985cd87e6c14160d0b062d878ec18766b17167fb6103321309d3378b82f4c12268909bdfb8342c3d764e9ee884f02047d0191098ace85ffc1aba38250601604262b3a17ff0601b37c4177a1d9b0bb98342c3d75)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f70b7690edb10f309d30fff876641ab29fd90bf48267d7b7209bf0f89b1ee416a617536b408258dbe720a0b05cd87d6d41720bd30bf6a38242d39c7b98fed820ec18760a0b0f058342d1b820c0b046582f2c1756096b0f1d8572c3f3617795b9c70ee63ec6edb904dfaf6e691061dad215f9e923db73c5b905d794325f702d5092d44b56e74c729e59167f8244dc4d1c5b98fff8766416b20d5905d4ad2e4133e9bd9058c85bbdc37265e160e085fb5b571e1b98fff85fb57d721fdb1002b6ae37d73159d04e982d4c2f7a09136074830f575720bd3069d8342cd1a2d3c10ed2825bc3d867260dd5cd10642fc9dab98400877c42fca1fff0fed820ec18760a0b0f058342c18160bab053587e6c3ef2169d0afc82fe42dda0815056883424e11a7708da5cc77c43ffe1f1305a987f6c10760c3b05058782c1a1617ed0465825ac3c760a6b0fcd85a75267216ed045883423417317e50fff87fb419ca81090b4e77ce62fca09d305d5825ac3c7617793e1187e136e73080105ac835643ed217e904b79b25c3f0a0cb10458a5a64190223293de072ce63d8608e9060882d646a521638c99cc77c42fca0b5906ac82ea42fd23905052285fe411ca52aad69cc7f9417fa178305d7bb8e412aa08550b1283494133e091f32f0926843fb60c3b05058342c18161f9b245091a053fa20c01531c826fc3b5a423f191a877a415021e3547447b8e64ce294997dc0b54244e4aa63904df876b4a57e8b00d31cc20043be217e504e985ffc3ffe9e59378b85fb43ba644970489b6d042dda7bf721db87f6c10760a3b06848342c14161e0b0b8587b943f961edb0b158266c18b60d5b0b95a642583020bf50ee182034139a2935104c9f9959073158d064083465a1d1b0398bf282b14104a1fc505e2827142f1e0baf048fbbf64133d9fd9e7ec87f93dfb31fe50bc1b3f6737b2f5d965ec856ec17761f950b2a876ec2f760b47066382c148d561744cdecc22643b62473d173872f663fcaf5d90add82eec3f761dbb0bdd821ec2ff60b470b638331c120e37e13270856543bca2f5127887d766180234490f2087a1c3ba20ae90bdd85d1c2e09f9d9d4ec8265c3e6e08cf04e792b9353b3d1d9066a85d5c14ee0bdf25727476618021d9d57cc857543baa0bd50bea87d5c2cee1fdf0b6eb3b635db3ef990fff73b662fca1fe50ae9a5364158a08250fe282f14138a0c8f065785fbc113e1783782c87ed43f8e0c270b13876ec10f61e7b0b038231c2c2e09c7067398f9c170e37e104d182d6415860cb305f2823543ff264e0ca6cc7f9581b21ff31f008585c3b761fc7059382e9de0b21fb50bda8323c2f061723065789935551216ad0aef703663fca865905fe85e0c195e94997dc0b5425eed22725064787ca5f6b2086f0f61820442b227d110f7a7ed663be217e50ace8274c3ffe1fb960acba5643b5a15df0bf69bc5d3cb2169d6da08774c122616ed0fed820ec876e0d0905058782c11921ee5062d8356c8e2243f10ae182fd43b8616a374109cedc1ab9e9598bda898351cb1c9598bf287d8c174a17a90fa997a7cb6be5f290fed705663fca0d250b1285fbdd312089ecf2cc274c3ffe17ed378b8d5831cb30bf10bda8309c144e087b053d82bec180e4abac32cc2fc413a61fff2dc887f1c184e1dbb043d8581c2d4e0b67057d8339cc7ce25f518648e0d4171209a30f51821bc132208c90f889682412861f6f04918577c2ce617ed11948d0652d02169d05cd8282c3c760abb33bf91c8417a5f0598ff287fcc7c0216170edd87f1c164e0ba70fda85ed42e461fad13267be6615da38c8d7ccc2fc42fca15d360cc82b14104a1fc505e2827154332e99906b687db43dae1f77054487a3c103e0c9f060087f943b3a1f2965c48a61550922edf1a248bf950542e4290b438261c19329c490edd821ec3c6a0afb0f20856443b620cf504d182a8c3f2a0cfd139a7a6673e12a999c4cc82cdd07818999860082fc42f0683c10fc8821458261a19985cbb8c638333098d578c60666a192fb817bb46fa663ef20bf8ef4cc302c12160b0b05058342c2e160c9b069d87c6d6b8196998ef88274c3ffe4d4105b996cd41a11ba99840085f942b3a09d32ae482f4c3fb6083b06898339414161e0b05d5825ac16360c5b054d85de4108a262906ae87e142c42167d06408dc8d9f8194998ace8302c12161f0b05058342c11161fdb069d8256d5133add10fa97226612c60b6321488567413a61fff04b182d8c17a60d5d060e8770c6e46169ccf8cc7f94124a7988d78cf906417fa17831f408320c1206086706338299c3cce1dbb0bdd821ec3cf608fb0bfd82c9c3d4e0be70483859ecaea28d19718cc5abd8711a3198ba987d4c16260b6360746f466745a362d0ba987d4c5f9a09632df063466a192fb816a84bdda44e4aa619488cbe464166e7378fc8cc300417e24ae50fc88214412ee1dad10226246618021fd50f1a9717c2c9991198ef885f9413a61fff378b85fb5b682169d0fed85bb415da0a0b068482f4c15761ee50b398244d41e1a619860082fc42fca1fe50ae987ffc1ada0b6d0bb687db43eee16330f4787ca4f252159104c8831bc17c21fb90f2085c443d4208ef4a0c832fdf7e217ed58c485b95121194198ed68ad33c8330c0105f8aedc5b03217610fb0abec3b0330bf10ae9a89a5c3d20d6d05b685db43eda1f770b5794325f702d5097bb487a3c3be217e50ff28567413a61fff0f94bce2418de1fb952f4832fd4fd36f170bf685a742dda0aed068482f4c3dca091321dba2424f7ee0b53068587f6c14761fcb0f5d8282c2e1617730b158316c2e56080d0ee18b3fc1aba20993f32821a41a321f98d2f4c30059fa21dad0fe38309c3b76087b0add85a9c15f6159104c882f843c821ea11ac2787a6570a956947b4859c5bdd20ab753e877ba6a192fb816a84a5ba4c79209770ed69e48c46b237e8cb74c77c42fca09d30fff9bc5c773a0d1d0b7682bb41a120bd30f728244cf7ee0d0b0fe587b6c3d761773040085f942b3a17ff4c848770c876e) (ReplayFast.packedGroup 6 0x17090644830cc3c661f0f0bc187f943e522e157912830043b3ae32506aca7c943fba08c30b7487ba5514a1dbb0addbe2443c81a8a58600823ec13f617fb0fe387d9c13220c311f0f82a8c2d420cf10fdd87ae577019f258ece832642dfa15fd0b8fbec943b7608fb0fe387d9c2b221fb5067a82a8bf64b1fff048e856ec114e1fa7711487a343c3a1def52f487d8d6972085ef192c30042fca1d9d0fff824742d0e1e8704c382e1c3b7617bb043d879ec2b7608c70f1387c1c148e17470b9385e9c13ce0afb06738589c2cea87910ef6856441322cfd146b087ebd38920be1042f87f7410260be90fea833d43c8217ed0ede82c141546f5110b88b03a42ca215c30b8f82dbc16c61f130fb282ee5828a0b53187288533e44b0c010fff8247416b22bb50b4387a1c130e0d870edd85eec10f60a7b0add8789c2bf617270bd38279c15f60c070b3a877b42b2209914e2482f842c6a1e41040982a841a0a8490f812c30043fca1d9d0b2087aa413521597045b87d3c3b9e082f05c087b74141eb5c50b92a5f14191a1f296dc065f163e9a1fe5064687ca42cb2168704c382e1c3b76087b0f3d8771c2c2e0afb06738589c2b6a3e010ac885e0cc6ca1fb4fee2c56743b3a166305b187d8c1aba1def0edea12243fb9b5c58600876743d5209a90ad4876a42b2e08b70fa78773c105e8288f4e2c76742ba617ff05ee85f742b46086306318298c12660d330599830dc2c6e17f70f17834fc11fe1f5d056e828cc13fe439f5d6282ebd0332178f0f3a908d5e589bac58ff2876641af2cac50bc1acb13958b178f0f3abcb16191afe78d962c7f9413a61fff0b38b0315e18a0b6304b187d8cc8ae091f049287c35cb1257a105ac8356415d217e969028282c17361f5b0feda8c642fdadc850b4e8267d1c12a0b905e97c3163fcacf450492a3424123e1f516fa2703163cea1f0d72c495e85c289df458f8985cc416a66f1105b873d163cea1f0d72c495e8416b20d5970a282ea43be21fff0bf6b351416a61fdb061d858ec745a8dc105058342c11165eeb0fc58232c17961e3b0fcd87d2c2d3a16ed3799acf041a11cd458f898244c133ee545048f82ba5b909e5458bf28274c3ffe1f5164a282f4c15da1fa50b4e8fd44d1a1c9458f1d834ec14160d0b063585ead7d31e145f0fcb0c153c89c1458bf287ffc15da0c651268879333c8b17e50ff2b6215c48a0d550492a34247b6a1ea3048f825bc2b861f5105d2bf6a5f7a21713050582d4c16361e3b1b91820ec4c5230d105267891610021df105ac83564175217e952c28282c2c960bcb05d582c6c18b61ddb0f1d898a5808a0b53041d830ec14768dc10f058342c2e160a9b0fcd8562cd6020d0926a08f4943f420b414fe070116100209d379c28247c3ea29b8505e98344c3ef20bf90535879ac3c16088b06a5820ec3d360b710fa9ae5e42c42ef40cdc2c5f943ffe0aed0fd2a8d441499f3858bf28567413a61fff0fb482ba5b90a096f04cf85c4c1a26293505e98350c15da0c657d84bca142c7a0cbb14b0821334b0b1df10bf28567412960c6b064d87f6c3e761f5305a985ef522120c3d0b1ea1a14123e0ae96e42bca14133e093b069d8782c1a160d6b0bd585c6c2ef226293580859341a121e71047285e130d0b1f5105b882fe42c9a1e85131487de41136088b04357ca162fca09d30fb482ba412dedc8504cf8344c17a60c65576c772163fca0b191a24856ec17761dbb0bdd823ec13f60b470bb38c324124608310f51859544119d8858400856743ffe08cb066582b2c2d961ecb05058782c1a16170b04458326c17361fdb068d82f6c1216171b0b0d85cec4e4a1f5305a9898a414ea17bd4884858f56b82084d0b26a3424133e1e93068e85d441ab20b19064085bbc12421e11386470c16100217e50ff28567413a61fff05b18258c3ec6091f049282d641ab21f690bf4825bda40a0a0b04a582e6c3fb6c605066582b2c2d961ecb0f058342c2e16088b04258346c2d76165b0b0d85cec526a0a7505e9b61042f7a1fbd05de83074dc460d0d0b7287b949d85c6058ace8274d640a090b4a4c8342c12a6910905de834ed7bf20bd2d902f60152409d205a148aa7e3240b09d304e587f6c2ea68c0505e9aea65b0821e7304cf8a4d5a302dbf8c602c567412760d3b0f058342c2b56165b149a85c4c18fadbf904cf760161002159d04e98254d22120bbd54fc8282c3d16094b04e58326c1736bdf905e9824ec1a761e0b0685856ac1ad617ab0b8d85de44c52dbf904cf831143c6216211194b3f043f41dbf98bf282c6411325e891a2485bbc3f760bb933f1821ec157209070bb28e0d44c421744defcc77c42fca1fff060e85a742dda1f8d068482dc419920ac90f189b88c133e09bb058c85c2c2dde1dab05dc82ae353f30c5b0f1d82aedbe72099f058c99dfc2ddde1f998d28e8b57a32f7794d7c8258dedf22aa504a58282c18b61e3b644c7dbe613a61fff046587b2c1416088b04a585cec3ee20bd30fc68fdcb35f308010ace8274c16a617bd4884858f561f208cb066582b2c2d961ecb05058782c1a16170b04458252c19360d1b05ed85c6c2c36173b0fb885dc4e3862629053aad7042ea2084d0f498320472d21e7306908343361f308010ef88aa941296430920848282c2fe20bcb058d878ec9a8226291e9299c041901f7798ef88567413a60c0b0b058242d1af20a0b0f058342c16a6094b040d8346c17b60acb050d85ef43ee217713228829d522120d516f4c834243d2616310664879cd46820d0cc6bcc7ffc1816090b05058342c12960acb0fb8991443f1a169cdcbcc77c42b3a09d305a99ac042f7a1e9306848a4d41ae609730b1e857243ce2164cc0bcc98a42c99fe798ff2ab4e43e5217e50ff2b9624af42ec7906aa858942e4a0d2504d18267c175e091f04a187b0df702d5090fb1825bc80a217a90fdc82e941a1675df1eff87f2c1a769fd10bfe9350419ca232978b47b1e78772091f443c82ebca192fb816a8487ffd7b7209bf2d44b56e416c609630bf6a7964c8ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7f0ad790d0c3ffe170d0ff2876742ffe8fd50fa6b9624a0c24969601a85a7c3e26d83505b187d8d81d2161f0ede824947ab1d8358fffb7d1416a60d510fed830ec14160d0b0bf6902043f360b8d0b4e700d63fca0a250eceb9624a0c248836ec483564af061fb4c7eac7f943b3a17ff0b5fb87e5cb12506124419b77c92d2eb550b0f87d8c3ea282d504aa828942d3ed1d50fee85ad5feaa1fb504ac87f541752e5d505a98344d6baa0a0b04a5831ac19368684daeac274c16361e3b472a797563fb6083b051d858ec14161e0b0b858222c17560b1b053582a6c2b161f4b50aa7475618020bf10b1a87ed43d6afad5047d833ec3b7617bb0add8789c12f617270bd3879042cea0be10f7485bd4a36a0d4904107eb562fca17ff1864826442b22081105f0859bc8f220ba57ed487c442e260aef3a0882d4b05ab0bf10ece8356416b2ff550fee8f87c3dd216350add82eec3f760c7b0fda876ec2f76087b053d87ad4105a1fcd047d82a1c198e090706a38c324706a08f923c8826443e221fc96f147fd5618021d9d0bff876f42d6a0c9904fe82a642dfa1fb50b4f878d5fb521e415920859bc3f761dbb0408821ece679eb558ff287674124a44834f8cb16241ab20b590edd82eec3f760c7b0b7482ba411f617bb043d829ec3fba30c90f538241c194e09fd054c91e44706a1e8d2d048264372ab1fe50ece8574d22aa15dd0b9982f5c2dee09af06bca47c322ab43431932aa76342ab08010fa882dc42c421fa10fa0888142c9a1f796fa2898a31cab0bd31314a6e136cab17e57ed482e943ef268d104fc8342c3cd61f9b0445a3f943d368178d52ac5ffc199e179f041faf2542c7dd255840087f942b3a09d30bff87ffd40aa0cd5056a85b543daa0d57066785e7c17be083f0b1fabc5416f20a8d5db8be76417fa0c830481833b453a21f5304ce8250c2d660b9b1da68282c2b863bd0d02ac7f942ffec1952644a9e542cc21f170f4b8595c16ae0ad70aeb85f5c3b2e0d792f84a3f434f2b08010ef887ffc3cea4b436cb090c255e2a272527919a48cefe20b9b0bcd8282c3c161f8b04658306c1236099b0f1d82aec11760a757be0898a5cb2aafc10b1082874ded5e5958400877c43ffe0c810ba887d059f820b710b2685bb5a382677f068485d4c1992cbd0c8cac300410820bd757cc706563fca17ff774aa06637d2b1fe50bffa1a55dd2b16610f8b87a5c2cae0b57056b8575cb5ca17d6f34ac2c354d2b1fe5634ac2de495c986958400856742ffef895066a82b542daa09d50bab829dc199e179f05ef820fc2c7e088f764a82c35792b1fff106885c35f3b1ec958ff2abc55484209df624a879541a4a807105f782ff4fe11c4958ed6b44252041f8958bffbed943fae09f7051785d7c3c7e0c7f0fbf8763c3cea1fe50bffb4f942b5e1725650ab6585162aaf156b40b5c535e2b1fdb061d8282c1a1608cb4fe875c562b3acb1505058232c18360c5b4fe8829d41aba0d0b061da57042ea5cb1585cd89c93162bf9157db88567413a61fff5a8a87a74133a097305768f2d417a60a0b069d87f6c1a161f530b2d8a99b6a2b159d05cd87e6c14160d0b062d830ec81d1f9158bf287f942b3a17ff0fff82d8df42a0aed04ce82e6c2f361f9b05058782c1a161e3b054d822ec18761f5305fe830f56b82aed91ca285a7c18ca161f0b37829e57d02088d72c47e85613a6ea152d448244c7a71ea158bffbd5042d7dca158586830042fca1fe50ece85ffc86861f2939ef9220cd48ee58924b4af6e41ab20b590b5fb76242fd21fb50fea878d42c6a1fdd0ede87c6419320a99607482bbc2d3e1e4105b187c4c3eca1fbb5a5c82d4c10f626210b0f87f6c19e21f690505859442cdedf3905dcb05131fcb159d04e985ef41226910905e9858f4187a1df10fff82bb42d3a081d066683424109a62810b4d8342c1975d3e58ff294325f702d5092f1aa57943b721e557af287f942ffe16790b37b7195abc9f5e58bff96a25abcbc4810b5f657963fca17ff0f949cf7c9106f1e54fe896a241a1616bf2028876b43ec6c540f8f2da91c2ffed6e505fe8b3fc18b60a0b0feda7b942d7e1dad11f467b963ffe9e590bf6a9a04122616ed21db82d4badcb08010ef885f942b3a09d30bff87ffd31ca6f174f2c85fb5b6821dd3224b8244c3fb6083b051d85bb414161e0b0b8590edc1a120bcb0b158316c15760d5b0b6d85cac3dca6e234c8482fd4101a1dc3741088264fccac83906ae663963b3a17ff0b5f876b5e302c5410b4f87d8c847e49a1040887f6c1076159105058782c11f60cfb058d82a6c3b7617bb1314856ec3c4e1727448c859d4a4f217b4fdb2c83443ceaf0255cd2b2d94147e96a4e5b2f6194191a0bf10ff28574da3b2d6a50b52826942b4a0957043b830cc115efb816a8487ca44e4a17e50ff2bf99412861ec30fd787ee5b8ca085f6d32858941a4a171f0ef787d8c174a17a920289d77c1a163dff045587aac3eca7820ff32c5f943fca2ff50fd787ee5b8ca085f0ed6b69941aaa1625069285c7c3bde17a93aef82ff4745e09a2ed32e319417fa3e810641986a410cec9590edd877bc11f6170705a387b9c2b2208135f8083413b8cb1df10bf28567413a6a7e90fff631961802cfd10ed68aa443f8e0c270edd821ec2b760afb289087903b0cb1d9d0ae98310c148616430f2185ccc3e660bd70b7b826bc2b1efb816a84832354de273df0ef885f943fca09d30fffb17c4af422be50b5182ff42caa0d5517fa829bc3f72252764ac8287dd9e20abf378ba7965b68217ed0ee99125c12261fdb047685bb414160d0905e58266c157608c926a0965dc7b3699090eda833bc15ea17110593876eddde1b9a58ff2876742ba61d996f528577418860a430b9987ccc17ae16f70ac785c94191aa6f15f52c5e0cf201dea585f887f952d4a0c8d6b5285c95cd4a098960cc75a963e1ec198cb52c7e7dd549e6a58ae9b6a959ba2aaa50586822cd8331daa585f885a25d54b0c8d7cec6aa9617e215d366e882c35833216a50f52826942b4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8335497eb363fca17ff71668210c3bae0af70fe78257c187e17bf0bbf823fcb5c9e2cd8ef887f942ffee74d04ff85f5c3fae1ef704fb830bc145e175f0b1f878fc18fe1f7f0ec783425f702434304658332c15961ecb0ad78282c3c160d0b044585c943fb60d6b0bd58596c2e7685f505fe82235cb12bdb906ac85afd806a17e90b4fb9d043e2667890bbc79d3618021df10ff2856743b3a09d36326822a43d5209a90f4b8565c2e6e08b70fa78333c3b9e082f06978283c1a12fb8105bc8232c19960acb0f658313c14161e0b06858222c2e4a1659055587f6c3e7616bb0b2d85cec2d0e098742fa876ec10f60bfd0b0b82bec19ce3e010546b6e044902159104d187a8c149e0ce104a18570c2fb2aed90f1e9648417a664570bb9719361002159d0fffbe7d53e1a0b0d044ea093415aa09d506ab83404f54208cb05058312c19365bc8c126c7f95e89a16610f8b8595c16ae0ad70aeb830dd8d29f44d8600877c43fca1d9d06848232c19960acb0f658282c3c160d0b044582aac3fb61f3b06b585aec2f56165b0b9db8e342baa1dd505ea8233c3f3e1fdf051f85cfc191efb8142fa82de4195e0bfd0b9296e44184e1627782c821ec3cf625f5057d8339c170e086f0ac88268c16b20ce1229078e363fca15d35ac685ccc3e6617cf0ac7968d5f70285f504d782ff42e4a7900dac6c300417e2a08d7dc0a17d486860bfd54c685d843ec209890ac4b1c23531b0bf10ff28567413a615d36b46bf2341ada1f6d0fbb825fc3d1e16af0b92ab884197e9aa106ae830f5ad02aed926e475a3617e21fe50ace8274c2ba616a504d2821dc15be1f0f045785c945c2a8c657ee28217c16a617bd04898357417a60c3d576c7f2363fca159d0ece8274c2ba6d08d04318318c14c617f70bc782ebddfea172572c482d641752a88d05b18258cbed269bed446c2d4c3e26099f3468bbf64123dd08d860082fc5e7ea1fe4d046c7f94132e1f3705a78273c3c5ec694cf86c7f954e1aab0d04cb87cdc169e08cf04e785f3c3c5e5ae4d386c7f9419aa1757053b85e7c17be083f069f96b93561b1df10ece8574d4a1a15dd0b9987ccc2bae0bd70b7b968d41a1208cb056587b2c14160d0b044587f6c2cb6173b42fa82ff4191ae1f0d286c30043be20bf15086821042cc217610fb0826242b121637391a83425f7020b970646a97c3421b0c010ff287675f81a15d50eea82d5c2cee1f9f0fef8323c814e0b7904658332c15961ecb7dc08282c3c160d0b0445832bc17361f5b0fed8566c2cb6173b0b92a17d54fea0c8d0aef876b5d2b1fc0d8ff282de5181a1f170b2b82b5c186e6ae4c606c77c41a1208cb066582b2c3d96fb8105058782c1a16088b05cd87d6c3fb6159b0b2d85ced0bea0bfd53fa82a343fcaeff575fa87ddc3d1e16af065f85c9518c9eff58ff28574c1a660b330bfb85e3c175e09bf0b92af6e34feb1fff0bf68327415dacdf111948244dad01ebf5860082fc43fcaa3f579fad8f243f220851059bb86c4156da3f585f887f942ba61fff0b528269410ee1f0f045785c945c2a8c657ee28217c16a617ed048988ca4193985f5d44c85673f3eb1fe50ec88225c2f6e0c7705bb833dc3bee5ae4f8fac2c3495c9b1f58bffa3bd43b2208970b9b85edc18ee0b77067b87bdc3bee7ae4f77ac7f94196e0d7961e863bd63be217ff0fffba71585ea0837051b82fdc125e0cdf059f879fc19fe1eff6aa08ead43fb60c3b05058342c11961f9b734abfb0385eb17ff727a822a42d2e0b4f05e785f3c185eff410f2987f943cea0c8d05bcbe763c9eb17ff643abb50550ea9e7504fb828bc2ebe163f0f1f831fc2efe1f7f0aff822343fca17ff70ba85ffd1eeaeb752cd09d89c10da15ad0ec79315c2d7d8f758ff285ffc79b215af0f92b9dd75882231772c49e20416b20d5949ba96685d6eb1617048b82c5c3b76087b0f3d823ed8fa19375860082fc43fca1d9d3b13856b5bb121fb50b1a87f043fba16fd054c827f564821e410669876ec3f7608fb0b8385b1c10f630c9048382e24706a629104c8820443f920be9050282353c2eb17553b13821b42b5a1d8f0b5f9315c86859e7586008767508ea16410f54826a4116e1f4f06678773c3f9e082f05c087b742e5e7135064687f95e4ea1d9905bcb1a23e4eb1fe50627835e417061f25318b879642d0e098705c3876ec10f61e7b0b038771c15f60ce70b138268c2b5a15b50fda833d4c5218475ba2f95ded7982bd89672087cfcf5c9a8758f4b9da5b90eb17ff0f29afed410861dd7057b87f3c12be0c3f0bdf9eb942efdbfb58ff285ffd7d2a1671692a82c35f76a16610f8b87a5c2cae0b57056b8575d8d2a17d6fddac2fc43fca159d0ae985ffd54aa8199619a876242d4a1ea504d28569412ae08770fa787e7c1abe175f0b84830cc115e0d790bc1becd5936a0d550512824942e3e1def0fa8b62d4f1a21f5305a987ebc2f7afda8e4dac5f942b3a98b50ef787d45d56a1dbb0b438311c16b20ba96c5aa1e443ea60b530fd785ef4174afda9488485fe4d1a2c9450b1e831ac1a160a0b056582eac1636b654f55ac56ec118e08670600856743b3ad8b50fa982d4c2c2617bd4884820f43fbab4b50f20b2ce43f5efda90b8f832641689b4b5854c980a4168a1e870b8f85eedfb520a4743c887ebbb16be5d51d16662d78482b0b50eddb9cd43f6ac0b5063a6c2d62d0e1ee705ac85ba415d28734e05ac7ffc123a15bb0f138219c48ee1e8706c385eec14f617270bd38769dc1a20c6cf39ac30043c6ab33545c861cd61026e334fd9ac7f942cc61f630ef782494180220f50574b8cd5666b1dbb0addbee443c81e33584fd82d1df321c335860087f943b3a17ff551a87aa4135215a90acb822dc3b9e082f051783374189e0d790bc1825642d0e09870edd821ec2c0e1617057d8339c706a3e0104c88564413460ce10ef882fc42fca15d3232c98f9c61920ac3052782e24196608c90f8887f242ce634190b27ae22417721f6504ca85bac91261eead51ac5ffd72aa1fd704fb878fc18fe) (ReplayFast.packedGroup 5 0xa0b0f058342c18160c5b061582d2c165617e50ff2be5b42d1e08257ab682abc1af283c0fab6c567448b27bf7167f9ac5c3ee2097d1a968ad53f2db17e50ff282de507820aaf0fe29efdcd62e0b136240822fba2db17e50bffb42b4158a0895563687bfc13fe17d70feb87bdc13ee0c2f051785d7c2c7e1e3f063f85dfc3efef26d0affba9b42b5e15c50be2a1303d4db1d99044687e0c8686e774f936c5f942ffe1fc505e2827142b5e161f0b4f90d0c111a506172c4925a51d01ac6d8bf287f943b3a15d3443682f742fba086306318298c1a660b330b1b85fdc873e1fc505d7835e56071886d8bf287f942ba6a7ad045982b5c3dae0b770fbb8773c3fbe17bf0fdf879fd9c821e750f2987f142d5e0d7966e882c35f3b1a7ad8bf287f95515a9aad49d68210c3bae095f061f82bfc104a1fc50f57835e5533193ad8ff2879d53b5aed410b7f87b7c3e7e080f2d72676b62fca08250fe2ad6b4112e0c77777a6d6b68686eead5cd6859843e2e0b570aeba0f043b2db9ad8ff287675c35ad1ad0aee8563c135e1f290646afa93a35bfead05fbb6a93c35b09970bab828dc191a9194ff56e7ab4167e83c10ed767ab6191adaacf756c2fc42ba616a50f528269412ae08770fcf8357c3e1e08af0bc1acc4459cadad0ed56c79d5f3b19aad860085f943fca1d9d0f54826a43b521597045b87d3c2e5e08250fe282714141e0c4f04a7835e417e21fe5064687ca42cb2168704c3876ec10f61607046382bec132230c905c487f24e1a9a8ad8bf28794caef6ecc10be2a2623a15b1df10bf287f942ffe1fff58fa830a4145216290f1485854162a0a9579968568c106e15f704978337c167e1e7f067f87bfc171e0d0904658282c3fb63ab54416877fbe65b1fe50bffbeb35bd9abd2d051785cbc141e08a576606f4b63be21fe50bffaa0b413fe17d70feb87bdc13ee0c2f0baf858fc3c7e0c7f0fbf857fc3b1e0d0904528232c19960acb05058782c1a16092b0635835ac1216165b0446bc8b43fca17ff0baa821e4868616790577859bc10da57fb04f8828c4920e0bfd2a528299c3cce78a5043d879ec2c3e09070b3d9141be45b17ff17309668410da5f7b2bfd85afc13e215f1051885945585a50612a526b0b62ffe5fab1b9b940045e6e4a870b318587c2da678190ad785fe42c26169f052282e6447ada82d854694285c059882d840595593e05b1fe50f6f8202c1b066ed2f016c300417e21fe505bca1f34108217610fb0826242b121637049b82a5cff6a4ba1047d876ec10ce4431209161f363fcad3cd0fbb87f7c12fe0b7f0f478202c114a0d83043695d93a79b0bf10ff28574d9b9a16a50f5287e7c15be1f0f0f6f822941016e940e6e6c30043fca1d9d6ce6857543baa173f0f9f8323c101608a506c193aebb39b1fe50ece8574d139aa1cd2572627363fca17f7040782cdc10160d833a286873610c6178f05ffbfb3610160d832fd577b363fca17ff042187f3c12be0c3f0bdf85dfc11fe0aff05bc8202c151a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb830b8e87c74c62e15ad043685b3c141e764b2a75824c43ce20b310b9893c2d3d81f61d8ff2b1a24cd3e1f2505c198c5c10da1fff0507b40751c81da1d8bffa6fb5943aa5410bbf72877003ac21d54c495ded9c82bd895e6087cfcaed9c21d8bff87bfc13fe1ef704fb85d7c2c7e1e3f043f831fc2bfe4b4315a490c249f3e1e3b049d8282c3c160c9b05cd85f2c2ffe1fff0ad6821b42d7e1d8f680ed27c4c4a60b1d2e599f2ccb241801d8bff87ffc161a171d0f8ea9fb43dfe09ff0f7b827dc2ebe163f0f1f831fd57d9a7edd4c495ded9c82bd895e6087cfd4d299bed8bff9d17c3efdabed8bffa9a5410fe15ff12dc93e7c2b5a086d5ef685afc3b1e56c73b256f7b62ffe15ad043685afc3b1e764b27b58835c2b5e3cd973ba657b62ffec9ed06528795c3f6e174f05cf8317c3cbe0b5f046f9eb9393db1df10bf287f9413a617ff0fffb45b414da166d0f36825b419ae16d706bb85ddc3d9e15cf052f8777c2fbe1dbf05df821fc14fe167f7c7682b143caaf1f5064e82e6c2f361f9b05058782c1a160c0b062d830ac15360b4b0595830ed99da0d7f5aa0822943c52168ee676c5f943fca1fff6fb687fbc1a4a09250b4782abc3c52f56cfc76f5db5cd2a17e50ff287ffc193a179b0fcd8782c1a160a9b061db7db41afeb5410405878a4aaca168eefb6c5f942b3a0bc50fb182d4c109a1f530b1ead453aedb17e50ff287ffdb6da0c290f1485a3c16f255deedb6c7ffd6a82169d05cd85e6c3f36) (ReplayFast.packedGroup 3 0xb6d0bb687b5c3eee1fdf04bf87a3c197e0b7f05bc82a341b06a5e8d94ec7f95853aa29cc94ec7e7c15bef02cd14ec2de50539c29dd8a08203b053b1fe50ece8574d693a0bdd0431858dc17fe178f0546bfb33693be49d0f9f824dcd5c9e49d8ff28202c1b06631704528323cc5c5d89df6a0aa6259c82bd893a2faf304aef627e90f9f856fc41a21fe5624083554ced9ff1d8ff287d3c3b9e082f069785cbce26a0a0f06c18229441a26316cb8ec5f943fca17ff0fffa57b42de61ef304f9857cc3c2a1715064a85a543d2aed417fa0aa1d50182da1d0b9b822dc3e9e0ccf0ae78773c3f9e082f0517824bc1a5e172f12dc8ad243c76093b05058782c12960c9b05cd85f2c41a2c689334fbd8743e4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98d4b8e82cb4115a172d065687f942ffeee9d04ff87f5c13ee0a2f0baf878fc18fe1f7f0aff8763c2d7e08a542407ba77fe3a0bf10ff28574db13a0c297f80a4a75653a) (ReplayFast.packedGroup 0 0x3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 4 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 136, 145, 201, 205, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 201 ||| 2 ^ 205 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h79, h85, h136, h145, h201, h205, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b100 b102 b103

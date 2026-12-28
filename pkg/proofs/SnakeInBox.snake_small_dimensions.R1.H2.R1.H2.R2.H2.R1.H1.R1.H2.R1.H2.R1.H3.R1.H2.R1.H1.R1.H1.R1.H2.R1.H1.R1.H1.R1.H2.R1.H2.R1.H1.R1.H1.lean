import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939883651)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175837705) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119307817394313))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 57728185999399) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026184060943) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 106114751766697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013001) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887))) (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945487) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672045637))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769417) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4276487) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4424177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 40267268206)))) (.fork (.fork (leaf 5456447) (.fork (leaf 5538369) (leaf 5538459))) (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 46847615557))))) (.fork (.fork (.fork (leaf 47518786119) (.fork (leaf 5800635) (leaf 48324190793))) (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ad09af4c30042b760bbb056d8576c157609db1774c7a242ee20a409374c7fb42fda09890f4987db42eda2ce985a485d4c3c961ff30bad4a3a62b221fc89874c53a418c920e991b485a2467520bf10add8a54415b60b271f1848da6157609bb056d87f6c154e0ca71f184a5a62ae21f0498b4c23843e6a166b04b5855ac15e615f305f98256c2a36165b0b4e8a1a41539246984c98247473a12869863287a4c2a8a30b10b7e85c4c4f530c331dd4c26cc2ea52ba98619853b2675315890b4487a2417e23a509ad4c30042b121747046382b1c15b615db0fed82aec177617db0b4487a2416e217710fe482fc4148124a986328bec43e6a0c61158489ca4525214e9106449ca614ca1d151d68856ec177608e1056d8576c3e1e08c717644a4a618020a6504ce823843e1e0c051d648bb2415b61cdb0add82a9c1482264906008562414ca09930b4487a243f821d71059c87f2416f6177b0b3487b6c2bb60a070e838309c3e2a16231e40822cc16492ec984ce875ec3f8e2c489d64c30042e8e0ac7056d87f6c15761d7b0bed87a24167230c98fe08290241933d490ba38231c15b615db05dd8eb445d122349847087c3a7a930a6504ce8f22411c21f0f06028c0445d120adb0add881244c9316bb0f5d8576c17b60c270fbd8b1262c460a23194482ce4167a167d0eee48126180215890b4487a2417e20ba105d887f24651239a10bbd87dec18be15db05ed8309c114e3cd105114ba2618020abb0ebd85a24174232898532830143a713c898532826743a2a3ad10add8238415b61f0f0ebd87f1c16721d3915588588a56130c650a748f42246130a7904f24f4263d261fff0ec68247c2ada2cb10b4e8246c3de61deb04cd82d3410661e829504c2b6c2bb60abb054382eec3b6a3ad10bd085a2250130c010ba38231c158e0adb0aed87f6c15760a8705dd85f6c176a0a411d68885c24be30adb0fe34e7c617da22711dc082a7243e30c650f49825cc2ae61d730ba98317c12b6155b057987bcc2cd615eb0ff58b5c4194e1fdb04dd89dc418c21f3493b8c5a243d1208f105d8824b43a3a174c96b8c5a4c152608a305b182d343a3a1e2c90b8c20843d113e718fe38309c15b615db0ba382a9c3e4e3cd09138c2fb42fe93c718e6d8276c2fb60adb0aed87f6c164e1ea705638f3425f6309890f49859ac12d60af30af98212c12b6151b175885a74153a29b185b6875b443630b49050e85d4a5d630989063285da43ed20b489558c2cf42ab21ddc9158c20742ea53cb184028593a5963156d0b4e825d47242091a9458c2bcc12b530b18632855142dfa17350f8989cc62ad63b3185f98596a56630b4d0b4e88cc63bd63d318f798246a5a631ef30ef54d4c62be6151a9298c2b6c154d3931853182aca526317d3063187772426315f30f854f8c6133a09930b4982a4c14c616631dc885f4a44633dd10fe14f0c6133a09930fe18f34419861f431fe84c0c62dc20be105204ff462e4e17d30eee87b6c3cc61ec7065e4cf4615b615bb1d684f746133a169305498598c70a139d18ae682f34166615ec90e8c7f2414820bbb1b68c576c13b526d18bd287c5275a315890532873a42dd21fc89e68ca94413252cd184c985d1c118e0adb0aed87f1c164e1ea70fe185a4c15260a6311284ad4613261fc7061382b6c2bb61747055387c9c50a129518ac482a9c2b4e0adb0fed82aec2f762b909d28c2dc43f912a5185498f14444a31fb30be94f146133a169305498318c70a30a7d0eee4a1462d2630519fc8874cc2fa53f9184ce85a4c15261d3d1dc8c278c3bb92b918fe482dc43d1123918fb682d227b2315bb05dd82b6c2bb61fc704638ce042c4521918f4985fac12b61e2d1348c5fb42ea53a91860082674132615a10ff882fc417423911051187f1c184e0adb0aed85e1c3a8e174704e385a1c3e1a3f210ada821cc16aa1d7d0eee4e4462b120a6504c98330c2d8617d30bc18588c3f8e0a27056d82f6c2b761607058387f2410ca1d250f8a4c04614ca0aa70b5387a9c2b4e0adb0f6d8576c3fb60abb0ebd87f1c14f61f8705a38231c2f7639610b118208c3ce614f30ff28317c2b1a0c01063285b0c3b9e2561047887fc417420a6f0e9c8291415c61f25065687c3c3a5a1699060d826143fe60caa92b0cd1842b11396185328f48414461e730bb9853cc3fca0c5f0ac68f18254c31ef30ef585d3244c309690f0e4f1862b123f211a30c5a241112172d05d88e6843f921ea90ee8875a43bda0a9d0f0d82bcc3d1617eb0496878b415c61df09cd0c26243d26082905b887cbc3a3e15a30466857ac3bd60af30f798212c12b6091b05a482a742d3a0a1d0eb685d4a7e430c01048e8568417e217a10f0e87c3266430af30f0d48c8617061ddc9e90c26743e861ddd05c18593a72431ef30a754a48615e60b0a9890c74c429d61ef30b854b8863e861ddc9b10c267413261d830bc18c20264430c010ac482a9c2b4e0adb0fed854ec2f760b310b988568466812fc186008589c6c821fdb0ad082cec166123c18600856243f8e0c270b1382b6c2bb61fdb0e6d856ec2d760b3b106049b0618021589055387a9c2b4e0adb0aed87f6c2a760abb04ed85eec41830b310b98829043b8215910444829a43f9133418b688222416521fc896a0c5a341019354184c48562411e217f10fe4820a4125a2e418ff682d226c8315890fe38309c2c4e0adb0aed87f6c2b7616bb059d8222416621731059485b443f912f818b118ce04144527818bf887f2277031e1b0579873aa67031f4304ce8264c3bba158312c0c330c2fa53981866185e0c2fa5318184ce8588c14460b831b40c230c3bb926818632857e47e012a8184ce87ff42bfa1ddc9e40c267413261623051182e0c3f0630818eee882062e8617d29f80c31943e4a16990f3c49c061802099d058c85c64700123018fed82b1a7a03080104c482dbc2dde158105a4827cc420315f305254f80614ca09930bb9823cc2fa53a0186008267416721d39058c85c6414b216591c00c777450030a41056387f6c2fb5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d892bac53645cea1747056d859ec3df62474973ac9ad42e4e1edb0f3d827ec48e932758ec68b49244eb1e091e3ac293417992c758be98d55416cd24759eda82d9a70eb14d5065e4a1d618ca1e9305858222c15e60bf304ad85eac578a17530452827927b6b099d0edc87ee4167a08989cdac7b2c2b960af30af98256c175636b595e2827924d6b16931f188598c154e0adb14ca82d9a596b099d04c989d54512a3ad10add82eec2f760adb0aed87f6c3f8e08c70ad38f8c42e061f030fe14d4d63ffe1ebf064b85fbc2e7e2895131a887544faa3ad0931ac300414ca09930b8a82dcc3ee617d3055387a9c2b4e0adb0aed87f6c157609db0bdd895924fab0bbb0bdd8576c3fb608c71e0a4f7562e8e3ac9056d8ba224bab0adb0aed85d1c3e4e2f9490eacd6a464c93ed58fff87b7c14060a8e936ac7ffc18ae0a03059b4cb562b1216890f4487fc42fe20b711af487f2251ab15db04634c3564caa1f26906ac2994198a1f450fc74dd5639c20a4093aac267413261723144a85a4a46ab080506028783a5aab16210ac04d55652aa0a6492aac2a1c67a2276494aac7e0c2a4a1fb890aac7d84141232850a984d95639fa2814932ac576c184d3a558400826242ea21d510ac0873cc13e60af30af982c2c14961d310b4882d225f2b099d0549892542d253b958f798552c2a513395919087f0a472b0c010f4485a243ae225958ff882902732b3dd105114a6562cf61efb044c876e27d2b0b8d05114ba56133a0aa70b5382b6c3db60b27065d82a4c2d260809124ac598c3bc61ddc944ac3004164e0ca7056d87f6c39b615bb04dd8eb444ac933158600856243d6209b105444d45613e21fa8928ac5ce43cf1391584c987f0c3f0617d31f0ac278c2ce52e158fe38309c15b615db055387c9c7c612215865685ada782b15a71f184b0562c460a230ec18b882702b0bdb04534a0563efa1f5c980ac2b6c2f4d201584008786c3a360af305f9873cc111609310a9882a4414c215809af2c262418ca1e930b6287b1413c921e58be98798c39da0ab29b72c2e3441ca099c9d72c7e3464492ae584008256c3ab60af30af982c2c13e609310e988754454c920e585da876d43eaa0c350eee49d9618020a870f4382b6c17b61cdb0add87aec4acb33a917744e5961002084b052582bcc2be60b0b04f9854c474cb0a611532c55842b013265948c88da4180220e917744d19660620c009232c2a9c184e3c809432c2e347e4930658f238551c48d13fa5859c8be962e321ddc9bd2c7cf43bb927a584c48fa943d252ba58f6d827ea674b328911d2cb71416713da584008560416a209910f184e6962d221d3094d2c8294184d31a58b12878ca434b175505204fa963ada0b6d16744da96150e16871d52c2b6c2bb60aa706138b492794b1dd105204b296150e1687056d8576c154e0c2717c0482962bb6177a9f92cbb2415b6178705538be04184e15db0bbd85a1c4a492d258b118d8841445252584ce8ca24167222251012859f42b6a08bd0eee4989614ca1ee905c885cc2644b1d5505da4889618023289059c880942b6a1f0d06108768414812025860082674186a0a3513e2c77743e320a4095e2c31943d2609730ab985d4a5b8b0c0104ce85c6416321ddd0aac82902438b0b0b044582bcc17e6095b0e8d8e2142d3932c5860085f843dc20a409662c264c2d263c71182887f0a518b08010e98854c43a821d210ac04dd161616158b1b824ed163d3a1fff04b585a6c156a1f35041e87bf24a8b1e9d0f498217418ba175290a2c20043d3a1fff044a832543d2a175d0af382f9c15ae1ed70abb82dbc3e3e0a9f0b4f8567c173e179f0a8087c042f3a0a5d1b024ce165d0a169d0a8d8746c2be60bf305c58222c18ca094505fc8dc125d0b0c6504a282fe4450a35191942c84c41715228584c48582414120a290ad482d22710b09890f4983074103a3f0585a4823b42ea537058b048a41414113b058e6d8276c2fb60adb0aed87f6c3f8e1ea705638be02520b09890a98874c413520c2905a44d81618ca1e9306048c3a4500a09730ab985d4c12b60af30b3587cd2500b26191e7c87cd42cd6096b0579857cc10961f0b0a8d85a744bf20a9c96fcc5ff413fa1ddc92fcc300418ca099d1a4c8d46414820bf90bed87c3c3fb61dfd040182b1c3bb93cf986008f0e46672349905208736c2db609db0bed82b6c3db615db0fed828ec3f761fc7053d82eec3d4e0ac71d688f8047bb23a79054e8546c2be6096b0f9a4e9e618ca1ded1b5c8d1e410222c7985fc87c3a68f315890532856b43d5a09b50e8485c2418be1d1f0bf687fb45f020be5060a8a0e45b7309890f498212c12b60b490ba982db415462b30975cc8cc4169936b986328299418221f350602859ac12d60af30af98212c3e16151b0b4e8d4643bf226e90ee78593c123e1d8d18c04cce63fc21f0f0f9a859ac12d6156b17d882bcc2be60bf30e8f8256c2a36165b12ec85a74153a09ad1cec4f0e614ca1f45066287c3c62d20c5e941cc2bcc16161e1b0a98874c42d3a09510448825b43ad216a90fe44f7664bb21d1f17d887cd24bb3164d14ec4e76650d20c5e94ecc300469320a410e6d85b6c13b617db056d87b6c2bb61fdb055d82c9c14f60bbb0f5382b1c75a23e011f1889d6418bd375985c68be024eb309890ac48319414ca1f3518b4859ac3cd6096b057987bcc2be6084b0665858ac2e5617eb04ad82a2c3e961d2b0f858546c2d3a0a9d0ef68d4643bf2096505b2823943b9e17990a8c8866419120b710fe487aa4174a0b490eb4878a412a21e3090ccc7a4c11e23541053783214130a0a0504d985d4c11da0c3314b44d26618ca1de10f8787cd417f220998b35825ac5e330af30af98212c76331f0b0a8d8cc662d3a23199a8c82a727a3317db11808a4626a3309890a988efa43a6129198e6d8276c15b615db059387a9c7c61261984c48319415c21f0f0f9a82fe42cd6096b0579857cc10961f0b0a8d854c43a62169d054e8efa617521e2905a44cfa6118e35a91ef4c576c1776) (ReplayFast.packedGroup 6 0x3ee384ce8736c13b617db056d8576c3fb61fc70f5382b1c7c0233949271c5fec100e1e050ec24c38e16320a409071c554416913f63856d857ea5ec70adb0ebd4dd8e15e6084a93b1cc98c7ac53b63928e8b58a56c71d311a7682f6246c724ed0eec4f58e39fa1f5c96b1ce994100135638400829842db229638590854c262c70ac30be94858e15e6171b0fae4b98e180215890f58876c43e9230649931c7a7417b215bd0b6c4b18e3ab62bc49a31c2994118a0b391e688e0543ef520638538854a27f47152505dc4be8e180216a104d087be277470c0105328264c2d860cc3045c85f4c2a4a355505dc85b04113121a3856d85d1a7d4725311f004ba8e13121d8905d48264412612aa38400826243c361d1b057982fcc39e6084b04458560416920c910e984bc8e2fda0a9c9b91c588c4e470b870f6d8209a5647088b05f98746c7a471fed054e4b48e4a620b269a91c74c42a620a911d2a4a48e15e6095b15e24848e2d863e949f11c319417f21e0e9b11c562414ca08690b3487c526447292106154888e133a09930b318298c610124238ac4829943a520aa90f8a4808e1326169305498f74414c61fb3046385f4c478715db0f534f70e18ca1df904274d70e132632c313618a70e164e08a7056d82f6c39b617471f2149b0e15263dd10fd98b90a658738c30ba382b6c2cf61d7b059389f727187099d1ee885c9c114e1edb05ed8791c3ef60b391944859f43bba1663045e8e50c149e28949ca1c562413260c6d0b36827327c871f7b19d24b90e2e8e0adb0ebd8ca243cb223dc9921c200418020c65125e823bc131a307d0b108760476060adb055d875ec164e3cdd059c8ca242d263a01050c82a643cb20ba104518573c18de0a89042287c94176229f506128fc0c2b023d010b79827cc2ea21ef30af9828ac3f9625149f81c2a4418aa1d611c7e874c276070c6505328267439b60c3b0afd8201c188e17470a938c3742b9e3d7d1f6e8ce943bba0b7b0bbd87dec11f6293d0aac87b6c2bb60bdb0fed831bc3c7609fb0f838741c114e0987042287c9414a21f150b4982a4c3b7208a30f3e829341432337d05d88782453ea086106128254441fa0a91062a87584126238fd856085c2c3de6080a907ec20042b023d010b7987fb46a2a1ef305a54cdf660ca36e50b6a4f5f66afa383d0fe14d5f6133a3a7d0b938229c3db60bdb05e387dec6cfb1643059e82ce274fb169305498be542cc60c130b2185564178e32890f6d82dea60fb0c0104ce89af415b61cdb045d8201c2e8e0a410bb8884f43f86375d0eee8a4f46d7a0bdb0fbd85f1c674a16429b5ec7aec74b926bd84ce875ec164e3cdd059c8ca241526097d1380492f61802363d121e876042ee2213d17ae4bcf61116287505f9855cc2f5609e4999ec319439e609f30579857cc2b561d5b1b5a4a4f612b21de305c2484f63f8e0c2712ea8c5726c7b08430fe187f1c184e0adb0aed8736c587b17470bbd8ce92487b2f5d1c1ec209c184e1edb0aed879ec2ef61f2713eec2ce42d261663064c4cf7610860bb891eec26742e8e1f47056d87b6c164e1d270549829f418253edd8b3182e0c2d2630d50fe14eb762c76167b0f7d829447b693cdd8ee387f1c164e1fc30b498598c2c8530dd860085be43b421cf897aec76341445375d84ce8598c15aa1d83059e82e0c2d2617270f6d820ec3c761e5105104c5763f8e0c27056d8576c117616bb1d2ec202415112a5d92568f174132e27549e2ec2994133a099310ce85c0c3e061f170a6e8734c512a0a9319ce87f0c573b08050fa74ce763f8e0c27056d8576c2a4e16bb196a8304a533b16050e824c67615e615aa90cec30042b1221d50508874441622171106338799c3dce0be7048b85c5c3d2e0b810fc0823242d923a1d148e88da42d122e951f1882c9c15b608bb04044d4762b02251d8579873ca723b17a50b7c4a4762e8e1f47056d87b6c15760cbb040485a22743b099315568c0742e8e0adb05938d0762d260a9305318578c2fa5301d85328b8545f2a0b270b9387c9c114e0adb0f6d8576c17b6097b0afd85fec100e0c470bd3827ec140e1f070f238551c3a0e1f7b0f028293471da080505b34d3b63e1624ed8af98572a71db0c6504c9853a464ea081704c68b1d418ca0a650f498264c123a16b30fa9876942bc615ed0f8a82e14104a0b251e4089ab42ace0bf9175687f0c2df21673054182e0c3ece1ded05c685b54115a08e104e68228c4b5a2bc50ba982a742eda1e33048d87bcc11b525ad84ad8ab9415e60a9105858e9542a612ead856185d0c2eb126ad84ce825647f492aad855387a9c15b615db05938231c5f2924ad86008562414ca099d05b485f94142a1d150e7485ba4596a1d11058885c443dce09170b8b87c5c3d2e099705c087e044aea1567157a88da45c2a3b4d059385c9c114e0adb0f6d82f6c12f615fb0bfd8201c188e0aa70f3d8791c3ef60b3919448bb3412b21ddd0b31822f43c0a22750bc28578c7b192ecd86328267413261ce71ba685acc3ea62e0d0fe18288c2df20b3d064687d9c19321df904218ca326e9b314d142687f0a769b099d0b4982a4c7c62166305538777415b6097d0ebd8ca22629b0993059385c9c114e0adb0f6d82f6c154e1e7b04fd87dec2fa60b391aaa8560c1931284d84ce8f744164e08a7056d82f6c12f61f7b1944859f42d8608d89ec6c264c5f2a0b270b9382b6c3db60aa704fd8b1d27d1b1e9d0b7585c6c189a1f5d05ea88642651b0c65048e8f8c4164e1727045382b6c3db60bdb045d825ec2bf60c470bd3879ec3e0e1e470aa387dec2bda0b3919448286429ce084517068dd644c192e0d856185d0c11b1260d8632826743d261fc30b7c82cf43ece08d9064c85b543e4a39150ef682024149a08ad054482734176208a314fa87d94144a35f5854e897d62ea639f594588786a53eb0c650f82854ac3a560af30f798256c3b5636b4957ac2674132617470fa38231c15b61edb0aed875ec164e157b0efd87a9c651216930549825f414c617d30af187ecc2df2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6a9fbdc26842eb12f7b914282a726ef7085b143d8296a76f717130f8985d8c46f70aa30ba94f5ee2d12239513c04d5ee7c022f8092bdc2fb4106a1e2c94bdc2674132617030f818208a5cf72fc111e04d9ee180215e11baa4e9ee77761712953dc31943a621e310472877e42e260ad110998216a50f70af30af98546c2d3a0a9d1bddc7db42eda36ba9dddc744c57771e4504314ceee10021e9d0f0d8546c15e615f30e79825ac6b9531bb8f4987ffc3d661d42975dc59d42d6936bb84c487a4c1096095b10d84caee13121d310a9885a4417520b48925dc982c39b616db04ed82b6c3db615db048387f1c3bf60bbb0f538eb447a773e01169dc5b0c6a7729b30fe1494ee10020989063287a743d261fff1dad896ac13020b970b80859747c5638ab0f0d8246c2a361d1b057987bcc2be60bf30a858212c2dd617eb0acd8256c11b60b8b04458d86c7cb61d450b0482824520a1cf105b2877e416921f6d0b4887ec43c620c4d0568857543e6a0ab50f1687d8c2c2617530ea1878cc14ea39f09dadc20043d3a0881064082a0471562aab176587d744d96177d0fca85ad27cb7080104c4831943d3a1e930fff896ac13021de90bf482e5c120217010fce8597471563e2b0f0d8246c2a361d1b057987bcc2be60bf30a8587a2c10960b6b0b7585fac2b36095b0a6d82a2c3a5614eb0ef58266c11b60a5b04458adac6c36291b0ab687db42eda0c4d05a485d4c7f5616a50fb1876cc3e6a152d0aea826a416861df90a984a46e75d635eb0fca854d4189a241a9b0dc262418ca0bed0ff682d242d221d310f18877e415a1241b84c4831943d261e2d049682b8c3ec616130ef8826a42ea615310f1882d943cea1e329af5c7a4c3ffe1f350aea87ed412ea1e830419828cc3a0a1fb69d75c262418ca08e50f228244c2a261d310a9885a4412e20b490ff6826a4165a152d0a9a8333418992b6b84c4831943d2616b50fca831347f56346b0472875943a6215310b48879d416921fed04d4854b43ec61e130f1985d4a68d71e930b8987c4c3ec617530b5187eda7f5709890f4987db42eda1675137482d242ea61e3104d48d6ae3ec6152c92d5c20043d3a332b0f408e2ac5d962aab0fae85df475570bd5055a4aaae3d26171b044d82bcc2be61e1b0ead89caa71571e930b35825ac41570af30af98256c2a36272b8b4e82a745657176d13484ccae4f16362b040087a74192a0a950f9a825ac2be6151b1f15c5a744dd20a9c9b15c31943d3a33cb04728e52c3eba177d141582ad42d6a0c5518154a0ae41161e929815c20043d3a1fd50bde856042e261cf305798216a679708010f4e8fd2c413235cb976587d742efa29cb855a85ad43faa3ecb862a856025d9708550a7e85ad24d971e9d0fae85df417aa14e3055a859ac12d60af30af98fa342a36176d0b4e4fd2e39e609f31ba5c2bcc2be60b0b0f0d8292c6631234b840087a74192a0a9518b487c3a729708551a454a52e14ca1747046382b6c2bb6090705dd8e92e75a21f149525c2f5429c60ab5139885c4a589708010f4e855b43f2a2cb10b4e85a543f6a1e1b057982daa4f1709890f4985c6c11360af30af98786c14961d5b1cc5c5a74153a1f6d0bb6886c27d171e9d0f0d8546c15e615f30b8d8296c3eba177d0e7185c4a69170c650f49875cc29fa16b51045c59ac12d6156b0579857cc17e6095b0a8d8596c2d3a0a9d0b8985db47751390b8af982caa52170bf906324c42e52c615809085c7a7412b63c0b0ead4d82e3f6a09749305c30043bc22f129505c300429c209e105204f02e15e615f30f658226c47661f5c9405c300414ca099d04c98ad4414462673059385c9c3e4e0ca7056d87b6c2bb61fdb0e6d856ec12f614fb0afd85e9c10f60bc70e83826ec75a2263305208a6cc3bc21ec10b6087ce4191235730af2822cc39f216f90be98590c141a08dd1eb9c59cc2b0a1f589ab9c562414ca09930f8a8d88c2f4a1fc90be987ccc2d51267384ce8264c6b663db30ba387d1c118e1d3d0e9982b6c3db615db04838771c3bf60bbb19d98590a77671e390b5c873e267673ad114d948ece15fa3ad29ed9c2994198a16929ad9c299413260cc514284a6ce2b120a6504c987e0c2fa617a50f8a824943d721fc90be885be279673f630fe34b2ce133a0aa70f5382b6c2bb61fc704638da0414452f3384ed8dcce47863e009399c2c9c3d4e0ac714994ccce15461e329199c200413121609050487ec410e237529499c2994118a2cc49099c2bcc2a153e338ad1874625c671d3d0eee4d8ce174a1ef89319c300414ca099304d085a845f460af90bd28e04c3e7138338400826242e36089b064d82bcc2be61ff305858292c2fe6153105a4855442b0135d394e9874124ba7171b057982a6a53a71ef30e954c74e169217530f128bb4e2d4a09e49b69c54f417b126d39bb187b2a75a71e1905ec4ab4e100209890f4985d4c667a095b0bad8560415e61ff305858792c41c615309ba9c560429e20b489da9c7a744ec60bd899a9c5db43c6523538ff1875f27aa70b510ac04b54e10021e9d05f48b14a72a71e9d0eec85b64187a1d189f29c31942d460a250f194994e18ca0bf90b474a94e18ca0bf90f5b4894e2b0216190b6c4b14e10021e9d0ef485b643d6d28538b6187634104520538efd87b6c2d4d2f938be98de4e3bba28d50f534ee4e6e4616f495c9c5b0419121ea105204f64e14ca0ac30bd287f0c3e2a0a2705ed82c1a43271d8d04fa4fa4e18020a6504c9826842d422fa30a7c82b0c3e722c938a9285f4a69270c0104ce8570429aa0a410eee8230c5f452f138570829026e2716f304f987bcc2be60aeb0bb585ed42fe92d1384c98760c3f860ac310f24a44e15da16a89889c2b6c2e8e36a49f09c7ce439f12e1385d287f226c270a87056d85d1c154e3e011b524884e2b4e1fdb0bdd4b04e3f861f7905dc4904e3f8638138fc185f4a5027099d194482ce42cb22fa497f1c2994132617470fa38231c15b61edb0aed87bec3bf61ea71aaa85f4c1586391c90f1c59643bb9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17530bb185c4a7e5f1d8d0aaf4bcbe3b2216d1052049cbe14ca1e990acc830bc134a1e6e9e97c2a9c3d4e0adb0aed82aec13b62a0b191089b027c5f0ca111b14b8be2b1a35b69b17c56ec4be20bbb0bdd8576c3fb608c70ad38bb3a685f294b15408ef3c75a215bb0bdd82b6c3fb61fc713e7c569c5a493bcf85328a52c3e2a2a81048382c1c15b60bdb05538289c5a4931cf8ab687a342d393ecf8ac68fd2a5d9f2a8116924db3e29f615fb1f094eb3e169a08cd05b6825c2459f1e9d0f658772c15e60bf30b8d8596c7d8e1f5c9067c7c4c4bee0bd897a7c2e642b01374f8bde832d24e9f1e9d0f7787fbc6bca15ab05d58b53e15e615f30b8d8572c14b61f5d0eec8f93e3f7a17129727c26243d3a1e9305d685eb43bbe0a3f1e27c22743eba344f9a7d8786a489f1f0b0b184e13e488e099c9427c5c7c153e0b9f1bdb8317a5f1f1e0d18c74de3e3ada358e93c7c262418ca084b061582d24194a17510ebc4d63e3d26095b0a6d876cc2ea5318f8ac48247439ea16f50654827b24d1f15f304f94ea3e772a1d8a9547c20043d3a0a950f4a855bc2e3e21909247c5b0c15f1388f8ac4873d42dea0ca91b874fc3e3e5221929787ca94c5aa5370f84c982474166609ec9587c3004133a1d95042f8abdc77263ea30ec34e43e658a33a49487c21442d51310f84c9821443dda2c0f0be94d83e133a0993066187d0c5f25320f8bd087c32441f1fb915138588a581f3d9315fb87b6c39f609fb15fd4c03e14b61f129007c26243d261d490fc487e4c59ed3bf78bb08560257ef0a6504c98541c104e1f15053987f0a4bef3b310ee54e7de2c4e1fdb059d4c7de18ca14e91b7b4fbde2dfa0c651b7bc2fe42b1a08e117bb4abde1802099d04ca876542de92cf79af2876ac3f561ef30ff98586c16363f778a7685a725eef08010f4e88264156a16b5054a8e5dc3bd20cc10a9e8c31c458d3977840087a745f6e0bd9193b85d0413961f9d0f79831ac2aa93277863282fe42b1a08e105ec882642b960ab50b5a857cc3e1622c697dbc56344f6d37b78ac688d2a4f6f08e1063285bf417f22b6291dbc76343e86082296dbc2144522535b7904c82ad4458e16b494dbc299410ee39370b0a856bc195e0843045785cbc4e6e17af0eab87abc7c020aa70f5382b6c2bb61d7b04ed8231c6e6f260b19d249cde180215890e8885c442f920997169bc7ee47c022537929887bea726f15af1f1b8bf5c39de2e369f1bcbf5c163d2e378bd78ef5c155d263785328eb444c16363d059c82dec2ef62fa70f6d8576c13f61d0705dc823e43e292fd78b9785ebc115e3bd78eab8539c552e376712eb4f75e3af617db130582ce24baf1eaf06578562414ca099318cb8e95c2bca152504928c55c4c160ae10e6d85b6c13b61ddb1f7182b6c3db615db05ed875ec2af60c0705dd87a9c3ff61e390fe485f4c3c0a1fb3170685fc42f09315784c98d8f416721d7b056d82a9c4b013a5784ce8ee5c15b61cdb0ba382a9c4c161ddd19d282dec2ef62fa70f6d8576c174e0c2716894ee5e3af61efb0fe382ce4177229c71305822e413b615db057d4c65e133a17190eee85d1c15b61fc70ec68588a552f0a6504ce873745dce0b190f57832bc108630170a92873b44e2e0adb0fe389d9a4e2f0c010ac48736c2b7614fb0ba3829044c163ad119d28d8f416f61f7b046187b6c17b608b904fd82e9c3d76355505598cea410a216cd0fe482fc41111301786008264c5bce0a411305855646c7a32890ba1875ec4a6217d296f3c264c39b609db056d8576c3f8e1ea7104087f0a5dcf0a6504c98dd9c48ce1eaf065787b6c2db61dbb0e7d827ec2d4e39670a9285f4c2e86260b1b1e4dd9e10860cae93b3c7d0c3f853b6785858222c15e60bf304258746c438a0a9c92b3cc0543f8d396786008562414ca087905dc87e4410a208b9052087f24118616590ae882e944bf61fc29233c267416f608270f1c859f43f853fa78a6a873d25f4f1d7b05bd82b6c3db614fb04fd822e417713da7842187e342c4535a784c4831943a621e310efc8bc1a434f1e9d0f498240c3a061d749353c324416913aa7915382622554f0989061482642454f0ba905fa82b42594f1f0b0a8d88c62494f15890fe4857445f8d30a78579857cc1096151b0b4e82a743eda2e409593c2994724e0adb0f7d87f1c10f216150fe14e49e2b120a650add82a9c3f923e01049287f0c10f22a2795d28209a644f17210ac04889e1312169d054e878a46a320991042582bcc2c1520278b4e8eb1c15392fc78ac482994133a1cdb0add857ec2e8e1fc916e287774174a08c30f7c4a71e3af61efb1609878e27d8f1e9d0f498248c2a460b129d63c2db43ada36ba9963c59d42d3922c784008fd2c2a6226470e984931e2d3a38c78eb68bc8c2ea530c78aaa85c2c3de60c6a97a3c2db45c8137478e79827cc15e615f305258dd12468f08011d2382e2c2f1615f305f987c2c2ad615310e9882ad42d6a26478b908aa1a748f160905048a3143e1615f304b58a11a688f08550b5a4911e470e1ddc9c23c811c508f0ab51f4385ad2408f166b04b582bcc2be6084b0a8d8d01a570f0bd105ac87be2470f1747046382b6c2bb61fc70f538f804184531878f7c82f4414813e87840085824141208c1045085602550f17410ac04ca1e3c52169c9143c562414ca09930f8a8f64c174a17d30fe487bb418c60ab29783c2ea415a1370785328267413260b830fc1877742e8e08c7056d8576c120e1ea71f0089b442fa53e0784ce8308c10463e0104018de4a540f16c306114c81e2b120a650add8b84c480d340797bd85a72480f0c010e6d853ec2bf60a410f9c8c3725ff71589053282ba43dd21fc895fdc22e43f7133fb840087a3453953dfb84e0876e25bf73f7b06004d7ee3cd2167292fdcf2cc3df139fb8bfd8201c3c0a0b8490fdc5b0c3df13efb8fe4874942fa536fb845c85ee24df709a505c24ebee18ca0c250fb687a442a513cfb8f0d8ceec69f70af30b8d493ee2d1a1dd5055a4a3ee2aaa0cb4987dc2f2c3fe6) (ReplayFast.packedGroup 6 0xab50b5a832842caa1580b070c56341002496132b082bcc39e643610ae582f2c2be61ff30f85875ac2a6216b5055a87954644d4361840087a7417b21dd90a9e824649182310ab2b0c7a743d96166b2cb0c2f642a7a16b4a4b0c7a7494c21cf30b7985fcc15e61ef30ff982c2c3d96166b39908742c19361531369087d7294c308013a3082bcc16161ecb3990874c417b20b410ac05d18610021e9d0b8d87d74ff420bd90eec82e642b020b410660923043a617fa185e587fcc3ad64820a7d0d5d0414c977a1a39087dbaaf4336550f4e59e863d3a274f049e87c4ab74316b535d0d3d043d394ba18400855b43f2a5c2120d082bcc2cd615eb0f0d82e6c3e6a16b50f8e85f5415fa082d0ac085d34169a1e710fd1506863d3a0b6b0b8d932843eba0afd0b5a879ac12d61d6b0f79857cc3fe614eb0a8d82f2c8e820bd90fda858f412e94ca18400823f467f60bd50f35825ac3ad653c10f79857cc3fe60b990a758546c1796158123a082f6416821fb50aba51c8618ca098d32909ac862c8a0b2ea590c22e46aa97321840082c2c3d9643218a9882c843bb15d218ab682d32da4308fd127d8776413320ad0b290c200414ca1e9d04568313c100a6ac10e98854c415225c210ac085f54164253c10b7e82bf411fa161f0fae853cc2e360af30b3587cd43f2a70210a77570863d3a1cf30bf982bcc3fe6166b064d920843eba0afd1a235208611fa3aaab810c20042b0217d50590875443a4209cf0b619db04a78216fd057e8587cf10209ad152e8fb74878153c18eec8c3ec156943c1ace082bcc1916174b0f65854ac173615711ca985e8c160959c18f4e826742e56171b064287d7410de0abd15568777450162cd0bb60c7a74141223470ac582bf411fa2162b560c7a7416161f0b246082bcc2be608550e7985c6c12d61f5d047e8cfeac98342413f808288c790268c196918808a91831e9d058587c2c15e615f30b8d825ac2d6a4f41857e823f43eb9574184028313ace831f5105a451d062ada5a40bda0c7f1c184e0adb0aed85d1c2ef6634199d285d3a86830c010ac48bfec2e620b310f688274451d20a40a2a0c30042b122ffb131285cc416622f2f0fe45850639b609db056d8576c3f8e1ea716925d9063f8e4a40ab20c300416aa1f192020856d2b4830a8d05f687c7294830a2328408588aa4830a231cc08588a84837f8104c95f1064d4e1580ae20cad443b0617831b078288aa883156d04c68caec3e3978418b7b85fdc8a022d52a420c267414461623053e8b8ca80831fa105205fe062e8e08c7056d8576c3f8e0b270f538288c2c4616930549874cc44a17381860085d1c118e2a0914045f606133a09930af18778c526175818f3885602ab0308010eec82f642b3216190ac05a606144648810b115c60615e60c2aa8c0c7d1414c9618184c982474fe020a230b118808c164e1727056d87b6c2e8e0aa70f238551c5a4a22230ee687ccc2bd97c81bf808288c40460b27056d85d1c154e2f80a240cb2cc2fa57881866282992b10315f104c25a2063fda152ca440c7e0c1706360ea840c5e0c3b06360ea040c5a6412f17f0195a88b8547ce22386a780c7af43eb977018f4e87a4c18660ca31e275ec063d3a1e930f658772c15e60bf30b8d8256c2cb617530f8985c4c194655018a7187d72ca030ac30e7c51406736a0c64bc80c5c4c3e260aa32080524063eba089b0af98756c82031f630ba95f8063eba1753044d857cc3ab576018f4e8786c5a9e151aa300c75e410b17a01840087a743d2624df14ff8757412461d23054b85cdc173a0c5d1f6388b3c10b60c5b052d82f643bb20af30f79857cc39e6084b0f0587d2c3bd61f0b05d58546c57de37ef05b6855b42b0209910590858c253ff080104c4831943d3a1e931e3f87a0411620ab10b58878046b7e085b062d8596c15e61ef305f985c6c12b614db0fa5874ac3bd61dcb0ab582f643bb22dbf046687d342a7a1d6d0fae874642ea6087d0fde82ef4160a0ab50b32854743b653c7f840082624737e16110f08858046b7e0a5b0af98913a5f7f0c650f4e87d743c321e2504f282a94114a085896dfc7a8c7c6535bf8f8987a8c593d39bf8f4e8f17c557e0af30f658216c3bb217130fde8bbba557f1e930e798212c2e36095b181f8c2fc3e262cdf11bd4c2fe10021e9d062d8296c2cb61ef30af982fcc3c161deb0f858546c3b96089d05ec87764787e158105cc82c8466de1f5d0f51854f4199a2aa70b184f0fe10021e930fa083304199a0aa313484c0fe10020989063287a743d260b6d0eb682d242ea616a5166f8316c14b6165b0f79857cc17e616ab05d58772c13ca0bd90eec878943c3222df8b0c8bd3c3eb92cdf8b8985d8c5ddd24df863287a4c2fee2d530f658272c2b961dcb057987bcc2be60bf304ad85aac1756151b0b2d85c4c3e260aa30ad18f07a7cbf0989063282db43ada3ac705a48951444bf16a51ac74f17e10020989063287a743d260c950f4a82e7c2a02179d164f8216c18b60a5b0b2d82bcc3de615f305f98212c12b61f4b0ef582eac3b960bd90e8c8568c119a0b4d0514824143ada3b6e964fc31943d2617130f8982a8c2b46391f0e8c82f643d9609cb0ae582bcc3de615f304ad85aac1756151b1e0f4e47e18ca1e930ba587d2c11960af30f79857cc12b61dab048d87aac783f17530ad9826cc13ca089d05b687892603f153d048c8ffbe196a2fef8650856026fdf08010fa08330411992bef84008262418ca089d0fa682d3411821d190b3882414169217a904f24bbbe13120c650f4e87a4c3e262daf0f5182a8c2b460b6d0fae85c6c11360af30af982aac2b560a4b0ead8c74a76df0b49176985d4a66df09890f4e855b45b5e085b062d8596c3cb6377b057987bcc17e61ff30546873cc10960b6b0b8d82a2c29d61deb0ee587e2c46661fb50fae82f643c321ea30a9e858f412320ccd0bba830a412e12daf8f4e87a4c2e261f130f5182a8c3eba171b044d82bcc2be61e1b0ead8eea4113922af8f4987b2c3b960af305f98256c2cb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f4bb14c200418ca0a6525648560439e616f30ef982bcc3de60bf30b0582c2c3d96152b0b35857ac3c361d0b051587fac12561d310a988fd2c112215650fb287394198a7811056f92724132209890ec482db418520ad10f8e85d3c18f2082d042185d342c4615350fe38209c17b20adb0f6d8286429f609fb1b7d5272613121f35055a91b243b120c2905689582412f216050e6c85414135d46c984c482d24175209a9252452b262c420c65216498b262c8a09aea164d6a2415e617eb0bea8262414ca091d38a48546c3a3615f305f98572c12d6088b0f9a8d58c3a6215310bca82864112215510ea883314f0220b490617820a42d86174f05118210c104e0a27159387b6c17b60ba50e7482e1c2a8e0b070f8a9062413e9714984c49de242a62170b0f8587bcc2be60c6b04b587cd42aaa524905a487fb43de24a498f8e87934125952498ac48319414ca099d041482db43e3a169d0ef685594ffc20c2f0b618288c3f8e0adb0add857ec110e17870fe485f44174a4708bbc4c26242b120a6504a8855443aa20b490617820a42d860a230fe38289c15b60bdb0add853ec2bf608870bc382a9c160e1fc905d287be42df27e890f9c506262a4a09ecbf44c2994133a099306628eb443e2a15250be985874f6115a8984c482994133a0b0b0f658786c6ac61d310a9882864112209510aa88754416920c2f0f1485b0c2e9e1f1d05118210c3bda1fc7159382b6c174a15fb044385e1c8e131ef93d84c7c342afa1e34b584c560439e60af30435859ac3c36085b0b5a85a743e261d4d0aaa554261002084b052582bcc2be61ecb0b35827cc3bb22fef055a5042610020c650aa285bf42d6a0cc105ec5582618ca1f2520405182613121d310a9883244ce814a09853291024fae208050ba78753cb8130801259893026a7a2158104f997bc47d9d44098f0182f7c90121d8d0eaf5202683e26ba123f897fc4109677f12c7857fc6e3e25df104ad9dfc618aa0af30b3585ad28fe31e9d0f0d8546c15e615f30e79825acc7e333fb0b5a9f7c610aa1f5caef8c2004e3e2095b0ead82bcc2be61ecb0435859ac13e676f10ac05c7c613121e9315e28e62a83e3089b13c597bc62be62c62b778c262453621e92bb78c200413120c650f4e87a4c2d6a0ab50fea832843bb209d90e72854f4153a169d0fae8226c4f1615f30aaa8756c536158f1840087a7410960a4b0579857cc3d96166b04f98226c2b026ba10b5a82ad43faa0ca1268856dc6578a73710b4e52dc63caa16b4b9b8caf14710a0a9cb1b8c7d743caa1580beb8c319414ca1e9d0f4998ec439e616f304f9877cc15e61ef30af982fcc161608eb0f0d87fac14961d5b04f5854c4d7623ecf0eb98af1412061d030b8b824dc2bde17df065f8331413121d8d0aaf9a544657654411a9182d24189a0adf0617826a4135a2a5d0b61854b416c60a93059387c9c15b615db05538309c50161fc2b5d8c26243d260bad0bd687c72c763080104c4831943d267cb1375892cc42b0253d105d685eb42a7e41910f8e875cc2a8a151b3b00857cc2b964360b758c200418ca1e930aa9832fc3ae615450b7e8b8bc41324cb10f8582ad47c5e1580be58c284cf7a27f312598532c6100248b10e988ad8c3e160cc10af9825ac2d6948b1840082d042e820bd9187d85ad2fe636f313598874c2de63170b0f79853acf6623f2eb398c5b642d0a0858bd98c2a4418aa21a6b598c2a447e5d4b31a29890644d742171b044d82bcc2be61e1b05258756caa632bc5165385a728a63080104c487a4ccc620bad0bd687c742a361d1b0af982fcc12d6088b0b5a85d043a6166318400831943d3a58310e728b8bc41320b0b0f8592304156a0af30af9879541982171b0ae587d7410fa09d8ac18c2004c06248c10ba08330456c560318400831943a622e2f05a0855943eca450105ec59f46161629231db35ef461002158136e885bbc2bde53d1a6c89604415e6171b04ad91c42dba31e9d0f4999a4415fa419126c88240c3a061717049b85f7c17267151058585c2c3e16088b057987bcc2be60bf306058212c3a96162b054587d2c3a5616ab0a7585e6c2b96096b0e8d85f543e6a1d8d04c48557c3f2a17a334a882d242aa2098939a882a74670a15a90bd4855c415420ad90e6c85664faa216050b8287892e6a30c650ab287d9439ca7d518400830242ae21fed0fd485bc43e4216050b6c96546160a1d18b4a8c5a443eda0b74b8a8c200413120c650532854c43a6217210e90855443aa20c2f0ec685b0c2abe169105a485d3c10960c4b052582bcc3de615f30f65859ac3c361feb0f7587cd42f2a1f950b3a82b7c189a169d0e72874b46ac60b63050c83314135a0a93059387c9c15b615db0add857ec2e8e0aa70e838309c75a229b31e185364613126ba10b8d8226c70660af30af982c2c3c361d5b0e988af14650d419184c487a4c175a17ad0eef87c74689e6ba0b348c200413121e932c0882bcc2e36095b0ec6962448e220bad0bd68797c3e3a151b100a857cc2e42096b055a562463d261553284885f541569509184008319412d61d6b104c857cc3fe61ce50f8582f2c86414711840087a74578a2e2f104c87c2c91820ab50af9832843faa15cb2688c7d742a7a09d8aa88c262418ca1e93056285b143d8a09c50f7387d5c29ae0c770ab782bbc3dde09ef0ff78207c3f120c490fc99de8418ea6b2120085c84614ca09e915058f4bc5cf62d250ba38231c15b615db0a9d82eec8a81781184d697782b02308010585859ace02315310b9082ad2c0230bd50fae50046efc249e0bff0c7a643aa215311911879e2efc36ba10b8d82bcc2c160b0b0a95820042b1a61e10e988750416821505059757786fe02424105119a3045a4955e18632875ccaf4209e518ce85c6ad3c33113054352786115a60e0b8f0c5f6c46026140b0f0c26443a6141e18632875cc13ca15ab05d582bcc2be6171b0ae58296ccf423b52b570c20043d3a0bd90eec963842cd6096b0579857cc2e361f0b0fae82e642b020b410e98563861002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ecf0ac082624f90a0b4915518212c2d3a0af30585857ac14361d313c1c853b2f90b080104c48f48c3c36151b0e8d82bcc2be60bf3066585cac2b96088b0e98854c416821da90ba8826a4ce614f05b3829dc162aa22b230a9859c161002098905a48312c72ca1ef30b90874843fd61d2ca182cc73c46627098ae82c26243b124ff9348287db42d3a1d1b05f98222c734969058400826247d9e1581104c9e8142d3a0b6d0f14874c42e161ef30635918162aaa7678bd02c26241236151b0e8d87bcc2be60bf30fa5874ac2b967b290445874c46ac61629061487364160a3952b402c20042dfa1f131167877642cb60ca105f9855ac15694ff984008280413120c911551874c42d3a170b0514824a43de61d2b35bc50fe618ca0a650eb987d9439ca15bf22fc82014199d45f9b33c973e4adf25ef904c491ae415e6084b05a48554491315ef984009f3e4a4f20af33c3c55be63eda4af9217c87a442f623a8f0b0452be610020a01235c82bccb8f142f984009f3e66e8e1580ae7cdbde418aa54f8a67cc7ed429d61574aa7cc7ffc15221d31058585c2c15e61ef305b5853ac13361e830eba857d43f696f79babc92de415e60c8b0a95857ace132157135bcc2c14175d4b7984008262439e6084b0bf585604169217d50f78874b2eaf31fff0fb6959e415e60b6b1cd285c2c11161ef305f9853ac13361d1b0f419a544b4821fb4bb3cc5f543e69567985858e692ccf3175f0ec69a9e2f4f315d505f6878b2d4f37639283c919a413bd527984c48212c2fd6447905a4571e610021cf30bf58560415e217d50e96511e639e26880bc3cc20041616158b0e98875042c11507984009cae4140216550f9a85754fb725bb9057982c2c2bd67bb9bc1c874c2b7731fff04258332c2f9617eb0acd8550ccb717db9864882db414e21d310ba68b4c42e1565b984c482d243fda152d04d4827c42a62170b0f8587bcc2be61deb0ae58dfbc2db208590b9c89e3a8d73080105858562c2a621d2105045cae610020989399c82bcc161615eb0a98874c4b6727f3905a48312c14961ef30af987fac13e615810bea874843a597f398400826241752155104d4854b42b021feb0f7985bcab67309890f14830a43e99733984008262439e6084b0bf5856042faa1d2d0f16874843e421ef10e8e854c41692170b0f8587bcc2be61f4b0ef58572c3e9a16711ca95d8e61002166b0f35825ac15e61ef30af9873cc2fd61deb0f859e204f02209df0a98874c4f07215810e9085c843a5978398400859543a8208cca41cd2824eab240d8a81cc7394ffb160398b499210415257fd98632855943eca2bc522808256c3ab60af30af9859ac11364ad8a5ecc73cc13e60af30af98786cfbb31d5b0b4e9bbc415394dd984ad8546ccbb155d98ead997662d3a0a9d04c487a4c2fda1fed1f825c76639e617f3057987fcc3d96166b064d92b629db31e9d0f35875ac3de61ff3063582f2c6da61554a56cc7a74d74265610eec82ad4f9b3087d0fae5736610021e1b0a8d82bcc2be61cf30b8d8572c12d66ba10b5a9eca417b20cc10ac05036610024b3131ac90644d7621e1b0a8d8746c15e615f305f9873cc12d6088b380885602c6b34c09040050d669012419135d88786c69f647f0baacc29943d3a1e930f018240c2a061d0305818554c2e2e09370af785f7c3b3a085d062990264e1520801284c971643c360af30e798212c2b020989100a9216441c55c5984c494664eb320cbf1d2a830bc9732485905a49e204a0b14859b4a885a446241505984008212c14960af30af9859ac13e615810b9085b0c3e6a0a230fca9366415bd4b9984c482ea43e3a156d0b6182b7c1446788126ccc26b4fe01759984c4831943ae615450b7e82a742d3a550905d488e42a3330c65374c90666197e1d732f4ccfb3cdd616e99840082624142639650a9882c2c2e160af30f79873cc18161d4b0bf587e6c29d6158134a882d242faa1fed0f7882cb43f520aa1044287b8a913314f110aa5c2663f2a5d20a84cc2a4462427b30a04cc20041802155f0afa9a2a4140216412c549c78414820c653164826242b120a65265885bf4197e42190f0d8746c55460af305f987aa43b12088b13c7874c4185e16c30ba79e204144608433c0887f1c104e0adb0f6d856ec154e1f0705c387f2475a2416904928c43a84330a6524f4997a415e6084b380c832443a621f0b0af9825ac3e6a165521345c0661312278f05a4830bc3d5216c3051187f1c104e0adb0f6d87c1c170e666904c4859342caa1f3504b5857cc3e161d310a98905a41752096d0f8e597a610020b0b0b35874c42e821f34a4f4c200414ca09d50a9a971a412a27a6923b48212c15e60b0b0f65857ac3a62089105a0875042db2174f054c8210c198a16233c0887f1c104e0adf056d87b6c29f615fb04fd87c1c170e6f692fb48864c12da44a8afb4d59a413396f69853285ee410f208b90af2887ea8ed309890ac482994123a0b490f5485d44185e16c3051187f1c15b615bb0bc38751c3f921f0d3c4085d3c75a21e1d042182144124a2c0ea0b4c26741122174f04218e49c13ea5669845e87b52ccd30adf2334de204f0217a698532832443a62170b0f79877aca9524269856f83314f0215c6984c48319472ca1531058585c2c15e61ef30ea5830ac10161deb3754820a4192254a9056f9aea4185e1d790abc8559439b2169d051482b02d753158905328264c2d860bd1051187f1c104e0adb0f6d856ec2f0e0aa7190382e9c3f921f0d0421877b42c3a1f1d0be9825b42a4a3930b754c262418ca0a6505a489e3c3fda0c2f054e85b0c17a2156505118d4543f8e1e6f056d826943ab215fb0f7c552a616da0a712254c7c74105a174cac54dc2a414c968a98532942a4e15308050ba7542a610020c652994832fc3ae615450b7e9ac24f65215f30f858b8baf65308010ae5825ac3bb20ca1055a54ca61002762904258292c15e615f30b0582c2c10d6166b0f0d827cc2b0216210400874c42a6217210f9a85554a4920990b714c5e0c3dda) (ReplayFast.packedGroup 6 0xa410eee858d43e194db58600966d4117242d50bdc8774461c559b586008562414ca0bd10be8829043f920b19246a57ad618020a650bf2828543f720879045c82c645b8a16c318c352ad615b61edb04139d2d2c56b14fd281a50ad67c0267352e5ac269c11720bdb0b7d5d2d62e8e0aa71f00912d6133a0c230b11831f4916b08030eee5c2d62e8e08c7056382b6c2bb61fdb0a9d82eec2fb6367b22a059cd614ca1615169b5ecd618425f68ad9ac30042b120a6504c9824942a4a1fc90be9999542c3a715505d08f5caaa6b1589053282674132609250a9287f242fa666550b0e95b5417e216730f86879f43eb1763584ce8264c17661ec30be98777414861533043c822f413e96235853298d5413257c358ac48299413260ba50bd287f242b7617bb056d87f6c3f8e15a71c098308aa06b1e9d0f4987c4c2e2609a30b518238c39c67e00abeac20043d3a15e90b3385e5c2cee15770e7b827dc101e7dd4a1eac7ef43eb97dd597588212c1496164b0579857cc17e61ecb0b35827cc11366ba105ec87764b6aa1f5d26ca8bd3abdab37630f0d5bb5613125ad50f495db56cdaa0988ab6ac5fc4aca966d584258752c3f520b48ad6ac5fb43fda2ce8a56ac56ec9f2a0adb04fe9d90285ab1589053287f1c104e0adb0f6d856ec29f609fb0fe4822e4124a1fb8a46ac249410f170d58f7d827ec15b61edb0ba38209c932a1f4306115dd563d3a4b552daa87d749b2a1d18adaac2004603e1e9ca5aac20044216161917a758d563ee60b730be95f55612da09f4aeaac286410f16d5584ce8264c3b06178317c9595562be6089b35d05e556132617d30eb18278c192571558b0e8f852a2ab360f1c275855610e61f0ca0aac56241326091d0554832cc13d976559d6882222acab161d0eb45995613260c7b0553875a42c3a17d2a52ac241c160e0adb05ed85d1c144e4994ae2ac31943e4a169904f2914043bb215ab1a7d9ae82b0ab0b310b9887b443b220a40a82acbe04144617471ec882b6c2a764340a7cac56ec17760adb0aed87f1c118e4994adcac267439b617db056d87f6c3f8e0ac70eee85ff43b061622a6cac20043d3a1dcb0ab58776417b2087d0660832d2932b099d252085ff43bb96195b8f09c842832b31a506325fa5610021e9d0b7e9e804c62a4b15364a82f643bb2093d048c87c4c10b6165b057982fcc39e6156b1ff75b25613120c650f4987b2c139615cb0ee582bcc3de615f305f98256c2c360bab0a8d8596c3e261713065185d4c136615b3044e82794125214eca58ac7a742a7a1e3d106758c563d3a52150eec958548a2a0b993df287d7469f6086aa28ac20043d3a5c150ac0873cc2fe60af30ff9821ac10b60c9b0aaa85c4c6e9e1f5cab0ac7a742cd6156b057982fcc2e36165b1f2787d72a42b1e93116788abc2b267b00ae0ac7a74b02a0bd90ee588b3c17e61fbd0b2d85c4ab02b08010f4e8586419820cb5043e87d742e360af305cd8216c3e2617130431858b4ee017be5840082804194228faa5f2c319414ca1e9d0f499a5943ce614f338f28757416ba09230b2985cdc173a0c5d0adf85514e08971e58f4e87a4c9dca095d0aae8554c2c6e5e98a772dc39489ca284f357287f5c11ee5cd935d85ab9610021e9d3e7282e5c12021f9d21a25f396100209890f4e970243c020b89365282ada89cb0c650aa28317c156e0a0f206c5c39618ca4f650aa2854fc18be0ab70507920229ecb08010f4e9cd94192a0a950b8f8317c3e6a16fd14155cd9686ca1fd7047b90d6286cb080132b29d594172e090121a25d5969012253b055b595963d3a1f9d1ca582adc9011696584008262418ca5cc50b4087a043c9208d7041b858dc3c6e17370f9b8780416020b890424940e43d3a1e93395297b14974a159d057e995848f8a08550b5a82bcc2be61d6b066585c6c12b61eab05d58546c3fe6169d05e585db417b21dd917df85d4a8f4b31cf0ab687e5454c2091aa5d2d4e9455566ba0a9d2c7a749d4a166b04b5875ac15e615f30ff98542c1356171b04ad87c2c2a360bcb0fae85a74153a1dd927628266415a21530a752c7a742d6a0ab52d5282bcc2e366010ad52c2c2c3c3632c70e985ca9618ca1e9d0aeb94494156e15453652c5bf4f4026d253b0085a74153a67250b35855ac3ad64ed9057982fcc3fe6171b04ad8596c17961f5d2e928a1a2ce4b1e9d0b5a82ad42aaa086b063582bcc3de6171b04e587d74ba4b087d0eec5b4963d3a47c50af98546c2d3a63c50f898596c17e61dcb0ab596582a24b0a65066295f14b44a0afd052a923042d6a1d310f3587bcc3c160990ad12d90942d3a0a9d0eb69d09415e6166b0f4e87a4c904217ed3f005d0963d26095b13485909612361d1b0f7982fcc3c16088b30f05c0963d96166b256c5809615fa0a5523e2923042be61d31048582642af8b0bd704d69af128f8b1e9d0ae5825acb2c16bc5bf6282994100a0a56a9e2c9a443d2563c58f4e87a4c3c7a0c330b5a853b43cd61ef30b0d597163c36091b0a8d82bcc3de615f30b8d831ac12d66ba13b225fb163b1a5de0af62c31942c8a1556a762c31943d2624fb0eea8207412d653c10ba9857cc13321d990b1982eac3d4a09e4ae62c20043d3a60c5064a82a542e3e0a9f05cf963163e6a166b05798256c578a2098b062c3194ac8a08f70b7b85fdc8e8a16450fdb55d163d2608330fd151d165aa61ecb0ae582bcc2be6084b04ad8546caa61434586328283c3ae615450b7e9e8045aa61ecb04e58572c17960af30f79857cc3fe6084b04ad831ac2a361d6b38f89d9162aaa16b4ab22d29143c46163f0f9f97022b48b0a6506628324a948b1e9d0f49920e4124615230e9182c8c2ca61e53060f878fc117e0b9d062e8764c10a643f928225c116d00a6584a822c3194cf0a164505d75fe1612361d1b0f7982fcc3bd6088b3ddc59e16100209892e8293c14bd0a3f4b0ac082a443a620b0b044582bcc17e6084b0e8d956167a460b48b2c2c20042dfa1f1311678216c2cb60af305f9873cc2ad641090ac057a161002))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65d8bccec26743f861ef905c18878ae33b17a50b618904ac33b0ac719f49fa763fb65e9d8bed8982add3b1fc31dcb87d0c4e01569d8eb0859842b01469dae8e8a972f53b260b1b6887a9ad53b09ad152e52a763d222062b94ec5a0c3b461e32b14ec538c4af5429d8e988e69415222ad2b64ec7cb42ada47411b0555276109a6194b24ec5e34b89a55ecbc4ec7a74af423b53272685c4c3bb2093d21ea5027615e615f3042593762de3b0af30af98212c12b6151b238ecaf14cbb17b1d8b61873e2b63b5e1d06325ac7614ca0b270f9382b6c2bb615bb0e838e92aba3b260b0e6d8276c2fb60adb0aed87f6c3f8e2732ac8ec3004138216c1043c5c476100216990ea88894a823b1d510ba8947b2bc3b0b0b044582bcc17e6095b0bd58dad28c3b2df904ce5e87619361f5cad0ecbcf418c96a1d86009e734148208990f5082ee41912084305b88eb72983b158905328264cc03a1f150bd282e942fa61fc90b7682dc4dbd9601d86008562414ca09930af28fa4c14821ec10ae083224149a0bcd0ae68224c166624230be987f24158635faaef6d94042fa56ded86008ae4c2d5175ed92768bc3aabdb178d1505959328bdb0c0104ce874e416721659052c89f12a3db080104c4873cc10967c40af76c5a4c1526097d1bd25dbb610020989064082a04142216110f08824442a921de70e8b858043a02178924b68280c115a576d0ff38759cf1db08432c76c30042b121d8d256a92904aada40f538f0821443f221fc91e529b832aedb1e930f1882c2c11160af305f98256c3a362bc5139558db61616088b057982fcc12b61d1b13955d5b61086556d8ec6903d410a21f913cfa565b6109a70b52346525b618ca0967343682ab417f27e6dab36878c2bcdb1e930b4e82a743ada22b0ab36c31943d3a0b0b0b8587c2c91820af30f79857cc14aa171b0fa58572c12d61f5d35d082ad410fa1dd904ec859143a31686d860b826b4af59706d85f685754153a3b810ffa5feb612b61d5b0579857cc11367024abd6c2674915a0b7d0bfe827f43bba1747056d87f1c9b5a08ad063290cb42c8a08e6a6d6c7f9c3b1a290b04569aab4578a71ad06118210c3acd71ad863287a4c3c86360f0b6194ab43fa617670b4e85d4c29da0aa5050d9c6043af16aad84ad82bcc16161e30a956c31943d3a1e1b0a8d9971415e615f30ace8332c185615cb04b591f14a15a16b4a456d77343b1a5f2ca856c54f43cca0c45230082762be5b0c650f4e87f9c17f20931058587c2c15e615f30b8d825ac115a48213ef892302865b0c650f4e82fe412620b0b0f859230415e615f3042a85c6c2b96096b0fae9ae84ba4a0ab4a096c3004133a0993221698f3415b617471da685c9c114e1edb05ed879ec3c8e0bc70fbd82ce4167a1643064c8298c3e661fc1061087f32885b0c0104c98a70c3f060a931da685d1c3e8e08c7056d87b6c2bb61d7b135e87e1c2b0e1ea70e9c87e843b4208750be9821cc111963cd859390b3414c61692aee6d8d34959a14d90632853a417f208e134e65e736180216c11efd5a736fd9a09350ac69d334aa2208ad25f25fb363c2e08370a7b82bbc3e3e17df0f1f85634115a40d8ad66c2ed411aa704ca566db3343d1e0b4f13059a332859b099d0ebd8771c6cf96ccda2668982c969974cd8b73993043acd64cd8b4d87bf2899b7c810b878293cd19b099d14e185a4c1526734d0ba382b6c3af61fc70e9c82ce41446167d058c8d70c4e015b4d8f1582cac53394b4d8b879f202e69b484114d28ce92c69b1cdb0bed82b6c3fb61fc7059382b1c7329554d840087a74d74223b305ec88b7c3bb1494d8ac690362e29b0a65040299302c29b0c9f17ca859bafc9b1d410e9857936131a3522b726c746ce3e14e4d844d8296c9899564dae269e934e89a4340bd26c56ec177617bb056d8576c3fb61fc704638569c6af55c4d84ed8dccc76094c4dabd087c4ae89b153b059d82b6c3fb61cdb05538589c7c025054b826c30043b6a36e5051a8a002ff1b0c0110e885622df1b1e8d21ac53e3612c23bf6bbc6c2994100a1db6b3c6c29942c2a3e01129b82ee2d71b0a650b619963418461fc7041382b6c3db615fb04fd873e42bca0bb8b2c6c29943fca3e011029873e2d31b0c0105c285e1417421758b0c6c264ccd1a17d3041385e0c3db60b870e7a55a363d465500b346d49041325468db0a08d9ec851a0adb0a9d87f1c8a822213169250a362b760aa722a08e7dc5a494c8d85839295417b609fd051392902f11b25f10611562362b120a650af28569415661eed0fe450236157616bb056d8576c2e8e0aa706139f8346af5470d856d8576c3af609db1305874e2e61b1e9d0a7e85df43eb9430d8632879142f5d5d0d8ec392ad4170d4d0d84b68864aea1b0c010bc887bb42d52082110c95643629c61712b486c562416520c50b886c5f6c760a1fdb05639f836133a1dfd245a5b8361802158905328267413261fc704138289c15b61edb05ed8736c187615bb0a7d85e1c2e8e0aa704fd82c1c14821fc9045c8f804ffea1f430661877742fa617191fd15ffd618020a6504c99afd4142a15e50a9285f4cccaa161d19075afd62b120a6504ce82ee42e322dc50eee858d43e1a15690634879a43e2a083904305e7d618021589053285b0ccdea1fc7056d8736c2b7615fb052087f243ba20a591b1959bd610461dfd1f035ebd614ca40f50ff2858547c0242b5055385a9c3d4e15a70b6182b6c3db615db0fed88e1c3df61dfb04ed85eec10f259b516e287be281eb73753a5a912d418461623056d8231c2d8608030f7d8576c6c1e0afb25905cdd618020a6504ce8264c3f8e0827056d87b6c39b615bb0a7d857ec110e17870ba382a9c10f609fb0f8382e1c174e5eb526da9ded42d864475043c82c642e322dc5052087774494e1ef90efe877942f4a310f0be9827d41566290f0f6687b5288eb158905328264c2bca09250a9287be43f9217d3052c859642c3a4fb58f1a87c32ef6b0c0104ce8264c117242d51aaa85ee42fa60b190b8c8330c2c3a) (ReplayFast.packedGroup 6 0x15510f9a82d246ec65aa4bbd1c5d7c10865ba30ea8955b43c5d5ba38400831942b021741064887504168245a314db879142e0a0b132ad1c74ac3de60c5aa2d1c2334ff0a15eb1bb19160a93470c650f85857cc14b641a39f639fa8e3c8a0baeaf51c31943d3a362b398687d745c5e16b52c3e878f43e1629b70af987914601d62a38532879cc2a2a14f31f008fb3c41320aa70f5382b6c2bb61d7b04ed8231cfc1a66231b9b9028e3d3a6923062e859742b3a16cf2b91c31943d3a1e930bbe8b8bc156a587d0b8587c2c111617bd0f79857cc17e6179b052d8746c3a2617130b4e830cc5775692384008333c2d9e7e230b809048ee61a5e7cbf11c56dc10021e9d0ac087d74e61a4b70b311c5c6c6e96089abd11c29943d3a1e930fff879742aba1e0304818540c3a060b030b8b824dc13ee15ef0f4f85f7c167e1f3f0ece82174d3fa4a830a6c87d14e7863e01055387a9c15b615db0ebd8276c118e260b25e1df834c68173c384009550cb5860b0b0f858222c15e615f305f9873cc12d60a5b0e8d85604a132155f063285d3c10867d830eb982a74f5860b7d055a826bc3c8a162d0b895eb0e3b1a7a82ad61c262418ca15310e9882244f1861d89242c832445546155f111385d3c3ae608433ec15e30e1312534305a482ea410020c650fff85d3ca30615810e798fd2c15e61d730b05859ac3c360a9b0f7e826445d761f1ca9a1c2004149615f304f985604a132155f20c185d3aaa87080104c4831943ffe0a013921875cc197e0a033d219590c1692084b057982a6c3dfa5810ab21d21642abe78ed0ba75e90e2aa215310f85857cc870572439f67882642e9e4443042582bcc16161e1b0a98874c4f306169ca221d9e0c2abe08432821854c43aa26382a821c2c2c2e16088b057987bcc17e60c6b0e8d96e0c2d39678384c492164ee0a0b48adc1c557c1086538305b691812a707278f31c1d55b4185d43838bea8ed12fb070cbf0501963b2db070c650fff82df43dfa1e451c9b5160eab0a0988bcc1c20042b0222270b90859d43e695183a84c8557c83071d8d04219ebd2bd0708010fff859ac15361efd0b5a96044550d7a83ae26929044c167b40a541c319414ca098f05fc92f9416fa59fd230e85ff413fa14f3066285d1c3e8e08c7056d87b6c2bb61efb053d82eec15f61ea71d689cc0c7d9e2e2f0f85857ccc5925b038400932c4f6521580b981c319414ca15650e72932c4aa124c030af285d3c1312158905328264c124a15250fe485f4c3d520b49242c8557c10866603061782b0c3b1a384eb301c2004ffc215810e7985bcc15e61ef30585828ac2a62560904a895b543cdd4c0384008a52c2e9e4ffd0617822e4ffc215810e7982bcc16161ecb0e9882f6411220a190edc53ff6100209890ac482994174a37070fe4820a4169255fd0ac0873cc15e60b0b0f65874c417b208912eaa557f6f65215510af987c2c2a6159fda0cc83192d3fb0a650fff827e4162a7efd2c5482cfafdfb0a650fff96bf42bd216770abb82fdc180a40d904db56bf614ca637d060282014d9fa1e9305a9823dc2e3e7e7cb67ed3e84c9fa68fcba7ed03643d1d54fda87e83192c9fb08010f4e83254152a58c4b47ec3194e37a6f7d287ec55943eca1ce53c209ff643c1d6f7d840087a74a6fa1de905f487adcc18a0b7d35bec276496fb1ecb178c8572aa6fb40d90f0758df614ca1fff0efb82fbc2b3e40d93abec763c3ff208ceb2becf4644c15457da81c83192f2fb1e9d20f887e5458961f350bee98af2c2fb084b04ad96dc2fcfb40d90b47579f610021e9d363e9f1f42d6a0ab50af982f542faa09f3044d98dc2e4fb169d054e875b416da6ed4be3ec292c2a3655d8b63ec59ac813a096aba3ec5a74153a081d39de511f613e6210125ec561f610025fbd0b5a85c6c2caa0af32c0885602ff7b4a5d0a7757ef610021e9d0b5a82ad42caa0a550ac087f543eb95bbd846292972d77b084d385a9f832e77b0c1d13d254ef67a620a9cb1dec212c3c960af30ff98786c2eb62bc5054e556f6f2aa1ddcb2dec596411861e3917b18db3ad37b1d7b1d5285deae37b0c6504bb87a7c111e0bf9206c57af6132617d30e7698632ed7b0b270f9399af615b615db05538309ccd196abd85b0879842b0172bd84c482524edd962bd84de87d72857b1ecb0ae5972f615e615f304258256c2a3671f0b25ec75ec3a7144bd99fd87d72f17b1cf304f982bcc2be61e1b05258756ce3e140bd8b8f9acf2fe7b1d1704c4831942a920a970acb87f9c3ae6253abd9ec2f442fa27f8cb59ec7f5c11ee1ddf051f854fcd7623cfb0f2f574f639da178310c9534f62b120a6504c9857942fca1da50ad285f4c3f9217833a86544f6b4ba158905328264c8bba260b05708778439b616db04ed8776c2fb60adb0f6d8576c17b61fdb0b1d87eec2cf61d7b04838591c3f8e0c0705dd87fec148e0ac70f1c8eb44b7ba15e50ed2856942fa61fc90b7682dc42d527bdd193a85942f7bb1f83374e56f7614ca1f1521ee89c042b72152516f350f76133a1e05064c876143e7a08bd0e848242478e945dd860082994133a1d390ebd82dec2ef61f7b056d87b6c2bb60bdb0e6d856ec188e1747041d821ec3c8e1d07061387aec75a232d50526913743e2a735d24ae877743e32259512715137618021589053282674132615e50ed2856942fa61fc90b7682dc4ecaa16a90ff8829042f8217cd0f31874cc4ece1ddcb9aec2994133a1f1524ae8777449c60c010ac485fc43fe215090fe48290411520ad50510525762b120a6504c98938c73f617f105f18fbeadcbb1e450597539762b120a650f8a824943f9217f1127156976154e470d0f5352976135a469cb92ec2c2c11160af305f98212c12b66e4cb62ec57ccc9994c5d840087a74152a171f10a25117639b6260abc2ec7a7417da15d5054e8786c2a360af30af985bac2fd6096b1da283134f4f21ebd055a51e7614ca0c5904d2873e2d73b1cf304f982bcc2be61e1b05258756c8e395d9d85858222c15e60bf304258256c3a36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc305e1857f4709d5c4b863282c3c17f25510ba25c7a4c2c660a3304ba5112e18ca168f05878263c171e1f8f0f8787adc3ae616ad380557e2e2a6246091ea953e2e2b760bbb0bdd82b6c2bb61fdb0fe38231c4f9d4b8b8400831943d3a15650fb28af148a02333d04ad8756c16b60af30af982fcc2e96166b044d95534d7420bd90eec9dd54163a668b066082464f9b208b4b345c20043d3a15810e8c832842a7a08b4b945c5544a5170a910ac058a2ef11a15baa145c2994133a09930b6185e94f86a17d304289b8a4ea1a0879045e8226291171589053287c54124a1fc90be896cd43df16f0b8be887f229e170b7d29055dc2e3b1a151eab85c231c7bd23dd4a385c75ec2ef61f7b056d8576c17b6174705538309c114e3cd11ad987f0a9a17166b04b582bcc2be6151b23f95e42e41323f4b27795a42e10021e9d0af4877a417d269fd104c92df42db22c53315190d4aac17171b044d82bcc2be61e1b05258756cb6e1720b85be979f2a4171e9d20f89e2f48fe2169d054e8deec15e6166b31f85902e41325ee2a205cbec4f2fa5fbcac05c7e542baa1f34a405c55646511700bb3119048aa0170b9f29f95802e3a3e1e93393e8786c15e67bf30ac990fcc3fda2db8a3f9c5a34c2f97bf38f498256c82022a8ea5f9cf804b96a678ca9f9c5634c9f963f385519bb5287e71d6d05518bae411396df38f5187d729be70ae72a8882c3aabe7662325be9f8cc83e615f32f795a7ce2aca1f650e7296c72a3e76e3304c4587ce3d5a3ae4a0f9c292c76317ef384218a14abde70c650aa29e2729de7158904c9993cc3b8a1fc504f38735c3cee176f060f8287ce9e61f8d31695f3ce15b615db0ba38309c582974f3a399903642e1d64f38ec68267413265b730f1185c8c3e460a65206c9048c2f1e1dbf0fa28324c3e4e15db061391dce2c460843056756dce1802099d22b987fa410320af7040790364136e557326b9c29943e8a1e38aab9c75eccd7a177aa2b9c3004133a6e7304ca8327c3f3e5d9d30b9c74c411222b0f04218793adce715f5049a969ccace71517051b878fc8e6674fcad39c7a743d267a4d252087f1c104e0a27056d87b6c17b6097b0afd82a9c2f4e1e7b04fd82e9c160e7b3335d995ecc8e6662b3326990364151e4123233487e3aaf6708b720919934c2d6e46690beb5aece100209890f4e87ffc2a621d3104a882244b56608b72091903645c5e16b7233485f5cf8fa727d0af98786c12360beb040d82bcc3de6159b04ad904743c16099b046d9724ab5671e9d0f498eb448e6664b33159c248c2a461d23059182e7418ba1d93282282e3ac96740d9209187e3c41aa466905479c9f43c36091b057987bcc823a1e0b04878783c2d860843351951cce29b24032bd99c30042b120a650e8882c442e221e9720918765c8cd20a172ece854c43a62727d0f0d82bcc823a1f6705b39334c108615e50fdc504ce3c8a1eaebf19c216c5e320a5ab719c2c2c11160af305f98212c3a36169d17a382a72d4670a6521199f0d43df25b350f8a508ce2b120a650ba4820a4124a2b2704c888a1c2c820898bc19d934c2a62095121699334c11de35230ae7500ce8ea670d328c093f4adfa70a773fb153f4e2b120a6504c997b4c91a60c6d0f36853dc3c7e41232f71874fc12be14f30ec69074cc9a675d38e9882244f3a6084305a75e74e2c4627230f7a5a74e39b65b95056d87d0c3f8e0a22a0e9c737c135a5dccaf69c562414ca09930ee287f1414ee0c1f2f71823bc3b1a41230f0f853ccc5a75d9d2169c74c411220a4f04218883a99a716c30b7c8f2cc144564d385858222c15e60bf30e8d8809a91a75b5328695c34e173e64fca869c7a743d26535304918748cfec615bf33a990c14f7c56753a52e8277a8ea71e9d04ae9e88ab6a71e9d39a987574c5457353b27e98a8aa6a77d53049a90d4efec64ae2bea9c20041312499304089be4cbb3a15310e989194c171a094f3b298597ce4fa1e1b0579904742f9e212314d28e802eca71ead12aa9ce046dc946538fc69c78490a669e1252087f1c104e0c27056d87b6c2bb617470f3d85dec65120b392b2088094193217550ada5214e7b4e1fc7061382b6c2bb617470bbd8e43adf27725d1cd28d48c2a621d310548856042c42155105a498ef43bda0c0105c69c434658a0a41143285d1c15b61d7b0fe382ce442460b1904275264e100209892d499c974734a15310e9882a442b02155105a48212c15e61e1b1f1556a4ebb3a15310e989484c2bea7f6317179884ce6255c93b849828042e421d2104c887cd4768a1e292c49c20f43d7a098339f15c24e100209890f4e87ffc2b0251ed0ba08750417521da90f9a826f43eba0b430fee9684cf07173138400826243d3a1fff046f9f1f42be60beb25099c9f43c360af30a858566c823a6de3055e87d74768a0b43041e87f742e42158128f68ea9c3a827f850ed49684e199a0c2d1bc75284e94ba165eb909c786ce4f9521384a79884e3b1a710d25208982c3f8e0c27056d8576c2e8e177b22f68ce94814646692ece854c4dfc60af30f0d9c9f42a9d6fe384258256c109e65d90ea885d4455457be38adf85d7cf1da0ccea5f1d743413e973e38f49874b4165a094d0bf6906542ea56de38be785b0c7dc6260b32f1ce8043af6177b2cf1c2b6c2bb615bb0afd82a9c3a0e0c271d688d4eabdc7080104c491b8ce4ba15311cd29018a8dc708010ac082a44bb3a1d30a571c29943d3a1fff0bfb87e742cba0a0f04628280c91c668e318e787e542a366c5d0b5a5a38e94ba1776a471c75dcbb3a1d3104489060c2b6d7f638400831943d3a1d731f6788264cc4651630ef485fa42fee090138b1831d4bb3a1fb706328791413121d3111138246c3de61e0b0e9582644554e16290a825c58e4a761d76a8b1df98c82464e6306675f98e3d3a0c5d0ace95c8a9cc71e9d0f499460484c60b7d171787c2c2be60a5b2f3e8248c2a461d12a131c200413121e9d0f4997a8c124615230e9182c8c934615310e989de8c152239a50ac09018e2e42) (ReplayFast.packedGroup 6 0x6d1b06325b1eee8f678ed0b275d1ee81d678ed0adb591ee10020989045885ac42c921637365d8575cf1da0a56a03dd7dac81d57fbba2559066abf770989053287a4cfd761dad05d685eb42c2e09170feb830dc11ee16ef0b8f8777c147e0aad0ac687c743c36151b0579857cc39e6171b04b5986ec2d1e08c53e9d586ee83227f6b2fde5faee2b1a0a650f4998aec12a60a970f4b822dc183e1e3f055683314fa7652bbab9d82e3ac5770c093c5d50aee131209490b739dbb2d977156d0fca91e942e9a2bc51458857aaf1770989053291cec3e620a490b248319c11ae0837066282ab4fa76773b842b95cee521608e134b251ceef1025b3abd9ddfdac82555b3bbf759ccec3e5a5d3ab99dc284410ce16e70f0b9f4eeba3a511aae9dd9a6ceab6563b289d9a4ecfc7614f7057787c7cb475693b8f3387b9c17ce5a3aa89dc7e5c29ae1ed72d1d5f8eeec765d1d056282dbcb475763b853b97472ac771717049b857bc2fbe5d1cad1dc30042b120c65053282674bed64cdb0f58826c42b921dc90bc0821043e92470b22559066c3bae1d8d2e2097434811a4a413b5e90904e1aa0c890fe38209c7ce2169305498755c2fca0a15056d87b6c2bf608870bc38549c154e1f070aa39dd2c6e1e175704229bb6ca55615650fb296c743a62089125f185cf43da96edb86328267413261df90b2b8255c85b60bb90f1c825f42ef21e3530aa8304a85b717d92fb49ec7415722192a66dc30042b12099d31ad96d6c3a221f1105e482e048956419b040b87634b8824a413b5e8ee4c104e16930b9e87b6c3e0e1ed4adadd12ac83365d1d04779356c4c15635b8a8b8982c8956419b04af9356e3b1a69d2baadc56241326649b2b4d9726c98b60c6d0f368545c3e3e17df2fb5831948956419b04af87634cb36525b17d89c96c3bf20b4f1d00820bae4b766232b395496e18ca15650fb2873942dca5b1d3ae95316ec8b617170af79446ac8b715892fb591fac9f360bc9238582ce489565f9ab02dc7d9c16ce2fe3140957e6e83367e9b040b53e6e2b120c6504c99446c3b8a0bc50fe2912ac833608ef0ec69966cdb36783334f990b4adb370c650efc8293c740215ceb2cdc75ec2ef61f7b056d8576c17b6174706138229cc071419ba29583192fd371d8d2ab990904ed7a441b194455a6ed5361588b34dc562418c2649b394d9aa6e2b921dc93f0d5ca6eb9364c9b0b8b857bc2fbe511aae4dc7b9c15de549aa64dd7dac8fd640eaaa4dc2b14a235649b8f3387e5c14ee14f7288d5a26e953a15210ac05c26e2ce21fa2a84dc5dec3e4e3289220d82ce2be370c650f4e87ffc2ae62bc504ad82d6c15e60bf30b35823ac3c361e9b0fb585cd4d93a17dd0f415b46ee8fa5b7104b98556c16b61ef305f982bac3fd61d9b0fb59e06aa237470b19449a86c16717e1b998a91c2c157609bb194482ce415b61fdb0ba38329c88356a1b860095c2c88360b27065382b6c3fb61cdb0add826ec75a21e89241585a2288375eed04ce5e06e13121e9d0fff8575417da47410f8e85ed44f4a22710ffa826a419a20b2d0ede8750a8fd70801053287a74192a0a950b4a87a5417ce1ed705b787c7c3e02179d12548af1412b6155b10f882bcc3de617e5050a857ac3fd66b1d16b85fbae9ed61f2d3b7588d24add576eb84708259aadd746eb047082c3a8dd76aeb04708263ab5d715d511385abaebed640eb047087adaa5d7080104c4831943d3a1e9304a087904199a1f75041987f74ae8a17530fae9472c128616e3112f82d2281d7569d04005fdae9f1a0800afb5c27ccbde2447ca7b5c22b496d61e170a7b82bbc3e3e17df209587a3a96d71e9d0f499d8acb2d6155d04818540c3a060b030ea98745c2e2e09370af792a0ab2d7616b056285b9c14ee412b0b87585ae100209893d3583204142216110f08824441292086732155e9ae18ca5c4b393582fe497c9726b862b9b1aaa4d7156d1cd282a442d3a5ed529a55b1aea8d61eb7152992f92a8d70c6520958559c8956652b063282674191e1d8d264692904ed7a4ad52120971048f9670d50fe38209c7ce216930a8782b6c3db6097b0a7d857ec154e17a7043d879ec170e092705d39dd2c3a1e08453e5594aac2aca1f6515e29687412b61e0f0a98874c415e6095104488582cd46608b91aaa85ee43e7a1d62a955cbec488fa66232d395f2ae18ca0a651f11877e4121e488b3255c5794851544ab8400831943d3a560b268599f442baa0bed2c0587cd4156a0a550b2a87d742d7a37130ac082d442a620c0d0b72873ac6642747cb195c20043d3a1f351da2859542d7a158105a88b502ca5778bd2295dc974bc5609730ab9855943eca1ce50b7290a7282570c6505fc92532bc5741f122055b8aef8fa65552f3e5d8ae10020c650f4e83254152a16950f4a8579c17ce1ed70ab782dbc153e1f010bce87c3c495216e525f2590ae2c021d010bc4925b2b0571753394e87d7290570ba118645c0ae3d3a1fff0b5e8550a80570993048e82bd42dea1f3304f65df2e3b6a0bb5051a886928f970a650e8a93e2c75a16bcb853285c546c5e3ad0a9e5c29943ffe0bf70a798583abb970aad24a65b72e2fe21d84a6e5c7e34e3c175cb8f7887ea2ab971fff0ed75972e13261cdb04ed82b6c2bb61fc70f538904aa3970c711d7d5872e75a246cb060982a4abd970c2328aa85b0c1986588d0bf19a6328d971589053282d147af56acb84008262412b61d5b0bad82bcc2be61ff30585827cc3c9615311cd2874c4e5160b48ac65cd074132568cb85768214413e970cb8fa3874343db61f86a065c210c7746384eafa5c26743b0617832ade5dd2e14ca174505499f6042d257b4b84c9857ec154e5deca5a5c59cc4ace0a22a9a5c2004131232bb05a4832742aa2351d0f0d5d52ee23a2680aaa5c264c2bf60aa718b187be2b297636d0f495a52ed302494b8fe38309c15b615db161e5052e9e021f12bf25c2634f1795e4b8f4e87a4c3ec614e30ba98328c3eb9464b85438868c59495a4b8f4985a744f520a9cb925c7ff42f86))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6837afc582002906f158d22eb82b142dce09e7046b8735c14ee0b6f0b77857bc183e7ffb2fb5903ac14ca0cc532eb85c3c840e08ef052787634108669d30b118982c929565d7a36b831928baf0c0106329265c3e6208670fcb8535c3dae0c37049b822dc2f027ffb2fb5903acd5ae46d78a6c973142dca6e2ab56bc200418ca1e9d062b9081c3bae1d8d252087f1c104e0adb0f6d85d1c13f61f0705c38551c3d8e76570f9a85ad417aa17d50ac09755c15e6171b04ad87d74578a1fdd061e9f1f4f21615f305b28239416564b7b0eab5755e18ca1fff0585857ac3c360a9b393e952a43dfa15730b729bb5417ba1d310b2b87c743daa0891042193432ecaf08010632826743ffe1795052a859542b0217d5055a9015c15e60b0b0f0d82a6ce4fa1efd0b7282af43a6216570eee822441086171910c99055410f14057863287a74133a172b0b8d8256c3eba2bc5055e856f43d7a7c7d3c85877742be6096505b2823943b0608cb0b2b854642e320cbd0eab8228cb1025b4cb4cbdaaf410014997860085624ae2e0a110e8882c443e220c670f3387b9c17ce09170b8b87a5c119216c93ffd97dacf67640eb2e4b50a5e2ada1f9535a35725e123a4207040b8763494821fc7041382b6c3db617870ea382e1c2a8e402b0bca87cd413aa0b0d0e868330c3c3957178f4990d9c862e4d170ea9858dc131e08e1063282fe4b9894317853282a5cedd60cc5395e5345edece4917056b855bc173e1f0f3ffd82384b00d491784c49845c2c92773ab08bd739ce1ce7f673b0b82384b896412abb0bc20042b120c6505328323c161e7ffb2fb5903acf10244ab0ec692904991a7a4d23e587f1c104e0adb0f6d825ec2bf60aa70bd3821ec3cf609fb0f8382e1c2a8e4ae72c3e94aac2aca1f650e728af14b63a095b0f07854c43a620af30421822442c1615eb30f385e542caa09f50ac08264482aa1d51041487c545c26090eb0f3c20043d3a1f3505ea85f54bd06158105ee87f742c821d410f6a9f55419994ae78632877e47c46090f042185b0cf9555ce78fca9c39cfece78e7058797dac81d67fbabc73c2384b89668e7bffd907c4b74170e7863b87adc11c22a532e625fd9e3d260953295d5bd9e3fae08f70b8f828fcd762168f0f0d8546c15e615f30e7985c6c12d661baa1b3c262414ca1e930a6c8231418126a6705d687eb410da1ddf0bc99aec412361ef30a75877ac13361e9d0fff9927485f61e5f0fca9c26412ea0a3d0f415a99e18ca1e9d0f4999e9c3aba0b5d04918748c2ca60953054b85cdc3b267be30ab687e54e13243050af5877ac2dca0af30f799389c1096170b048d903aca88167a78f4e87a4cc8f651a704ae8557412061d030ea98745c18ca649d217d8557c2ada1f951658825d42dca08eb23a99269e15e61cf320755469e13120c650f4e87a4c3ffe54c70b628271415ce0c770ab787e243f260a5332139927485f61f6f0ab687e549c4e40eb299387cd42cd61e6b04b582bcc3de615f305b582a2c3a5614eb0ef58266c2a361fb518e79b2742aea1e830e7282a44147a163d06668741412e15327840082f542faa158105489049cd24e16b50b35879ac15e61ef305b5933e2d24f1e9d0fff85f743eba25d30f7e5049e18ca2c4b0fba85b9462414e278f4e87ffc39e609f30579857cc2cd608eb0af58786c3d36176b0f8e9b2743d0617dd051e85cd4105a7098b213c2fb42baa4fc70fca91d043c36151b0579857cc39e6096b207587cd2df8f094104b853f1e3ffe1f6f3e639971c2cd60af305b5873ac2b3617b50bfa87fd43c8608d10ea18313c157a363d1f718982acb8f0801063287cd4156a0a550b2a92b1c2b020b513b638f6942a621e0b0b7294ef2ed8f0b0b0f8582bcc2be60b6b0e7585ed4c6554ac78f4e85fcc6e261ff30b5e9e872f98f0c6120758dc4c3c86363d06275531e1002098933a3858442a2270c7317d87f9ae18f156d0fca855d411d614eb057987bcc12b6091b15e28c73ace8f5f6b3ffd857d4c5f64c46b5a3c200418ca1e9d0f4987ffcb4820bed0aea8786c123663bd0b9a82bcc3de61ceb0bf58566c3f36095b0aa5853ac3bd6179b046d8af14a5d61581049087884165a0c0d0f5987af43a8617530fae87b8c3b4617dd0f9290654eda94c478400831943d3a7b07313d855b43f2a1d612643903ac3bd217e90fce85974c70e0af30af58786c1736727d0f8e855ccbe36082d376a9b2ece1360b4cb1c3c262418ca1e930fff8212c16d6095b0fda8af14e3e27c7d16258246c2be61ef30b4582cac17d6169b0a758266c3dfa15750f4185cd4186216913a25820cc16924305066687fb4145a09713b6a879943a094c87840087a743ffe0a950bce829742e6a1efd054d9bc742d35508795e29f1f2c10f080106328252c3c36727d0f8e855cc3eca5f1b344d9bb52f60f580704008262418ca42070ebb9201c3e12260b04a78736c2db609db056d87b6c2bb609070fe3877ec17761ea73903877e4a5f615650fb287394578a5b1d0bad854c43a621ff30ea885d443c967c40b903db78c2f9e1f431a9d5081e3d3a1fff0fca9feec2d6a1f9d0b2e87bf415365cbd0b4d5601e1002727b0f4e5201e18ca1d7704a79bfec3bf257fabffdc59ac52462fb0b7fddb78c2f9e1f4332f155fee18ca1e9d2c3e94bec12e615650fb287394578a5b1d04ad8556c3ab60b5b0e9882bcc3de615f305f9854ac14561d9b04159c0ac2e726efb055e856f412f26de2b77dc20043d3a5e831da2830f43fba17d50ac0875043e0a0caeb97ddc434d29552fbb31191ccac5f7596d217dc3004133a09930ec6955cced7a4a4139bd87f1c104e1de1056d87b6c65120b390ba382a9c170e0927061082f043e321ddd2fa5825f4f2aa219305999691296f71e710f825cdee180215890ec6955cced7a7a4d25209e3b4811a71e10fe38209c4c160a41056d87b6c65120b3905d085d1c154e1e3b0f9d87c1c170e09272fb49d954be961f7134868fc3a94f72c93131b5c9ee192a0a950f9a589eed8f6091f0ebb903aab8f7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f4e8267415060b830eee82af43eba3b45042a85f54a5161d74b34fc2004180209890ba387d1c118e0ac7056d87b6c2bb61fdb0fe3877ec15f61ea70bed87f0c4c660a8305209a5442c820b490ac087fb42aa275cabf8fc562413261dc505e287f14199208ef130587784e4ba521f0e6d85b6c149e15cf056d87b6c2c761efb0efd829443b7217d93d8e5147e94ba0a4f04d68982c10861cdb0bed82b6c3fb61fc7059382b1c44614e1f86329e17417da15650fb2873942dca63bd199e9a0dae43f09ad310f5487eb1de0c64b10fc562418ca09932ee69efbca13615db05fd8763454ba1dc505e285f143f8a0cc90f648534c2da6172f05278a70c7ba23243183e877e461ba15cebdf7c5d1c15b61d7b059387634fbde2cd11011904b2fbdf08ef36cd9e2f49bdf640b35658af12abdf158906328264c3b5a0c6d0536859b43cda1517051b853dc2fbe093f05698737c3d1e0a0320e9826b43b1a095f3c5e9c97483e20b4f21b78a70c7b660a930b319a3bc2e8e0adb0ebd8e804105e58ef8efc97932d1df0801063287a74133a509b1ee8877742bb60abd0f3e8211c3eba088d042a825442a621e310b7282a44715676790ac050dbe18ca099d13058778439b616db0bed82b6c3db61fdb0ebd85c1c2c8e0b270fc38749c158e3db305498f744c29a2f9504518598c3d5e0845060985b5412fa1e7d0ae6878e4111a0bb1050c825442a6216e505b29f1f472161f04bc37c26b4ad35586f8f4985364ff5e15530ea98745c2c6e66f6bfd7c26243d2668af056287b142b8a0ae70f7387d5c29ae0c770ab782bbc3fde081f0a778238410020c6505328563417f25c4b05be91874d3fa17470fa38231c198e0ac70662826b415b61edb0aed82f6c3fb633e9055d87eec120e16470efd87e9c17760afb0f538291c2fb63ad1260e8273c165e7fe10b22932c4e3b21580b457dfcbc3c2e08370a7b87c7c3c7e6f8ebf97c20043d3a5d2f0ef482fa414ce0b97047b85fdc11c20c650ac682fe4876e474505be87394d6f95d2f8ac6914bc2dce08d705b78307cdf1d452fb02782994dc5e09f904028238414ae7e2f0af3988bafc5f0ccf0eb39be3adc5f0c65041882fe411c2744f3917908bc3c4616970f9b9be3ae45f15e7056b988be2e3e500aa117c26242b120c6505329cb3c14921e490b9b82f5cd2ca457d04fe85ff48c3a17470fa38231c198e0ac70662826b415b61edb0aed82f6c3fb633e9055d87eec2cf61efb04838591c2af61dfb060387e9c17760afb0f5387fec148e17db1d689307411722dfb0f2b878142aae16453d678295cd43a15e504929b72c3f917acf85ab8295cb8aa0825350e5cb3e18ca0a650f499793c3ca60a9704ef9591416fa09fd0bfe918742e8e1f4704638331c158e0adb0f6d8576c17b61fdb055d87eec2cf61efb04838591c3bf61fa705dd82bec3d4e0a470bed83314135a3ad11ad4930743c5e0baf0b229c53c6a46175f0ec69032c199d714f858587c2c15e615f30e7996c0abc9f080104c49be3c2c221e110b009caf43c621f850b8587c2c9182432d047387bcc2be60c6b0ae588ecc2aa9744f85088319c17ce1e9737c75e13ef17a7f6aac27c3194df1a41f10b729ae84a415604f8f988219c3dae08b737c7c238482554f8f84d6886746b52461cb3c7c26741326164d2b478788c2e461f230b4b87cdc3fee081f0bcf858fc3e7e0aad23bb829948256178f050182314180a0c930ac687c9cbed615db06139feec3ebe1d8d23b955a3e13120c650f49999dc16fa0a03230e85d1c15b61fc739878752415ce1f57063b855bc3dde1fef0fc487e4c161e0aad047082fe42b1a570f0fca92e842d6a1ce504b58d4c4639d570f86329ac84996271d93012961f461f66ae0b987c7a743d266c0f0eae82d74124615230e918794c152e173705c782ab411c2158d063282fe4821e51f317175043e1002098906328739499625509290782d24abfa15810e7982bcc16167f390a985483e841e0af3399c5083e161615eb2d9c874c2d81f080104c49d7dc2d021e81045885ac414921e490b1b878041712085705569b2ec11c2158d063282fe48afa7bf7052a96892f7ef1e930b5a859ac3cd6096b057987bcc2be6095b0ef58546c718e174cbafbc200413125ef7064082a042c221e110e8b8580412ce0aad063282fe49f6d5ef78f499abdc2aa6098f055699bde18ca0bf90ac6823848ea56af786329eddc13f216e5132983194155a2c79063282fe4e1ed74f78b8d8226c15e615f30f0d8292cfbb168f78f4687e54d1cd70f7863287adc8eee158d27858f88c191e1df9042187634540e090ea3bbc563480f57b77aebb87c3c2d1e1eb739bbc2ab4a6ef158d2fb59ffecfaef40eb2c3e575de3e5a5577047b85c7caced5577840087a74ecee56770ef482fa411c209d90f658572c15e615f304ad8af142b1a41f2bb3bc2384a7e5567784709772accef0a6536db827e4100a0c0504c482ab498ee547705248215c2b1a6c77847092f9298ef0b0f0470937caa8ef5877054b82e3c2b1a7db6ac3bc2004131257b7064082a042c221e110e8b8580412ce4fb78ac682384fcd957b7bddb8777c2b1a6f66bddbc5d3c2b1a5f6b3ffd90edcbb6e23492c0350ede3d6e7db7847097312bb6f40eb2d7e5b6de2b120a6504c997eec2e5a48370ed6831b43cda1e170a8b820dc146e14f7057787c7c2fbe1e3f0662831942b1a5f6b3ffd903accbae1e8f215b98d6c2dca64b6a15bd03ace4b67fbb04af87634a4b574b78aea90a5c3e6964b78632877e42b1a082f05a797dac740240eb225585decbc5615db04af8309cfde5773784ce875ecf9e6177aa39bd615418017b37bd9a83002b66f0c010ac48299413261fc90fd28d88c2fa676551aaa877043ee175378add82eec15b615db0ebd8276c118e33a4a49bce8043af6177b056d8576c2b7615fb0ba382a9c3a0e0c273d1b8eb44d86d7a378ac482994132615e50492854943f9217d3056185f44f3396c3785328264ce33a1f14aa1bc75ec2ef60adb0aed85d1c48c9) (ReplayFast.packedGroup 6 0x8a70550874b415263db30ea8825354581cac18ebd82c9df801f2c1860085d1c75920adb05d0992f345830c0104c987ffc2c5e45ed05bd85dec3db615db04938741db1820a410404859046c4608250b9987c143ac60bdd0a8c7630618020a650b108568417421ef90b9285e94130a0c13055e85e634183fc010ec77030614ca1fff0f9685634bed67ffb3c3f857cc1136a3413abe7dd070e820abb04dd82b6c3fb60aa706539dd2b0e83099d0b44a4d0415b61d7b059382a4c7b661de30ac2877743e7a1538c9a0c736c2b7646cad1a0dfdacd7425fbcc1a0c29943ffe757cdea0c300414ca099d0a79b9c04112a09950aca87654172a1de70bf385b5c13ae09770eb785dbc113e0c9f0f4f8267c3f3e085f0ac6a5c056b02c1410501b0804111dc141bb85857d527020a65066283194115a725d3c5e9be3c2cfe787f2075857ccff764def290f87bac163e0c4d0b728259416ca1e4f05e7829fc7c56520b0b618786c12360af30f7985f2c16d6159b04ad853ac11b617390fda831fde7021e7f0bff82ffc3bfe15ff04ff87bfc2dfe0aff0e7fa2e0416fe157f0ebf85efc12fee04105939678c3e4de0419ed982a4c11460a6305b1ade0415b61fc70fe182a0c66a669511b5d8d63b6f031e9d0f498264c2f0e0aa70be985acc10e6175304468cd4c2ef269270ade82efb170392810bbf7ce063d3a1fff0b5e82d0b2703172d35ce903ac135a7fbb058f7f606155a5f6b2075912ab3b0308ad3c3f9be3c2be609f32075ad2036b030a6561008223c140608c54e4085cb4d73a09ad058f9ffecf0fe15f3044dbda05e3031f953a5b903ad23035fbd220587cd4578a0bd504ad82d6cd24e0af305f9823ac3c361f6b6e407da062a3e0c6520758793c1086c0810b118ac3c2dca1df90fe382244c9a60bcf056d878c42d86178704a882c33250308010a7f823fc3efe087f0fdf85f547d95dc818fca9b27339039f0104569e1fc2be609f3044db5203690344ab3f2f752062b120c6504c98247581021df905e785b0c14461fc7061382b6c2bb617870ea387c9c2a1a0b0d0549821cc44c1c0818632937bc2a3e790b34f9985cb3e0340eb04f9857cc3ab62bc504569f1f36e0378bd3fb59613b2e0308050f2779c0614ca099d04c9a08042dba1e030b8187c0c110615d30ee982c5c3e2e1e370a9b87bdc13de169f05ef822fc29ba08d30e69833159a020a03510073407dc02172d0ad6826b42dbe158d2fb59ffecdf1e40eb0ac79081cd3fa1d5f0fe1876343f8e0827061382b6c3db615db0e6d87c1c170e15470bbd8982c631e7b37059c7b80794022a5d0b6fb68043f861fc7061382b6c2bb61cdb0add8549c2d761f2730e57680614ca09f90602959dc2b1dca0185328ae743f861fc7056d8736c4c16a2018ac7b0806115a6f8ec100c24d5e001fc01859c9106c3a71dc01859c874e5d8030a5918716b006171a5c4d1a326300618020a350f5a829043f2209f4f200c75ec434669bce200c20043c82b800fc00c8d5414c9b8018aa0855d3b0030adb0f6d87f1c2d4e357ae400c31943bf2605af800d9e3c115a9000e800c22942ea590018532961bcc0fe0c612dff874543c2a0c050bc787a3c2e1e1567062b93e3c151d5bff85328264cbbfe1ed30aef85e3c140608c5316f577fe14ca69ff0f988235c106e0bd7042b8280c118a6a9cb4ffc2994a5fe7f7f0ed68785c2a2e0a370a7b82bbc3e3e17df0f1f87a3c140608c520759f92c12be1d8d20e954bfe14ca0ac50b738279c39ae0a7705b785bbc2bde0c1f0e7785c3c140608c504d69773481d67e4b0ec6823bafeff737f0501918747daa26d50ab38231c2bb60bbb3c40826b475a235a8b9bfc2994a2fe757f0462995fc10ce1ed7061b9c5faeaff168f0ac69b9facaff0a6504629aa743a3e0c170a6f9c5fe2b1a527ea8bfc29943d2e08b704ef96ef4171d6e7f8532961fcb4fe0a1104338305cb77a0966ad3fde204a4fe0c57354e82a3aa4ff647f2e3f9aa74142e6c7eae3fde1bc2fad6c7fb4719297415be6b9d2075591fe3dce14d73fde5e1fe3ab65086ac3fc299417ce1ed70e8f96ef43e1d607f853291efc17ce1ed705b787c7c2f3e1d1f275f87c3a8f7f0a653edf87cc418ce08d7041b87cdc17ae4ebf042b5f6fe14ca59bf0f1187a5c116e0c1f0f1f8277c9d7e0b8eacdfc2994cd7e62bf056287b9c29ae0aef040f853bc161e4ebf850182314180a4a5cb35fc299410ce1e170b4b8259c118a0c050ac690aeac57f0993041885634d3fa78812af7914fc151e1777056f8537c2fae0a170e778577c7daa7d3b217d8597ce4ba521f0aa787f3c926e16c3130587c2439b616db04ed9972c7dc60adb0f6d8576c3ea62de70483877ec17761ea714d9514fe18ca7adf0bc78263c2e1e1567062b85a3c3d6e09ad2def82df413fa17fd230e85d1c3e8e08c7066382b1c67d20adb0f6d8576c17b61fdb055d87eec2cf61efb04838591c3bf61fa705dd82bec3d4e0a470bed8eb44983a090f0efc9df7ca9fa5e7cbbefd79f4578a6acb06478763481955bdf86329773454ba1e0f0afa87634191e78bd392e907c4a43e4def048785b9412ca16c31f159f1f43c36091b0af982bcc3de6084b0ea582dac29d61fb5334f8b854d33e1fc2bd6fc280cc5be68df048b830dc2dde4a5cb16fc2674132617230f918274c132e0cb70649826b4164e2895056d91172d1bf0c010ac49797c9b3e1d11058885c4417921e670b8b826b4fcbe0b6706329c5343b1a08173c5e9c97483e2521f26f787d9c2dca2fe30b619f1f47c562e150af98786c12361fc3057987bcc16d614eb0fda9a67afcbf67d1270f5797e180215890f58826c43b6215c90fcb824dc2f021f4904d691c2cc3027c5f0ec68775af8bf0c75392e9487c2cae0957302f85d1c59a20adb05c185c1c2c8e09470b6a891a2c0bf0a6511b48b854191217e504ce85b0c7dba1fc30eee87e0c2cb21e390b5c9ec74f6961dfb056d87b6c2e0e16d517315367ecb3e459f0af792972cb3f0a7734715167ee43e451f3f8f92972d33f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41a340c8c262410b630a7052d77a463c360af30e7985c6c81d633bac748daec4d67a49a70f0d75a463af63ea32a1b79a463c360af30e7985c6cfed633badd48d821d2301da91dea0854fb3523bd410adf7aa477a820cbed548fae843a7dca91dea0874fb15230a655ea0830143f1dd291861e8546325230c010e6d8271c148215590ebe7f24676f61e92de48c2b1c5501dc918f46ab245e821ec918a6cb978359230c6504749e2f4d32df4918f46bd0454c22eb1162489e2f52121c491863285d9429ca2eb104258292c15e615f3042d87d6c1136b1116848dcc342e25909186329f1f47c56278b1bbdbf8442be61e1b048d9cc343aca0a4504c587bac10360af30f798313416d614eb046db84443f6ab11166888744bd62308010ab687e54fff6ed111f1589e2cf17a1e1b048d9cc3415e61ef30b9a82dac29d6d110f688c319429cae610e688c200413121e9d7488824843be215a90ac0878b43c82154105ea875d4147a1f5cf488c20042a5a1d2d1374854858021b111d70887a73a22315d50a90a8043c2231e9d314eb3844f4f181118656ad043fc23278b1bbd9cc353c2317132f2587c4b5c2314e36708c7d743d261f632f2585d4c2d063352f308fa84418c9a61184ad85d6c15e61ff30f0d8792c5d623e2af508c7da42eca2eb104258292c15e615f30f0d8216c3eb6089b0ab6b7044c7e6171cee08c7a743d260b130f8987af43ec6582afa08c7a352821b4118f46ac043a8236fc704006504708222eb1290589e2ce61984118f4e8212c14960af30af9859ac13e6089b17659cc348979b0118632853a4fc9640eb129d680463f6ac011e20085603002315f3044d9cc337fc30c6557f08543c3c8a1f8ed7f0c31942a8a8fe18b2287ebbefc30a650fff826fc198a263545d069f877a820abee3f0c2dc42ee27f8cfdf0ef5043b2dbbe18b569be3bb7c30a250ba966f871742e5a0f5f0ef5043b7dabe18e829568c3e258be1853285e94ca01b3e1842d8596c15e60bf30e798772c5ac65580fef0c319439ca16e57af067786134616a356f0c7a743d2614e324807d78618ca15650fb2b2e849715e5e18632bfb843ce61d736cf087a358dc1d9e18400826243ffe8ee10f46adc04116216b10b6b820dc3c6e1d37055b9b2ecba5dfee184c6afb875dc2fae14f70f1b851dc2b700d770c7ffd6dc21d36c770c7ffdbec20896db70f1b85f5c2bd416fb082add6e01c6e18b3385e5d6e01fae18470894eb75c31e9d1555b0b843e2617130a719792c3eba095b042a828f415e608eb0eba70b863d26085b10558296b79c31e930b898216c14b60af30af985fac12b6151b0a968acac2d39e4e1863282fe45ac655f2c270c786c2a360af30af985c6c14b657a10b897238612b61d5b0579857cc10b6089b607095e84b219c0e18f4e8226cdbe64e4cdfb0e7d8418c9df61dea08565b3ec30bf9049882c2c3e16088b0579857cc17e6171b04ad8296c9c9a1d1b2bd0aed86b4961712edb0c284db4c208ad78b083004133a099355d0857a43fd208190b3385e5c2cee15770e7b827dc101e0add7bd0826dc3c721d7b0bbd87dec15b615db05ed8549c154e0c2704539632c14460a930fd98304b92c36e2b63d09e1fbe2c30c01063282675574215e90ff4820642cce17970b3b855dc39ee09f7040787ddc29d2158d37c797dac136e40eb3fdd878e4aae60b76fd30da3dc3d1a784eed30c323418cad26175d06a9862e3a1e1b2e6c82bcc39e67f6ae930c300418ca099d0af487fa410320c190b3385e5c2cee15770e7b827dc101e0add0456bde84136e1e390ebd87dec15b60bdb0a9382a9c114e16930549853a418ca0a653c3f857cc13e640eb0ec682ddcff764def0fbb877e4b1960a630bdb8304c2f4a7b4afbd0dbe3c18ca14e51758a1e841496c7a193479fdab0f430c65057295f5377430c8d0f4699a3416edeba18a74af503574330e95ea072e86667a7f6ac5d0c7ffd7a8208970e9b877dc2b3e1d9f0456bb68307430a650ffca76837b430a650bfc917b33b4323a50e9c7b68614ca1fff0662bb084c33a95a132be8d4d32b438c2104ce796863ffe1edf053287ffc198ac0c16b5085f94142a3ad1358e8a52c2b760bbb056d8576c3af609db475087cb5bd42260b761077a8618ca1fff7e008763c17f25676c750c26743ffe0aad561075a8618ca1fff0f96a3c855e4216e504728a42c3b1e1df90467858bd25420b7d0ac697dada54340eb2f3e64a863ffee0a11d0087a242d121d7b0fbd82ec411e2f2c1056d82f6dee821cdb045d857ec2a4e0aa70453825bc15263db31e68876bc16c608a37850857cc2b1a787ef850c232c2d960b2b0455a8b03c1430abb0f5d826ec15b60bdb0fed85d1c3ef60ca77e006bc8768420b7d39bb63c8618c20c650fff9be3c3b1e260b05708778439b616db04ed85f6c2b1a0adb0f6d8576c3fb65f6b3ffd9e1fc2e760abb048382c9c19761e070e9387a9c158e15f3046585b2c165608ab05f58206c1136169b2fde82df415263db33ba582d8c1146096f0ed7821153442c1210644820246c460825711087c138243158905328264c3ffe1f710ba485ca43e2a172506398219418260c79055e87bf4768a0a550bea823342f320a2d04c26688610020bb10f38832242b0208f10bea87cd42a9a1d2cf110c20043d3a1fff061e87bf42a320bd5066087cd3d8436f8f0ec76b086df1e1d8f4610c2ff418061ddcda10c7ffc3e5ac821055d87aec13760adb05ed87f6c2e8e1f7b0653959dd4181c8218f4485a24176208f10ac697dacfff6787f0af98282c119616cb0595822ac1036089b0400830042b120c65053287a7413261fff2b3b94ddc81d61d8f7960bdd0412decac1056d8736c117615bb0afd8581c2a4e0aa770e0829042c420ba105f8856043a721fc90b2a85dec3ef617290f9a8576c17b61daf05ea8741c114e08450fae87c5415263db31e6882e8c18e60b635160831e410c9e1c184008300418ca1e9d0fff859043f8215810ed782ce468c617d5042287dec3e6a3b4505ed856f43d7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0096f787a026f8fa15f3052d85c4d3bc21f12d804c31943d3a1e933fb1831843ac2dbf105ae8248c2a461d2305ce8317481d61cf305798322c2bd60a9b042d8fb1c3a261e4536c182cd4759ddbf1eb788319414ca1e9d05be9f83410061dfd0ba38231c15b615db0b9d82aec3df6090705dd82bec3d4eb8f1207587e743f6e1e4574f8859343b1a40f52ab69455410a208b90a9296cdc5295e9f18f499f1f4d8fa15f305358296c2aaa17130f8985cd42c5a1f630b518d7d37de315f33e3e77bc7de62bd410adfbdbc59de30b7d7c78979f3ede396f10630b5bc63b1a72facb78d988cf215e6f18632875cc2aca1f650e7285b95de62bd410adf8ccf4b63a16cf0421b4bc365e36bbd2a4e74bc681d61d3104488763481e9c2f18f398f804154e1ea7056d8576c3af609db04638982cfc1a83a15ed08333c7b8608ad6278d8a8d09e315b77c78d03ad71e31cf304f982bcc2be61e1b05259576311e30c65053287a743d261e5d0aae876741726ea910eb985ab4cdee098f0602b95c43bf20c2f0ba78210c3e8a556d1f0082a9c3d4e0adb0aed875ec13b608c713059f8346749cb718b358786c10b616b50b4e875343e25e371e1b88982c926dc37185328264c39b609db056d8576c3f8e1ea70fe182b0c118617d318cb85494772de571853291d4c18c240eb0eb0873cc13e60af30af987d142c160b0b0435859ac3c360b9b042d8292c153a169d55388f805dce21d8d53387b9c616fa098906328ba8c16920b6d0aaa85cd42c5a3a7ad338c2675c8021d39059c85d3c1086363d0b3e8c65b54e30aa70f5382b6c2bb61d7b04ed8231c9785e271842d8ed8cfc65c2718632829956f621f850f0a85454131a14e957d8bbec417f20b450f37832b4171aa071056f855b42d3a1e1b048d8746c402a0af30f7982fcc39e614eb04458b58ca4d60b74d038c7ab503220ae30b8982df55802464b2d667bec7ef620a64d7d8c29942d5a66f77bd8c7d14131db7b18632853a4195a0c650532b06c42a8a70a9337bbd6c416fa2a810ba38231c158e0adb0aed87f6c15760bbb0bed8a42c131a34651d68a06442e260ae30f3791b2c3d5ac5b0fad8c263558020c6505fc82e34eca6c5b1856f855b45962169d04aa947cc3c36091b100a82bcc3de61cf30425853ac5ac6695129a5706c614ca098f060283195e96208e50632829943d1a81910efc830bc2e9e16c3506882df4fc1a17130ba387d1c118e0ac7057182b6c3db615db0fed879bc3af609070efd82eec3d4e17db04d2831648f3a3ad11f008982c3e2a0cb90b1c7d2c6131209350f469e88c81d61cf304f982bcc2be608eb0f0d8292cd2a25584d458c22b52161c8b1dea08787b116316452ae57c2c77a820ab6d858c26350c61d0b18f2285abb2163098d5058782c63ffeb9d0d058fdcc43ffeef314318855dc2b3e9f31dea08317bde631fff0af4877dd7a820a0efb98c31943c8a1f2f0fdba18c3ce6308010f4e826043bd20be90533824042e02eb31d3089e1fc2be6168b04c582cac11561eeb040dbd4c51a621fb77e98c31943d2615a30589874143ec6dbe0e698de4043d258d31f29883193ea630c650626830254a62e5318f2287edb4a630c650f4987edd5c62d1310512830942ea66ed50fb1878b42e261d351f2d744c613121e930a82874142ae216a30ec485d4c3be217ed1ad57b8c6100a15b6d718c31943d260ae3058982a142d46d000cb18ca94c3db1e631857187a134c630c650f2285cbb0c63080104c4824d5786216110f0885444129215490b3382a5d1dc20c6515559652ce61abae10472824c378630989063287a4d4ba2bdd17ee8855142dfaf8310b6287b143fde08e1063282fe483c1f8318400831943d3a1e9351e88248c3a460b230f2985cdc173a0c5d1f6390c14459e085b062d8296c2cb61e5b057987bcc2be60bf30ff9873cc15161f4b0e958546c2ad61f8b3fb585a74708e16b5055a87db418aa15810ab883284d00a15d905b29654347a3bee10febb9a44d761fdd1dae8bb7437ba316770e7b8203d8dc1edd18fff85afc3a6e0bef041fa7b836ba3da914d48af5042c3eec90d2e8c7ffd6ea2e9d178e8ae7462cee0bef5ea08587bd3a30c010fff83105f7c20c96f8e8c29943ffe86d10bcb879dc39ee0af70afb82fdc101e0c0f0b07826dca796278b3c5e8280c180a08c51c55b6d85e30209ad0fbb61b463ffe9ad10ecfaf50414bd9ad18fffad3442d7e1ebf0e9b82cdc2fde083f061f85cfc137e1d8f13c59e2f47156f1814e68c7ffc3dbe09ad4df0bdf84f53a6234da68c2995d7c2da915ea0a6a454fc28a91055b87e3c2d6e1d3f0f0f9e2f4e4ba1f45207593c2ca43e152f0b67a83464976c0d19d009d4dc3af6177b1d6882b6c2bb615fb05538741c184e3d3adba8c200413120a1361a8832c42d6216490f2485cdc18ca38ab61708aaace61ab35179a8c79142aadb351de7087c4d7b225e4b1cfa82a7386a3dd510b3b873dc101eb190eea8c7ffd1aa216bf05f7820fd60218d51e2a8b954429ae1d6f04f7ae543caa38e9168c8ac6438aa31ee7048b87a5d6321b95184c4829943d26d1914748ac644158a16c50f628571415de081f06248294c161e0c0546c8b7a44153a169d0632829943e8acb91452882bcc2e36730d372e87a7454961f5d1765855ac17e6165b0f898268c165d8a518400831943ffe0b0b0ad5859ac189ebb9105be9cc342efa1f1b0f7982b2c14561d9b0aa1a01444c161cdb0b6d8276c15b61edb0aed8241c3f8e1dfb05dd87a9c75a23e01169d8273c3bf209790ebc8279416420a450fcc6014618cacd913a9b8279475a21df904e785b0c74021d7b0bbd82b6c2bb615fb05538741c184e3e011a9d6ee46156a16b50bea858b42cea2a7ae5c8d03ac39e617f3057987fcc2cd6085b064d9cc357b22cd910b896f6463d3a14e30b1687d7410aa1734e6c8db97418c98d918f4e82fb42baa0a9d0f0d8546c15e615f30b7585fac2e36096b398685cd43f2a0855062698a743eb9b191ee48bd243a3230c650f498794c12a6) (ReplayFast.packedGroup 6 0x8e50efc87eec3af61efb04838761c2d8e0a7b0efd8321c3f0e1d270fd382eec3d4e0ac745148233c2c5e3ad10f6fad6a560d29c690b0a857942a4a09250be987f24f67a09c30b0e95b542ce6a86904be8204b38d30a6504c9acea5e0d20ba50f8aaa1a42fb2165973d482ee410f209330fbc823d42fa617b30f1a8223350d31e390f7c87b0c4e01f069efd48562360d3158905328264df75217d30a92acea53f520ba56fd4e4ea43f919fa985328264c3e2a093373d4878e43df214f9055c9d8d3cf53099d0bec8596470ea1ddcfdd4c2994132609c30bd2a0ea42c2a17b371d4bcea63df2b3a98be89ecf52753c7e116db78ea62fb21659621482ee307531589053287c54124a1fc93d9e858743df21f0d0b2c878d36b530a6504ce8264c18860a430eee85f4c3d8616590bd28eecb33530a650602a10a5c35296a90ed68245c186e163f7f54786a63dce14d705778207dfd53260b5f54c736c13b617db056d8576c3fb61fc70f5382b1c7c023274cb54d3175f5521717049b87cfddf91faa986008562418ca0a6504c9a92a43a220b110b8887c442f921e6704cb87634e01608e50efca28a416ce1f67050b8210cce6a3b933ce99334c29aa1ced0bd2912034953f8a90fcb87fdddf91f8a98408831943b1aa0a977e48982c39b60adb380587f1c3bf20acf3f79824bb41530c010ac48319414ca09930f58826c42b621db10ee4832dc1082408d0fa29c02c11ca1df90b2b8255c1086d6910b618a14cba1a23870fe38209c15b61edb0afd8201c110e178704e38549c154e09fb0f238249c174e3e01711485f642e321d571c27ac8a5145217d76d1482ae5cc52e1290be9873b4156679d30566832242fca1d850f7c8243446a5e12985328264c3ea617a51ec98258c3b0a1f090bab8773412da169d0a8d8fa2c2be60a5b315a798a613265d3d0be98258c7b261f0905e6768a6491e1fb904a882244bb3a1e30c514ec424e9ee730cd914c29942bca0cb93d8e788a614ca099d04c9935cc18b216590bab8777417ba3e8b054e877b5485215e50a9285f4c10264b4ad214ccf758853177927da610a63e2e153713058736c15b61fc70ec68a5eb90530a65061c85ab5e8221d5f13058763439b60adb0f7d87f1c18461f4f0b0a8cf73df930c657ce4829dc16de15ef060fb22c43ae683c94de49f834158e16ad0fed97a75bb919bc9dee4831842d5a0c6513058736c15b6700b0fe3877e4149e7ef30ae760f2611defdc98656a18c37b930cad6ee4c29943e8acef15c788319481d60a4f04219c02c3bf26d9b0ae785dec4caa2852fce4c562418ca09937d24831b414da1e6d0a7b87c7c2fbe1e3f05648272595221d730656abb2416fa86494f64f4225a541eec9a0759c02b5d930a650fa2824d589921d8d7264831844c161de10e6d85b6c2fb60adb0f6d87f6c2cf61d7b0ec387f1c3f0e0ac776648737d85921d831fd370b26133a1ddd6fa488edc9ae60843064c7b32618ca447d17d894bec169e1df904218a14c105de4c9d0a4a132439bdc4c9d2e88257b0993099d57a48736c2db617db056d87b6c3fb61d7b0ec387e1c158e0b390e9ca0325be921ddcc064c26743b0608bd0e7a77d26133a1f430abe854335e930c010532826754a921d7b05bd85dec15b61edb0aed824ec2f0e17470f1d82e1c3a7677370ff285c548e6efd490e6a8535414821ddd0b1aa0d263e86150cfea4c3004133a1cf5057a8210c3b0615c30628877742e1a1d8105e0996f43fa1a549859c874e5d2928149056d85d1c674a0b4ef4a4c3004133a1cd50a6a8290490161fa10ed09c32c3bb9a149a23e8bec51c9181498600859ec3b0e1cf5057a8210c3b060bc1064c63926f0fe15f3044d9cc3481d65fbcf324c2d95a8227e4d04b86192682660c64fd24c20043d3aa389064a82a542d2a1e950bae82a7c173e0a5d4f98b892614ca1f450632875cc2d5a8c49562482df4d8fa1734d624ea125e892091ec624c31844289f4498ec6971342c9e94498532b5bc41086a0d16b48a0e8411e64bf311c385c646c1da849863aaa2c43d261fff129d9e1fc7c5615f30f0d8246c1636081b057987bcc3fe617cb0e758566cf7e614eb0fd58564c2edaab890aba8593c2a860a310b48a83442e72278f0ee76ae2618ca7a792d759c1b4f7e631bb0b3c9d12c4611a3898456a962387130aa70f5382b6c2bb61d7b04ed8231d7b41ad8997999372b9b130ae30a71858143eba0c3d7e986562618ca1e45065769626126af8896cc4829943e8ae188ecc4c31943d3a1e930aae8240c3a06ea910eb9b09c511e2155ef0c4c31956112e68904b9855cc3ae615650fb2873942dcaef315ea096c74667a08df207590a73cd13fa897798af50569a208defd44c20043d3ad2890ef482fa42fd2ca89848085c043aee377b759874a270c62b4891f0082a9c3d4e0adb0aed875ec13b608c713059f8357b4283a11ee1b13c369130c657c789fd8c3bf217cf04a79c82d41a1f889863287a743d260b5d0b29a6a443ae6b0895ba885d7b61130c7557847422639e609f30bf982bcc2be61ff30f0d8216c3ab60c9b3986a10235e130c650532830243e8ac2f15978b9bc524120b650472bac257a821df90a979d5b42d9deb098b56a2825aa12c30969849cc350611d3098632877e4176eb5090adb70c277de2089ac184c3195ba121df964847742618ca1df97c0485c4d5412513d062cb68236a13084371b87542616fa7e0d0fa38331c3db60bdb060387fec18ca1df95704b04259213b1090aa79d5b43f9db10997d8911f481d6cb711a7d97ef3821308010f4e877a42fd21fb70bbb8568d57c1ae09840087a742c9af8090b8982d8c3c0afa09048087e75d3e21fb6fd04ea8253412da09f40487b3b34130a65062c89beb5413e8090571874bb14130c650efc878bceada0ccec904c31943d3a08ad6c04a302416ba9a913fb1903ac39e60af3042d9068b1813d4097798a13c4dfa5d409e204af5042d9de409be3ea0045d011c409fc789fd8b0813bb610f897e02610b6409d052d760261086)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86310a8f742e63b1ad089605cb6764111dc0b9853287d1418ca40eb45149c02c163e1e4f0efcb3c6410860bcf059c8ac3c50a609b90fe382b6c2b760aa71d688f8047b265ebcd59cc30042b1295390e8882c442e220bc90be48319c3cce0be7048ba83a5b3b215670ec682995a11240eb380587d159e32c800ca9cc56252c721f310ae4877243f2e1ed7061bb6765c2720c56d49cc5d1c118e0adb0aed87f1c3d4e3e012520784e614cad0890fa2af8e5fc7386310eeb6f8e618ca40eb38058595c3bf21d8d678c8210c12aec0191409658e7b47208d7053b82dbc2dded9d977e485c3bb4739c390ed6820dc29ee1f1f6e1cb67643d1db2398e79827cc2fe60af30af987fcc3c36085b50ec6f0e62a367dd8ee1cc5365f3919c39e41c824d42d5eb43914278536551b1b439c21ca90e43d6e2a53363b690e7dfb2d9d90a87610e629b284d8fc1cc20043d3a0c7543188ddec2fd2e730e41cfcb652db2284f040087a75fdb28fd977ecb902412021f9d0f5b8a94c11c24344f7ecc319410ae0bf9363b63f663f1a3613040087a74c3e6b3d90ef485fa4172e17773c3f9c9f42be61e1b05958296c15e6095b7e986cf663d26ddd9042b82f5d91c215a32726857cc2a3624c6eeecf67643d3a0a8f0ad19e1fdd012727d0af98786c3c560b2b044d8296c15e60b1304adb3623b3b30c6505fcb89c5c9c21cf304f985fcc15e615f30ff98786d43b31d5b064d95e850811fed9d76cba3650c620c8f5c78b93835db308010f4e877a417d217e905cbb2a232db31e9d047b85c7c2d1e6bb142708786c2a360af30af985c6c9c9a09a32a807cb6629b2a8d9426c87f5c11ee6bb10f0d8546c15e615f30e7985c6c12d60a5b0f4e903ace61ab4d9855a85ad42e261f130bde878f45c9d84d98400be9242d02e8d9063aba163d1b386310aeb6a36615ae171f7ce4623661002098904408320415020a110b08878442a9208670b3385b9c3bce1e175774831d57ec209670a6cb5d6613120c65053287a4c3e8aaa590b6287b14138a0ae7063b855bd9b229d5905be8580cfc1a08c7732c8576c3bf21ea706278273c7c02756cceacc319414ca09930597a05647c02e9590efc8313c139e08431b1e9d4dc1186b91905618c65c94f5e959863282794401e15ab05d58568c15e615f30b8d8296ce61a1f12c0acc3194154ec389056d8273c3af61df9059c82794401e0a190ed58568c6ba5e65990078319413ca15ab05d582bcc2be61cf304b59f5db54b3080104c483195df9216110f08b09643c8a08e6d12cc3185b231c259863287635a8b2a4590498877e43ace17670421b03442d8623873f067516616fa5c4d4a248759b48b30b0b0f858222c15e615f305f98256d1931e85984008262414ca1fff0b4087a043e6208b1065882ac4149216490f248235c106e16370f1b874dc3e6e1e01058082e25cb320c610fa2bcc6416faea9976cc82a742d3a155769cc82bcc1436085b0f898568d2b31d3998f498256d08120c5b0f79874ac2fda17530619858cc1609ed998f0d8546c15e615f30b8d8256c14b69e10caccc5a8c29d9e599853287d155e320b7d3f0685d1c3e8e08c7056382b6c3db615db0fed875ec120e1dfb05dd82bec3d4e17db1d688f8044c16aa99754ca626415e6150b0b8d8256d3c220c5b052d87bcc2be61e0b0f858546c153a09911ad37aa67e6a20c64d54cc3195d132163979a88319531320af30b8d8256d69321e570efc823442a621f0b0445857cc17e68c99852d8746d0811b49985328264d3c22c7190fe985f4c2f4a8be10f8a832e43e719899e04c87a4bd1330c650f4982a6546321e57062c82d5c148aef190579b026614361e1b042db2dc42d3a2ba90f897bc662e56e630d78cffaa5e631cf198ebd8fa8caae5f7198ebd85dec15b615db05538309d6631c719842d8316c14b60af30f79857cc12b6161b0a8d979b47eedf319df54a4c6366333e01698cc7634cd1993198ec6a512414ada3198632877e411a21531058587c2c11160af30af982fcc1856095b04b58296c3a360ab5054ea10243bea1e6505bc6e4661086c370ec8cc29943d261fff408c8788c3ca60953054b87a5c116e08bf0b5f83015df9181198fffbdba416fa0a390fecb17a42d5ae6190f738535c13de0bef040fbb7a3cc331fff262ea6864112e1df7041f82cfcbcf99a19f90cb50642dce1cd7050fb77a3e4330c010ac48319414220b110b888799c122e17170f8b8265cfc1a1f470f6d9c02c3bf61df9124787d9ba833c419043382c5c2d2eede8e20cc562418ca80190ee487e5c186e09370a9b832dcfc1a1d8d3805877e42cae09570421b00662d862386c00cc319414ca09936ef487b4c3fee163f0f9f8763415c21de113058736c2db609db380582b6c3db615db0472877e43f761fc70efd82eed62120acf04978eb442bbe08430b618308c3fca161579d4777a79bd20bdf76f4df834fd3a0ac6e6f4c26741326efc90f0185c0c3e060c830f7bb20a38bd3a0e97674a3ba4195a1e930fff93174126ac1e90f018554c3a2e09370bef82cfc3e7ed988e0f4ff3a55dd240bd6c74bd3a43f2e8d510eeb6bba610020c81467463ba6195ac8e8fb74c29943ffebf695074bb3a5b5d214d705f78207c180af4e8ed74e2ba43f2e1ed7049bbf7243bad8ae98532832b4fe7a40bd262eb63a4180af4e90f9fbf3a62d2e1ff70b1fbd0443ebdece9853b82dbc2bde83c8c674e18c43fcdf4e98656b23a498ba7f3d205eb63a521d21e030f7ba04443abdd8e98fff877dc167e811105af723a615ce0c770ab787bbd6ea21f6ec874dfcf4817af9c8d074c799c17ce17177ee48205b7ed39f690656aeda33ed30a650fff82b142dce09e70e6b829dc16de16ef0af7877bc2fde0a1f0602a6f2376d30a650fffa4da4142208670f0b82c5c112e16970602bfaa326d31fff4cd487afc192e0b370efb82fbc2b3e083f061f82cfc2e7eb56904fc9c02b6ad31589063282994133a09930fff87d1410220ae10ef08982c39b616db04ed85f6ce0160adb0f6d8576c3fb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2c5fe62855dc13eebc3105bb7f317d522bd414f98af0c411bdecc5dfa2ae315d522a7e14770af5053e629c79052fa1314df1e1f8ec262c2994180ae778dc62c300414ca099d0ff4820642cce157704fb857dc2c1eff457a5c830141406cf190f1c7fd1761620b76dfa2c2995ee8a16670abb827dc2c1e08c57a5c7dd17d5228ee14f989be3c41a9e745853287a743d261fff0509a5a1412ba1e0304818740c16061d170b8b824dc13ee15ef0f4f85f7c167ec2710aafab51429b29d458602856354711ad4585328263ce1529b855b4299bdc18cacef90fc682fe4d796e64505be9c92c3ffa15fd15408d8bc2e8e1f47066382b6c3db60bdb0fe38789c3b4e157b06038749c3ff609af0f028558c2b46f6850f3797b2c1086174ef322cd84d5272ec053d26adbe5bcf24a410fe38209c184e0adb0f6d8576c3a8e09c7055387cec10f61e7b05c38551c2d7609af0600826742b46b8451a17905557f0a0a410baa856d4186a1ddd0ec1a30042e9db845860085c95508abf8505206a11610021641269e879bc15c60b13042d82bcc39e6172b0ac089cbcb101bf85860085624133a1d81051a856d475220b5504448777411321f710fa1ab3e42e920b290a7a8ac9c2e9d9b8586008319414ca099d048a854543bca0b450f37826bc2b46b685337bb3be43f1a362f05fcbda1416fa69e12520aa4e5d80a1fc7041382b8c15b61edb0589831ec2bf615270553821ec170e15470f638216c2cb6fff9057982fcc16aa17550e79830ac3b961ddd05208b58cea961f4315c3830bbed0bb3e10f896da175ff2d6858ac6b66232d0b0c090400826243ffe9c850540828442c221e1104338599c2dce1de70f0b82c5c112e158d5774831d57ec2828585328259c180aa2596bac6721610021e9d0fffa6214192a1e950abb82dbc2d3e159f30058323414ca098d048f8f2c5680998858ac69934d410a721305798212c2e36bc390af98296da121a085d582b21e43d3a1e93638282a742d3a09b30eb68eb1c2ea60af30ead8216c2be61f13044d93c038e0b1e9d0f0d8546c15e615f30b8d8296c8295ab058400831943d3a1ea34a82875b42d3a091b0a8d87bcc2be60a8b0ef58236c14b61f13041e85f74199aa1f91f2990655cc9195058f499c9f43ec625f4e282c5dbc2a3ef9058ec6ad013720b158d77e47641614ca099d0fff87b7413ba1e230b4b8265c196e1ff70bcf87cfc3d7eebe10509a38142f1ece057302ab816100a0acee702fe9843ebd8e058532830158c0a8605408887d7bcc0b86056602b181629b29478c302eb01418020c6505329be3c2b1a178f684487d15dd920acf0efc8210c125e28530fe38309c15b615db0e6d85dedb801ec05bbe583003580b0b7d460273016df1e178ec602c56353d91f4058b2a8b553680b08010632b801413021e670fcb825dc29eea8050aa287adc2b1af9c8d402c24d42b1adc390f5b8a94c11c2690ac802c2df51ff1e005fbfc8225417ce1ed767fc7ffe614ca1de5040a82d14161284f8d7fcf3be468c9cff9f3bc8a13b1ff3158d695c7dfe61802099d60fc826542b2a1d950bf38275c193e9bf937c78223b37f315890632a27e418c2158d3805823943bf28a290f2782f3c163e08430b61a57e47c020c230fe38209c15b61edb0add85e1c170ea9f8cafcc5624154e16a70ad382b6c3db61fdb0ec387e1c2f76a9f9b4659bc2c161989f98ac6a47e5a112c5b9605c647e618ca08e5535c687e63ada3332e0fcc3195ddf215455ff0a19257cf19ef9afb5bbb23ddf3cf790ac6a28a39df317db56c487f6d7921b6f98600829942ee608f31f0082a9c2d4e0adb0f6d8761c128e1fc70fc382d1c2b8efcf9061a87d0c476e15b50a7a85d5559f20a40fe7cc26743bba6d5505aaaa1e41045acf98600856241326091d5bbc82c343b4209690ebe821cc3c3984f9860085624133a09930ada828d4186a0a410409877743b06df790486878342c1a1d6925a587f24ea1a17d2efbcc30042dea388f05e0832f39ef3a7790a8b828ddaef1b779861aa0d23aef3e7794bbcdbe3c3d1de7798ac6b70e34ef36f8f7f3caf9e4151e0c5706008562418ca158d673cb422418c2eec91f11877e41086090f0b6188e1d0b72720b041197134f49a1fc7041382b6c3db60c7b04bd857ec2f0e0aa70bd3821ec3cf609fb05c38f80502f22fa31a4982904d19616c12c8e87f24ba7a17d12a9a9552b02f364ab05327f9e62acebe798ac6b51e3bcf317876c0087e1bdcf38879635c6b9e62b1ace79fd24afee31cf309890f4985b143d8a0ae70a6b831dc2cee1d6f04f78207dc162f2790fb7aa2c4131aa27947747c9e618eacd91513c82c3c2b1ad758d13cc319417f235e52af09078476c615aace3cef5042d6dec79b2e299c944e628408c63cc267413baebe0da3cc31d56161d479d12cbbee328f3158d512c791e63c36151b0579857cc2e36095b052db0384af42fc90d43ccbe3c2b69c8798551ab78310f31cf304f985fcc15e615f30ff98216c3ab60c9b2bd0a78437f730a1370dca7ee62f1eaeb8f7dcc30042b120c650532a4ee43a220b110b8887c5d0f720c0569dc61ee76772b8f10632bbb2416ce08e50efca52e43ece2fe33f066cee618cad3b9d0dc8559b2773aeb90a9ba0ee58372adb8c1dcc319414ca0c056f5c8563c2a8ab238d6dcc3195c372158f5c78bbb258b721f4f0efcb66e4145dc5b9a0759c82b0b730a650b8a98a2c75a1d9b986008a5ec3f8e0c27056d8576c39b6177b1944bb0041671e1b98632a86e62a8ad9d8e0dcc29943f0a1f456cec8563bbd730a650602b93842b1daeb98632a1ae43c8a1d570532b9ae52d730c055ff079ae7b872bfe0d35cfe3c4e015c6b9bfb59fa530d73bab96cecbe003757394b905bea7b233573787f393e857cc3c360a5b05798256d9a61d2b986008267511b294b90af487fa4103217970f3b855dc15eed4b97a5c876356971f4b9b7c7826db6973cf19049c752e70c620b76ca5cc3004133aab39044a826543b2a17e70b6b8275c12ee176f044f8327da172) (ReplayFast.packedGroup 6 0x16770f3b855dc39ee09f70afb8203c181e1f770662826b4ef1a08ad6db08280def4209b6c7cac319415eeaa90dbcac59343e5aa794cbcac599c29d28ee0d3cac300418ca0a6504ce87ffdc62a1e7304b9855cc3ae615650fb2873942dca1ee574e8bbcc5258ae0b1454a87fa4103217970f3b855dc39ee0af704fb857dc17ee080f06078583c667a2bc504ad8756c2eb60af30af987fcc2cd61e1b044d8792cef1af4b9674a8231414061e390ebd85dec15b615db05538309d7741ce958532bd2e5fbc208c50501878e43af6177b056d8576c154e0c272e3db4c6416ee156d0fcaaea43152b1fff698aa4a55d5220b3ec94ac5635992a8c797858af505b5229c794d48a7cc414bef5e15962732563ffe16bf0e9b8567c107e5f6b2d8e8af14fff6095b0aad8756c15e61ef30af985d2c2a560a9b0f9587fac3c56089b7af087ffc81d653770a98874c5c442f7151569997a417aa84250ed77dc56100209890f4e87ffc18520c910ac085f543a420b211da287cd43d7a09850e9685814129a17050ed774c563ffea7e10b9f78c5613120c650f4987ffde42a1d49056285b143d8a09c5057387b9c3eae14d7063b859dc2ade1d6f057787bbc13de0bef0ff78207d942a0a130a748563414cacd91513c82c3d44b20c055f0a855b5aeb21f6edf0ac7a742d3a1e1b048d8546c15e61ef30af985c6c3e961d2b052da6854165e15a30582874143ce2d290cd0ac7a743e26568d0b897285618ca14e970587c85613121e930fffa4054175a17ad0fd6823dc39ee171f0eef820fc147ef8150632853a4113a091b0a8d87bcc2be61deb052db60542d5df8158632853a5b521d815863287a743c8a15a3058982d343e26083d6382740562b1aaa60c80ac31943ffe89650fc28239429cacde50b5f8225c3a6e1df70acf82cfd25ca9de573f2a22c43b1de7e58a6c857d4a6ee158d326997dac5f62727d3c3f903ac3c36091b0af99988c15e61ef305f58206c2b36095b0f058266c11b6d4a4cef2c31943ffeade58f22876bb9bcb099d6af282774861aebe0eaf2c319414ca09935f7282f4c3c2e1517041b828dc15ee0c9f0bef87f7c3c7eca9149728284c2a8a095f0f4783015df920c8d5a026fb9618ca0a6561b2b2d95f5ca1e030e8b85c5c2c6e09370f4f832fc2a8a098f4372c30157209fae5c972a6b94156ee2e4cd72c31942a8ae2e5063385b5c2e6e15d70ac6ad99325cb0c75545878b9785caa631645870b9618ca8ce574e8a4b14157e0a5f0b5ba3f8599cb84c50fc76339618ca0a650f4e855143c8ae8e50eae82a5c3d2e08b70fcf822fd3a8a0b8ef472c200414cadf6505408284410ce1de7058b8259c180a158d512cabba418ead758efb2c56bc14cadb650646b5d94180a1f0f0f5ba8d93aecb8765044a82f9c3daea8d90f8761d97f0721d8d0ebba8d93b6cb0a654b5cad01551629588e5b2c57a42cce17970abb827dc101e160f51b2c56353df1c3658600826741426ef314962af5043fd208190bcb879dc2aee09f70afb8203d4ac9e565d45882ddb4acb0a65049a94ddcdf1e158d05be826ddc58a0c057b8c878e312cb0c650a74820043ffeba650b4087a0418ce17970b6b858dc3a6e1737785885635d1b20c757332ad99614ca08570602ba163cccbe4790b4e82a743adac8e129e26e99614ca1e9d0fffb641530ca1d5d05ae82a5c3d2e08b704078307c3f3e08bf0b5fa6a447d8e085b052d82bcc2be61cf30ac6a919528ca0c05723265197b872e46596b182e3b48cbd8656e1c82e3c18ca0bf920f97619613f27e32cc32c200414ca1fff65d2826042bd20a670f3387e5c14ee09770a7b85bdc3dee1df777988284d1f4a1eb70602aa0131f4b14d94bd2a9e94ebda787ecbd2c3185b74aa7a5864682994131a1d777718ad013b74b0a654d5c82df5dc629638e5d2c29943ffee74574e8a4b152d8a0b3705fb85fbc2b3e1d9f061f82cfc2e7e09bf7c9283234bed664d317d88331592c21fff0ec79c9f4f0fe1e1b048d857cc15e61ef3046582cac11560beb040d8226c2d36159b04ad8782c133608db20758319414ca1fff046787fe51a4a623572d0bc6053b025fbd711082df5a94a1df90b17a2a9475a21f090add8bd8d7a498aa5ce528e8044c161cdb0b6d8276c15b61edb0aed8241c14f60bbb4452672963af6177b056d8576c2b760c7b0e83a2293a94b08010f4e87ffc3a6215316762828042faa1d2104c887cd4768a0b6d2c49622962b120c65053287a7413261fff04b282d943bf2162f79c0a9c942f4a0ba50ed785f4c3f9284250fe9820a43d7a6ed51ac769c962b120a650f4e8264c3ffe1f150492854943f921daf0be985f442c3a1d69421295b5411e215bd0f5e8261412ddbd25863287ffc16723a016412877e42c5d8d25855387a9c15b615db0ebd8276c118e260b4750a0e83f24bb6c5063aba494df1e8340f492c29943ffe6f8f0ac68763cbed664d317d8bf604118a40eb4b12988d4154e1ea7056d8576c3af609db04638982d1d4283a104676589610020c650fff9c9f4f0fe5e7d0f0d8246c2be60b7d057987bcc11960b2b045582fac1036089b0b4d8212c2b36095b0f058266c11b608cf7110a80943b5ec82505b2a1094157a0bd51380bd0143e698425840087a743eba3b450fee85f54eb021f04e412c20042a62cec50b9085884768a0abd13806809610021e9d04ce87ffdab8acdc50eee82f743eba098305ea856f42d7a1ebd1f2f87cd42caa158175e2874c42a6209910e909cf8bd78b0c65053287ffc12ca1df90b179620412de0c5904d2878e43af6177b056d8576c2b761d071d68939739b8b1747056382b6c3fb63dd6eae2c200418020c650fff82af4768a09d50bea856042c82cec50efc858bc3d8616590f1c875ec15b61cdb061d85e1c3a8e929113058290413c60bd11f90821839d8b1d310a9890474e125b6c58fffac2c416bd96c5dd62879dc2aee0af704fba2b15fe89bac5f548af5053e62c8b16548bcb15158b1d8d76627cb17616208ded962e2a45df921f8ec962c599d1dc1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb6b584c4831943d26ae55585a82eb42f5a16170feb873dc17be163f68588319414caae550eb9b0ad413f20c05680a85a3b856becb57c6a831955caa1d730572b4053d96b0c650b47853a418ca1e9d572a8284c3ae682d5044ea51e43c36151b480282bcc2be61cf304b58296c2b1a40eb5a6c6c2d74e6a0c650532ab95505aab7350b738235c39ae1e770ef78287dfc6a14e50aa2a1b942e1db735fd9a85a5c3e6e30e9761a69cd62b120bc904cbbecd618020c650532ab95414261d737f1a853942a8a92e54e9a8310414220c670f8b8559c102e0c050ec6bdfe33a6b08010632ab95414261d73416aba4d50a6a0881043382c5de46a1fe6c29ae0b55d86a1f310f1bacd5410ade935860083194133aae550eb987fa410320c190b3385e5c2bee843572b27f8d661d2080104c487ffd61aab23505088219c2cce16e70f0b82c5c112e16970b0085e254eaa1fe70632ab95414261d73416ab1d55e46b158d41426c8d618caae550eb985635a11240eb0632ab9543ae65e7d40089f1f3d86b0c0104ceab955ffaa1fe9040c830642bee0c0f421abc35416ed84358532ab9542d5aa8350602aef84136da8358632ab9543ae6158d0ec6a9ae418ca1df90bdb876dc10866b8cffeac2995cdaadbd57deaab8155caa16ad0632ab95414261d73416abe3542f1ec6052186a1813f7abae55786a87d7bb7abae557eeab2f55e1aa1d5ee5eaeb9542d5af8d50ac78763418caae550509875cd05aabe78feeac319414caae550eb9ae755f1aaf5d50602a2353ebab0c65572a8284c3ae682d50b56ac2c4191e9479573c6e75618ea0c650532ab95414261d73416aa3b5413f20c057f6a85634889616ad0630a7ee3fdab0c65572a8551418caae550eb985ab5dcf18ed58632ab95414261d730b56be413cdab0c650532ab95414261d730a9b832ddc5aa0c57060285ab42b1af9050632ab9543ae6fe38f16aeb9541426221537c760b56133a1fff044a857743bce16d704bb875bc113e1e9f04cf8767c3f3e085f1874829952e02b8d4fc6aeef855ca9b8d58632ab95414261d730b56ad1e58a0988d5c0888323be1ab0cad5eaa6c356100209890fffab9543e620a49063385e5c11ae16d7041b878dc3a6e1f370f0082e2566aa08570656b1d554eab0c755eaa71d562b1aae550b7e831956f2aae550eb982fe411c26d253fd6bb1e366ab0a65572a830142d5a0c65572a875cc2b1a8438deaac31955caa1d7358587b55618ca09930ed682f4c3c2e1517041b828dc29ee0af7057787c7c193e17df0fef878fc127e14e90532ab95522aa0c055df087a3b22ab0c65572a8284c3ae616ad4bbcb70e4191a1e8d5a028257b5cab0c654bca87ffd6f2aa2550b5f87afc192e1d37059b877dc17ee0bef0bf78567c3b3e083f061f82cfc2e7e09bf1874a734584021d8ed12afe1542c3e1dbf0a9f856fc156e0cbf055f8317c3c3e0a5f0b5b8583c3b2e0a0f622a8c3a599c9c4558632853a58401f8558532ade5429e68f9555d0857a42f2e) (ReplayFast.packedGroup 3 0xc65572a855142dfa158d0632ab9543ae617350b35825ac2ad60af30af982fcc1096095b0a8d8596c5d628408f23ac262418ca1e930fffab9550f6a1d49056285b143d8a0ae70f7387d5c2cee0aef0f7782fbc3fdeefb50aa2831955caa1d730a74a89e3df6b0a6505878301418ca14e90632ab95414261d73416aa51e51cf187b5863287ffd5caa8bb50b5f820fc167eade57f1a62ed63d26ed5546da8780c2aa61d170b8b858dc126e09f70af787cfc126a0c65416a853a5ad098db58f49adad43c461e53054b87a5c2e6e08b70407822fc18ca0a655bcaab9543ae68eb51f638216c15e6084b1758a9d55fd6a0c051f7b82e3bfd6b0c655bcaab9543ae63ef7416aae414171d8eb586329fa8d5ca9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9750f5b85bf42b1aa5755aba90af52c61b5758632ade555caa1d7318fb695d618ca0ae5175889b4c3db1b9758632829955caa1d73416a8301461d2a804f8bac200418ca0a650f4e87ffd5caa82d5723a83254152a16950f4a8579c17ce0ad70f6b855dc2ade0b6f0b8f87c7c153e169f0acf82e7c2f3e0a5d793a87c3c180a158d0a74b8923e4eb) (ReplayFast.packedGroup 1 0x572a832b410020c650f4e87ffd5caaf17504c0857a43bd20be905338799c172e1f97063b829dc11ee14f70b7b87bdc3bee17f70ffbb94c55caa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 73, 87, 97, 153, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 180 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h73, h87, h97, h153, h180, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b43 b48 b76 b90 b103 b107

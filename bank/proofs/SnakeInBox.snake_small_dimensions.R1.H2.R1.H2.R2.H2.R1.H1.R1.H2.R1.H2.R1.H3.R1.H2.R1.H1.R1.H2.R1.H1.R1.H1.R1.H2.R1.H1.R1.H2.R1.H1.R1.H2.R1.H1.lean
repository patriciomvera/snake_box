import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 22541666164743))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112710479093893)) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (.fork (leaf 25840603750407) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136348821) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 30238650327047) (leaf 47830836371463))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 118209782145159)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 12550643867) (leaf 12550627475))) (.fork (.fork (leaf 12550627467) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 99517145063557) (leaf 125906229436549))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 100617059360903) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (.fork (leaf 33538124898341) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 136902151184537))) (.fork (.fork (leaf 1531963) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 64))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 117111747289221))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 56630687883271))) (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 118211393151111)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595147973) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59928820162573) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 1712209)) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750395977) (leaf 101553901283135817486237712)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 134704470319301)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539)))))) (.fork (.fork (.fork (.fork (leaf 52232641470487) (leaf 65427317907527)) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526963769429)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332555800609)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (.fork (leaf 15369789635) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805190037671) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216616) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 148707174052606756505026764))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 149916247450678124873384112)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833451) (leaf 935920755438411884356153589818)) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (.fork (leaf 16980598971) (leaf 17114816731)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768221) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4227337))) (.fork (.fork (leaf 4276489) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4227401))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4211023))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4309329) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (leaf 4211031))) (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (leaf 4292973))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4292989))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4538831))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4473321)) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4555249) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4456951)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (leaf 876563))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1335387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (leaf 1335403))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 14698266670))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12550832180)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13691740236) (.fork (leaf 14228611156) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 1532011))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (leaf 1925187))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (.fork (leaf 14698578004) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 14698594390) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))))) (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 1990747)) (.fork (leaf 1794163) (leaf 1990875))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34298b91831a24853084505cc4e0a619120c1305a2880a6184a08649fe4c5eb462e20c889be4c7ea4163127c985c085cc419112bc98ba387c9c13460d8c9ee4c26ec17760cdb0f6d82fec2df6242098e4c5eb410a521c9840087c74165234c89b64c2274151a0e8d049e838c4134522c98f928248c148a08529a64c20043e3a0d29050c836da61931f451fd0483262f4e0d8d0b6d8231a6e930809051887bc418e20d890608839b416912d4985a18e6c26a930cf106a0823543e992949864c82762629317ff043f8f92615fa0b4e9724c320c1d2536498bf882fc410623fa09524c5d6c15b61f5b0b6d822ec1b7624509224c201c1c0e16b905fc4c126451208ba9024c5ffc3e2e1f37058f821fc3e9e1f7d14c44ce263e4a0de30452829141bf21fa306094e6263eb60dfa94c4c22742ffe1eff058785d7c2efe1f4f059f82a141cfa27309144c7d6c1c0d3c898f928378c3ffe0bc505588219413920a451d304fc2610021f410ba0839e24e1328f114804ec262db617fa9584c20043fe20a51042b8295c12ae09a917044e42618020bc10be085de242130c85136888fc25c1308010ff887c9418a20e51072b8295c12ae0d571518821147ce208789404c2a1c1b0e1f5b0f6d85d6c3d7616bb11f84efc62eb61f5b16104cfc66de20be291f8c300410120bf10bf8831c41ce20d890be88350243e3093304f5829725de30b9b06094dbc63da609d305a64ebc63f3631909578c5b441c9132f185628316245e30be304618320c71e20e929278c358c1d2538f186f685ed251e30bc70be38336c2db60a470bc3828d410e93b718b748adc63df20ae305dc838627ae30e9304a18330a6ae31f5b0543495c612660b9b18c84a5c61392317186128304a42e316db04d34f9c61a96093305254d9c63fe21f2506f185ccc3e660cf30fcd8322418260c450be28a1c63e4a0e330b99824cc3e661ecb0fcd8bcc277630c0105e38209c19b60ddb05fd8276c1a8239b1860082f64114209d890d8c242c1a16093305998212c1c962ab1855c831e265630865049987b2a79630a4504324b2c6182637a10675492c612160b0b049987ccc17360dcb1798cc64410c937318b6d82aea4e6336e1056e4ecc610120bf10bf8829c410e208311908836224a630e0506e2821925263088b05c588b424263082105c04f8c610020ea106d082e024c632a211d004e8c63e661f8a9518c7c943ed20dc50b7c4f0c619060ac5072c4d0c63ffe0b1d0b768c0c250630cdb065d4c0c63ffe171d1d0882c725fa30c01054a8363413821f9095e8c39a42ef133d186a088f46152a0a3107464b7463ffe09bf06e6838fa73a30b330bcd4a746180217f105f885f4414e20d409b68c336c10f526d18600820241aa20b5106f848b463e321f589e68c7aec642234d18fad839c4584138d18ff887c941bc60e4504a28f7825ea30ca307294dd463e4a1fc5041289f8256a30e4504324cd461666098a91a8c2a541ad13d5184b68394a5aa30c0105438361c3eb61edb0bad87aec2d7631e114084d9461b9608649328c7fc41bc61fff066487bb43ee20c131bd0839ca48a331e11a904e1463fe20de311c887ffa40a31f5b06234fe463eaa0adc97c8c380c1446085293c8c351410a53b91840087c7413ca17f491c8c36b4175a3de096c8c2a541a813591865882e024b230cdb043d82d2253231fe10fc84c6463e4a0de30fff82f4c2fa60c129348c202416f61f7b0fad87b6c3d7616bb06c4831c417e138918f8e8378c1b3a0b9d06094fc4615fa0db69788c7fc41bc61fff0b7682bb466230c8904368304a7a23097d0fde82b726a231ff106f187ffc3ee60b9b06448304c175a0e231dd0498466742090c9d08c2bb44fc12a1185318253264230c010f5d836ec3eb616db045d82b6c502317f105188350240231f5b0f5d4ff863ffe0ced047689f863fe20de30fff87eb42f5a3de186448304c2de60ab3042d4e78613c20d8894f0c2d4c182531e1840482fc42fe21fb113e04db861802080906e385f1c104e1f5b0b6d8376c11760dbb04ed82fc42fe2083105188bd861b121fb106a049d863eb609269db0c7fc41bc61fff0715824ac12661f330fb982e6c2dd62a610b8e82c745cc30bad06d68998619123a618f768304a54c31ff10f9287ffc14520e2906444d1861bc61fff075582e6c1b6a0aed06094fe8618e20d8897d0c304c6f43093305cd49e861166099a9dd0c24342e3a33a1863582ccc15d53da18f9985baa5b430c010404830c43fa22e2094d0c300410120aa704d38369c3eb616db06ed822ec15b617bb13904f2861802080906e385f1c104e1f5b0b6d8376c11760dbb04ed89c8617e217f106a0831c468412321864a82b727a4308651690c7f141911352186008202417e217f10638820c414622e2186c4835041b7616db056d4a886154e38210fad831c4584308bb05f84d0862fa20d889210c32641bb13821840482a9c1b4e1f5b06ed822ec2f763bc093e0c20c41b113bc186c4820c42fe133c186f187ffc1cd60b9b05268970611da0c129ce0c2ccc18d60d0c98e0c24cc19d521c19d008fb06154e2e411b60ceb044d831f5b045d4eb061802080905538369c3eb60ddb051d85eec2f221f910f908ce0241830c010b938d6041bb61f21059d85e4256830c0104048249c164e17270fad85b6c1bb6175b0f5d82aec167628409720c300410120aa704d38369c3eb616db06ed828ec11760adb0bdd8a1062f221f9106a08270413c216f113c0c37241b113b818404829c4670317110b78825241b112d818676832226b030809049382c9c2e4e1f5b0b6d8376c3d760abb059d85bc42f221f9104a48f2062e220d889640c27842de224818438836227103088307494a2063e4a0dc50fb485b627e0317910fc887c441bc20d409d80c202412760dbb1180c5e443f220c910bf0836224a031f25061c8f8025203089d06be821f415b93e018f92837143ed21f589300c7ccc19e53a0185f1820cc18660e929100c202417c60cc50562831941b120e9306488350c2fb1) (ReplayFast.packedGroup 6 0xd1d057582ccc69b2098b0fb087e6275ab1ff10f9287ffc1a160b0b059987ccc13160dcb0b758e8941a3a1f850fcc821942dc21ec906444ad56180208091b0a8e89452021f4506e38209c1b121f5b06ed828ec13b61f910bc88e95617c2171106a04c956101209c51bca82f7c6c2a290106e387d6c1476179114c885f241b113795840087ffc135a2d9505c0836a415c2211496cac7ffc512a0d19046c82c2c2e16092f0f99822cc1c4a16eb04cd85dbc2e3a0d1d0f7185be414c60ab1053a827b2512b08e90574824bc1c4a176e978ac3004101228a519ac833943fc20be10b8387d6c2eb61ebb06a0836242e221790908ac2c642f32335106854d8561b7626158b6d85f1c52012a1584008242c1d161ecb06758326c16320d190f718278c1d520da90bb48368c184630a505c0834cc2e660b330f998382c2f160cf306fa822e43e4a2ea51bb28e8943f0a1f45043287e6419f21f61115285dba69cb1fd10bbc8301c140e1f5b066d85d6c197621089bb2c7fc43e4a09c50632821941c8a0c890ba48e99415b2092f04f48298c574a0cbf074882d0c16aa27089d32c7fc43ffe0e110b64834741d5a09ad05ef8e19668d22865840487aec1b1217910fe887f84169236d1071d4ae9610120ad9049782d0c1d223dc906c487f443fc2177905c88e664140d2ea59d00888946d820aa69d52c7ffc135a09750b8e48a96694a3ca58fad8b29614761f909a52c20243d76248114ec4a29666b21f909852c208411d20ae9049785dbc12720e25111282d0c1d223dc91cac8a4026a4b097106168a764100a1f5b0483822ec19b608db04dd88422744b20a914804a89611f60dfb14a448896180217651d0082a9c134e1f5b0b6d8301c15b617790618835026f8b09db06ed8209c52012bc5840087fc43e4a1f1d06f187ffc740a0b19068c836a42ed23145049987b2c19d60c9b181c87b8c13c60a5d0711837ac17d617eb059987ccc15660bf3067987e6c19660c1305c085d4c16a60b210690821941a3a09c9052483222628b0801060087c741bc617ff0719839ac3ed609eb05c08db6414ba08210b9082c8411d20ae90b6187b0c13860a97055b8223c3e3e08ff0ff185bfc6072172f06778253415360e9b04cd824e41c4a0b330f99822cc3f66082b063585bac1a563e051e82820fc2e2a09d5063a82d0c1d2217d91a6c82fec17c20cdb046d835027a0b1ff10fff826b42e3a0d1d1e5c829d4181209ec9f02c7ffc121a170d05d683742740b1f1d048585c2c126608b304f58266c60720a5c9c02c348c1752300584f18e4e416313ff99f7c820025ff317eb05c082acc19653bf98f8e89de412660e330fb98e8a416e61773045982acc2e160d9b127c4fbe616320d1906d489be63dd20b809d7cc22f43da92af9849987ccc13d60b0b074d8297449f33379068c4e3e65a7216ea947cc326c1b3609330559838cc3ee63db893bcc7c741936229919bcc32f43dc52379868e8297453320cea9abcc7c7444f2093307398326c60720a5d05f585fac3e660ab30679832cc745122798f8e838cc3ee609eb1d14829742ee6303905598366a7f7329a9068e4bee6126637b9864d8278a4f732bb90bb182d3257730d710ba64cee63fe22db90f924f6e62ee63a2896dcc7dcc5a4225b986f182e6c12b60cd30609486e6104a0c129f5cc20043e3a1ee504f285bbc3f3e33c0995cc23b4712122b985a18376279730c9b054d824cc166617ab0fd9831ac78720dd105864bce616860bd89b9cc227417c60bc3041182de2667335710f5d48ce613f60cdb1f1c4b4e63e663539874d8278a4a730ba105c04e4e64f42170a949cc2e442e4e0ddb059d4f8e61c761f90971cc38c416f13639845985c2a4c7308710bfc4e8e615762450951cc29b4194620c917a84f0e63e3a0de304e185fd248731f4906444e0e62e3a27d9058e4c0e63e3a0de30b6187b0c2dc537d99bd487ffa4fb31fff05d6836b4535133d986e385f1c3eb616db04938269c74020cc294ecc201c1c0e0805060287c142d7136d98f8e8257c19be0a5c956cc7c7415861f7f052e4f36610220a8304ac4d36616860e9105c8828ec3eb620d9847d837ec19320bd89bacc2a441b112759840087ffc12ea34a899acc28ec1a761f5b0f6d82a9c110e25989cacc5f1c42e22e5898acc7c94147209a9058c4b96610120be306e382f1c2f8e1f5b066d85b6c2e0e0bfb057d8339444020c990f6c8276419220d4306c485b141d252b998f9287ffc188a1fad0670839226b330d75058e4966674020ce49cccc336c1c7529998499827aa63330ab9043c486663ffe0e750bca827526d331f150f6a49a663e8a09310bbc4aa6617c63a011eb848a6610021f25073987fcc121608f1068c8246415820a3906344bc663ffe0c9b143483a6a76330de30fff826b42e3a0ceb0b75824cc3e660b9b074d8c4663dc609e31f0cc2e8c5c330e2306094d8663f2217911dc08350418622c80910cc22742ffe0afd0f7f87c5c3e6e177f047787ebc6fd22fe98fbe82b726fd30de30bff87ffc1b8e0bc7041387d6c19b60ddb045d82fec13b630e90b5f8218c19c60e230609823b419a60d830bc182cbc1d220e2506f485f6271d30bf114e88920261d30801060082e3412e23b910b7885d4418620d0d06a082c5442612d6985c18334a6ad31fff0fb68295414992969845d836ec134e16f11d0083a4c10e20d2506c487d144151226990608ad0278d30b3f1634c28b4409134698fad828ec2f21386985be82b7250d309330f9985bac2e3a0b1d1bd4c7eb42f5a29a89dd4c20043e3a0ceb0b75824cc3e660e3304958f2a273530d5306214a6a63fe20de30fff87dcc173626609b54c7ffc2e3a3fe1058e4aaa63dc60e331154c24cc19353ca9985482974695309d506ea831541c2a0b809854c28541ba920a986e387d6c5e53170706724dca6154e27298fad822ec13e12b298ff88378c3ffe09eb05f5824cc3e660ceb067987e6c4253171d058e87eb42f5a26609314c90a43e493a29840087fc411e21f710468833444f91)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea906d485da4157a0cbd0b7487cf419d21ee906308298412c20867073382b9c1bce0c17048b8325c1c120d0906738239c3dc61f670f828326c15360e9b04cd8366c12720e25049982ccc3e6608b30559821cc159617ab05cd8256c3f66098b0415831ac14360dcb0b75834ac2ee633a3103185f8c70c609ad0b8187e64114a0cd3047682074772217b104ea87dc42e2a3e049c31c7ffc1a3a08ed1dd14818e3e4a0de3060982894128a08649dd1c5ec43ee23cb899d1c7c941bc61fff06118388c182622a3068e85c7411a60c75043287e1416862a250fad8ba945e5122a38bff87ffc135a17030ff387e6413ea1f8517528e8927e4708010ff887c741bc63a05052e82c641a3209eb06f582fac13520933059987ccc1ce60c9b070585e2c3f361ee304f18e3d41c460e0d0609823c42ea60d530fd18af141cc209610b8082b6413d127c38f8e8217418ba0897045b82e74740a3579058c826a4578929c38f8e8378c3ffe2b5d14a1821742d8609c3044b822dc153a0b9d05e78c0e4740a0b39064d82a6c1d360b19049982ccc3e661f730405831ac1b9616eb1116826b4107e16f5122e4a50e10021ff10f9287c741bc61fff1c418260418a20e5104a8824046d7a0c9b054d8266c12660b330459827ac1736095b04058392c10560c6b0b85834ac16320d19175e85c34161a17dd06d6826b414ba0c69060985c54157a0cbd0f9e829e413aa08a5040e8334a710708010ff887c943e3a0de30fff8eaf415020e6106b0838042e020e0906848daf419360a9b074d8266c1b360933059987ccc11660ab305058212c15960eab0bd5827ac1736095b0fd98202c1c9608cb0415831ac1b960dab0b7585c2c1a561773058c834645d7a267d06d6826b41826257d064e82af4197a16e90f9e831a415722f7d040e8234c11da09d504328ee442e2a17b90b864bdf63e4a17ff0fff82c7419a60bb50452835d414f20a0d0f6a495f63e4a1f1d052e87ea4168a0865041285f1413d1267d8f8e87ffc1a3a207d052e87ea42fba1f0d0486837442fea084d0fb8481f63e4a1f1d06f187ffc193a16e90674831a4537a08d3047682194772217b905864a6f63e4a0de306098289479612ebd86918d0a26d7b09e306918f7b2757b1f1d198e8a2f41266090b064d834643dc60cbd11264a2f61bc60e330fb985eac13d60b9b11ee88cf413c6275d170c48cf610021f1d0fff82a6c1d36099b059987ccc11660c6b0b7585c2c1a560d1d058c83464607a0b810f7485c8414ba17dd0f6a8b532607b080106f187ffc15821ec1068687c342fea0e2312e048f7610021ff10f9287c741bc61fff05d6836b419120c13061289d7415360e9b04cd82ccc3e6608b304658372c2e160865058c83464168a1fa90bd489be414b9275d8f7182e8c44992b5d8f928378c3ffe170f10e48242c1a160b0b0b85824cc16661f33045982e6c11960dcb0b758266c3dc609e3071185c8c5ad9245d840087c743ffe331d10b682e745cea0b19068c832f43dd21f3d0f718326c15360e9b049982ccc3e660e330fb985eac17360c6b0b7582e0415821ec1144e834741a1a1f0d0bfa8388c6571289d8ff887c943ffe0bad06d689f64191238910612896e2663b08010ff887c943e3a0de30fff85b9413ca1f5f058083a747bda0c9b054d83a6c13360933059987ccc11661f7305cd8202c18d60dcb0b8582c6418d217230b8682434109217b906d6896327bdb1f2506f187ffc3dc609e3071185c8c71da0c69058c8242c1a160b0b049982ccc3e660b9b04658372c2dd62d6c9c76c7c941bc61fff0ff98202c18160933059987ccc173609cb05758332c5adb0c130ba982d4c10ca0d1d05d682d1242db08010f8e890b44f5a224d064d8266c126608b30719827ac2e160d2b052e82c641a3217dd04348beb63daa172105c049eb610021ff10f8e8378c3ffe16c304e18370c153a30391d028326c15360e9b04cd82c641a320933059987ccc11660e330fb9837cc10160e4b06358372c2dd60d2b111682eb419122d2d05c08e4b42e42081d04ea4b4b610020ac10f6085c32725b08010f92831a417020d210b9082c843daa09c905068229414f1222d840087fc43e4a24cd0fff490b610021ff10f9287c741bc61fff16a682b0c2d8609c304478337c11fe0a9d05e78c0e4740a0c9b054d83a6c16320933059987ccc3ee6080b06358372c2dd63b4d041f826b4499b0d1d0586824342d820c690f6885ee419121ec904324ed3610221f9119a6c28ec469b1f5b06e38a4025a9b1fff1e068893419360e9b04cd824cc3e6608b30b7585c2c16320d1914c68e0e2449b1ff10f9287c741bc61fff04f18e3d41a460e230b9182eb414ba09eb05f5824cc3e661f4b0f65833cc3f36382892c6c322440520c1294c6c20043e3a0de30bff87ffc19360a9b074d8366c12660b330f9982acc1c661f730b9583aac2f560e6b04f58246c3f660c6b06d585dcc74520835052e835d43f520d230bee821a47c0a0b810bfa8348411d21721059087db4176a39a906a64f0363fe21f1d0fff826b471ea0c9b054d8266c1b362f19049982ccc11660ab3053a838cc3ee6172b04f587ecc15560c6b0b8585dcc74520c35052e82c643f520d230bee8277410d21f0d045a85e241ba138f58f8e8378c3ffe1ee304f18348c1c460a5d04f582fac12661f33067587e6c53c20d1c92bac7c741d3227b506ce82e7464ea2e758b858d1d411660e2304cd8278a64eb1f1d068c8ffe4197a2aa89a3ac378c1216170b0499822cc1736099b060982e8c3dc527b58f8e8378c2ffe2bc50fce87bf413fa0dfd05fe8345c1a6e0e0f070f8257c177e0b7f0fbf8204c175e0c85150a824cc1c661f7306f982e2c10960d4b056587dac197208b906fa8acd2766b1f9504ea4acd610021ff10f9287ffc7d823a01192a8ad5417be09ad1d6a82c641a320da905c08208411d20ae9059083484125e3dd51bea832241c8a16e1043287e6466a209ca9beac7ffc13920ced065f8a404185a3ca09eeac7fc43e4a1fff0452828943d92) (ReplayFast.packedGroup 6 0x1f9b049987ccc1c560beb1d634bb1e3ffe3191196385c72758f2cc7048a83752658f1fff18c88bc4416392cc79a2387c72698f1f1d0fb9833cc12661f33071582fac1baa2199048a82972768f08010f8e833ac2dd609330f99838cc13d6092b06ea8275443321f95052e82454170126478ff88378c3ffe0b2d0b9682472788f1f5b053d4b11e17ea0a4c9a23c866414b9244784d682432708f30a9052e4a11e11d20b809823c300410121f910bc882244152239e106a04ae1e1802080914c887e442f223a5506c44961e12660d4a9cc3c20041a320b19057485ea417012e87845887dc26d0f1f2506f18272c15363287927582192450f1f3306e54f21e17520b189643c7c741bc61fff05c98288c46f13087840087fc419360d9b049982acc1c661f730bb98322411e21f711a83c7d446b2125078f8e8378c1216170b0499822cc13d60b9b04cd8304c13c61ee305118218c14b92c0786f18304c173609330b8d8326c114609e29ffdc2c64175208010f8e82c641a320da90674823a468f52dfb8b9982c2c17d60b1905d48beea63f70be305538f3ec6af60e929b7dc7c741bc6090306c98297418c60ae29e7dc2024113a0be30f5d835ec11f60dfb055387e9c1b120c9907498350c73620bd9040c87f242f7a0dd29abdca404178e17c7066d85b6c17f60afb064c891ea6cf708010f8e82c641a320da905d485ba415d2347b97fc8297248f70d4304ec4e1ee49621f24943dc22ec2fe1307b8642828b47f7736e114804beee3e3a3ff9052e49eee2eb60c4706a08224410e923bb840087c943e3a0de30bff87ffc53860e991c0289f0c6c760d290b948299c1a0221c904858342c1616170b049982ccc3e6608b305cd836cc13160a1b06e585bac13361ee304f18388c1826175305a9821941a3a0e4504d685c0c3dc217989b1dc20043fe21f250f8e8986c1302085105848319c172e1757066b820dc126e0cb704808282412123e1b13cd89d6c126609eb052e8b9d462b20d1904ab85da4197a16e9067487b8c1aae0e57074d87c1412720e250f998372c10ca1f8505a18a8943eb60af50b838870419c9275b8f9287c741bc6090b0f658326c16320d19043287b8c13c60ea904d485da43f0a094506d1832f418460957052e8321417d61f330fcd8304c2f461fa30beb8355c12e223f3040449e6e3e4a1f1d06f1822945536093304858326c1a321ee304f1832f42ea60e23174dc297418260beb0f9987e6a55371f1d06f185ffc3ffe088b0565827ac14ba2e75068c832f42dd20ce90f7182264144a0a9b0bf18234c16660d1d06d98262c143609ad0b8187b843f313e1b8f8e833ac55f216ea930dc20043e4a1f1d06f187ffc4a260ae50b7287b9413ca09e705f382b5c19ee09ef042f8397c11be0b01044085e7458a60c23071185c8c155e2ccb15958d6ac138a08a51c758347419d616eb049987ccc17360e9b0609893ae2ea61ee29c75c7fc41bc61fff04698304c1736179b042d824cc16660ab3048583a2c10d60ceb064d8382c2de60b19068c834342e3a1ee3064483aa42ed20cf90ba885e2418ea0da305c4839bc13d234a50f82835643eb61f9906038249c14061779045c8fb04118a2a989ad5c7c941bc61fff1c558347455561ee305a98304c71a232b105cd4aaae3e4a0c9b074d824cc3e6629a906e58ad4271571ff10f92833ac3dd60933055987dcc2f962b5106444acae3fe21f2506f187ffc181236cb12e5824cc14160b8b05cd8a6a418260d1d057585bac3dd60b330f9982acc3f660c6b06b982c2c1d3617cb068682c641a321ee30432837441aa61fa304cc87dc413d21f49056c4972e3ffe17b30435833ac1a1a0d1d1328837426d971ff10f928378c3ffe1ec906128b2c41a392ccb8f928378c3ffe0ead05d6826b41c1a0e9f1a858304c70a20b9b0bcd85d2412660b33048587b2c1c5609ab06758326c17e60e0b0bc58346c16320d190f6a87b8c1d521769064285bd460960cf90fe2827a260971ff10f9285ffc3ffe08650fc282664531616c90b768210c15b208b91c3283a44105d298b840487ffc163a288b0fb482be414c6082f04e482e7c12720e11061682d0c7b9234e506c44a22e17c60e6f04f48f9cc15b20d83045c8fb045d4a2269178a8330c1a4a38809a85c7fc410121f2506f18254c60661ee306d182d4c2ea617a306a987e8c173e0e6f0f828d7cc19121f7304998242c3d960b19068c821941d5217690fc2825c447e735250616824947d6535f38f9287ffc2e922e73068c8242c1616170b0f85824cc3e6608b30559821cc1be60dcb06d585bac16e60b2b043282c7411e21ed50fc282ec412e209c906168f9cc105e093907128d494744a0be91d008b6846e513e738bff8e94a5ce71fff19d982c6412160b0b0b8587c2c12661f33045982acc10e60df3050582e2c12b60dab0b7582dcc1656353304f44cece10121f2507548cacc12661ecb043287e1412e20c2d1f59cd8541b121fd10bbc827c45567283105034cace3e4a1fff0439837cc14160b8b04ad827a47c66086506e582f2c2f961f33045982acc1ae6092b05d587bac6a6708f10f6a82c741762315305ac827227c671f8504cc82b641c2208b904fa82f8c50ca2ea51f6087d6c1d260ba704418394a60671ff10f9287ffc19360e9b04cd8366c12661f33045982acc10e61f7306f98282c1716095b13ec8372c1b5616eb0b85834ac2ee60c89058e82c641a321ed5047885d24184a0c750432832143f0a099918a987da43f46082f1f5c824e4173e0c2d1c3287c447942290098a9c378c2ffe09e915298354c15b23a538688835d254a73eb9066982ec478a7175904e44b14e3fe21f2506f185ffc3ffe09e3064d82a6c1d36099b06cd824cc16661f33045982acc3ee60a0b05c582e6c3f660c6b06e5836ac2dd6170b069585dcc121a0b19068c87b54175a0dad04d689f6413520c89060982c747c0a0c250fb8821943e621f4904cc827a415b21f8306ba4944e10021ff10f9287c741bc617ff0fff8fc8c5cea3159058c8346464ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff10f9287c741bc62dfb1f0d8c79c6cf625130f998c9d42d960dcb0bb587e6c14ba342f04f5837ac10ca093305998326c6d0e09e306098818c3d922c86922fcb7ec3e660cf315308be7c7aee3ffa97cfce014716d379f86008227417c6236f135b8f73c74020a3b071d85ff43ffa080306018397415fe1f5b066d87aec1bf60c4704fd8281c108e08a71bc7834bc4fde087505ea85d5467ae0eb4978fc5ffc3ffe09ab06758d662563f0de30bff87ffc1c32090b068582c2c2e160933059987ccc11661f7305cd82dac1b960dab0b758266c54c20d75058e85c7413c61ee3151382e4c58ad3fef8600822447d1d37ef841882d224fdf0c01040487c941522089106c48350417121fe1072c83ad4139e0e95041c83a8c1a7e39090bd782114160a172311678278a59df092905078ef3a49df236f1d004e3be2f2229911bac4c3be16860e91043a8311c148e1f5b066d828ec137621ae91b7c2a9c52de1f5b051d8a6424adf299106c44e5be5d9e1f2494b7c2024154e0da70fad8376c147617bb1bac85e4254df1f2506f187ffc19360e9b16e788b3c12661f33041287f143ed60b9b0b75827b4645e0c1295d7c2d0c1d22087505238391c19b60ddb067d87fec5f1d31af9e17828ea435f0809074882c945d1d36af8f9287ffc128a0e4506368fee2455f1f1d06f187dcc19e616f3049987ccc15660c9b05f58216c3dc609e31d97c248c579d2b2f8f928378c193622cf0499825145de1252f8f928281455ae3df71f6082b3c74020b0504828363c481e0b8e9917c21b41a39222f845d8f0be3eb60dc715a74d0be3e4a0de304a28391418260c6d169b4ff3e1b3627cf055985dca4f9f2e8718434ef3e59ae2b4e95e7c2c8c679f0c1305d1829727b9f2eb70bad4b73e3e4a1fff074d88b3c3e660e291b284873e16860e91106c4bb3e1b8a268f124783a6c54c21f331b2848b3e3fe21f25064d83a6c12661f330fb98372c54c23d209fa7c326c3dc52f4f8f5d8dd3e1276304693a7c8aa44d1d3b4f843187b8a569f089d063e8e1a2469f0dc70be38209c3eb616db06ed828ec1b76214f84ed8ae1a7c9f0c01044e85ffc3e5208a9065482c3c2dee1fb7063b820441d220a8305a1829641bb239890f7d4be3e1932378f87488bce24f1f0de3048585c2c126608b305cd8266c13c61ee30fd18318c18260a231d024fa3e154208749747c36243fc20b909347c7c741bc609e30f7182c8c12461fa306318ba6a491f1f1d0fb9833cc12661f33064d82fac561d370f9f608f7dc7402240e9587c278c3dc60b230631829725a1f0d191be48943e19d20a5c9c87c301c4cae0a069887c22742ffe0b5d058b82cdc2efe0aff0519822e46bad220f8bf482012781f1ff106f18c3dc3ffd240f94fb8231419ca0925175b820243d763fd706c4838ec3fc21fd106b6896427bef1707044387d6c3db60d3b1feb4a7de10120be30749834946d6e1f5b0f5d8ff5c1a761edb0443833943e8a0d890548821c44c6d28f784e48322261ef08ed06768f7827eef0c890676834726eef0927066149dde10020e3305c582e0411d20cd89ebbcf86c63cd2d7785418204452720cc29cbbc20941131297786bd87fa4694921778422821927cef2943074c8e01464ee3f231dfc895d264ef1ff10f9287c743ffe084516fd826a43e660b19067985fcc1b9616eb0fcd8242c1a16387b155b824cc16660c8904f58392c175a0a5d13ab834727d6f1ebb175bc7d6c6d6f0a3b135bc7e4417c23436955bc7fc43ffe08c9056487b244aae0d1c925bc2394438138b7974b8f21a516f0cc3185bc249c2e4e1f5b06ed82cec7fad2737840487aec100e0e0706c485ae44c712d378ff887ffc13d60beb049987ccc19d60cf31e13834726c6f1f19046c498de17c60a7b0553830a42fda0e929e1bc7ef447ad2c3785d683922686f0c0104048a6442f22089105488b8827faf175b0f5d8ae1a6faf0ca119eb49f5e2f221f9104488cf5e17c20d4091ebc28ec3eb60dc7136b4d75e113a0be30bfe87ff411260c93066183a1444d136d792c38242a4daf089d04be82b7255af089d0fde825f415ba2cd786e385f1c104e1f5b0b6d8376c14760dbb04ed8c11a6eaf346906fd49d5e3e4a0de3062287b4410ca0979046987c8c712125578ff887c941bc61fff040e82eb41b5a297106444995e3eb60cdb0bad87aec1c762b869e2bc9e443e492c578ff887c941bc60c13063685d4c149208649fcbc20043e3a23bb188b8945c5d2e0b19068c82f7410d209e3064d8266c126608b30719834ac5f592e978ff887c941bc61fff04858342c1616170b049982ccc3e6608b305cd82dac1b9616eb04cd8278c3dc60a23060982d4c2ea60d1d04328292418d925178f8e85f741bba3004988bc7c747c3631e7068c8cf9c782e1ee91fd38297453321fca9e0bc20043e3a2b6705c0838cc19660933055987f2c193617eb0f8a87b8c75f20a5c99f3c7c741c560d2b0499822cc13d6099b19bc8297263cf1ff10f928378c3ffe090b058585c2c740a09330f99822cc68ea1f6b06e58266c2fc609e3128385e4c17260865068e8ed9e3d9209ec95b3c7c7452ce0b190b858e81411660cbd04cd87b8a52cf08010f8e85ea43d821ed5055e8297413d60deb049982ccc2e360c9b05158278c3dc60d55045183134590d3fa78400828042e42369893d3c7ffc754a09ad060a8e70415d53da78fad85b6c2eb625a78f5d824ec570d29a79d528ce844a4e1ffe9f53c7ffc172a1f6d052649a9e122216d89d53c7e6c554f171d1953ca89c163922a78fff827ac17d609330f99833ac3f3630a78b8e8bc9c16393f279993831b25e4f1ff106f187ffc11da0ced19884cc9e3fe20c490524821625a4f1ff10b6482c424a4f0c1512234e49e135226289493c9d64708d31278ff88378c3ffe319110944d89e17d62b290f998ebc2544f1ff106f18b9843ffd3c278f7683222584f08011da38991c5b8e2fc7176387dcc778e0cf297e3c200417361f9b1de3c24cc3e660e2b0b998ecd417012dc79a638bb1c1736) (ReplayFast.packedGroup 6 0x431104b29724495220e930b6982b4cc5220b4d0738831c412e20d4106c487ae41af20b7906e0822348e414a9185f18314c14a60d8cb148c2f8c2da60ad30466572461802089d05f183254152a0add06a0839c4fe221eb905bc8328c191a0e930b6985d32fe230b63110757c461802089d0fea83254152a0add06a082ef4137a0e711a9287d343d720c8d05bc50c467f767510be88ca9246dc217f1155991442ea2317ff0bbf833d4fc2145118600822743eaa08d5056e8350415462bd0b088c328c14da0d8cbf08cdb8454923cd10bf88b54411760cbb055d881243eb60cdb0b6d83064198e097b0503824ec3e0e0ce5060082024113a1f910bc885f241b1209e10bf0835041ce20ca10fea8325415ba0d6904de85de4191a1f4cb3f0c2aec2db6374ebdf0c300412f609fb25f0c396418b20dc105b458f863eb60dc728905f78617c60aa7127889cda9bc30809041883624124a0ce50f8385b6c747169e1845d82aec3eb616db0bad87aec127675a0af70ca6a446fe33b8a770d848412160b0b049987ccc3ee6088b05c58352c17360dcb0f8c9f38285c30b3b3ad05f3863fe21f2506e2894043ed208650622890e4671178e18fff82734ae4168e1968787c7291c31f25153783914565d60e18f8e8378c7f9e09e30f718218c2f460a5d05118304c17361f9b042d824cc3e660ab3073985cccee417d618400830043fe208090bad87aec1a820d89041085d2417022b9906445c5863ef61edb0b5d85fc282c309f5057b5f9863e3a1fff1b139a2847752171d058e8df6412660e2b14935a986763238f4a530c5e8c3dc57261860082d542eaa080d06a0828c4131a0e8d05368268aa8c317e33830833b46a2178618b9183742b0c308b93430cb35c5201486187118f03ae0c31fff06d68388c4c220d1cbfd0c7c741bc60e330b99832cc12661f3305598326c3f3617eb04f187b8c1a460e2319e750e861a460a5cbed0cdb2415695da193c798482db430e4b059982a6aeb430af51823556863ffe171d058e836b4175a3c0eb4d0c33cc2dd61f9b2790546863ffe171d058e82bb4ed415ea184fa8ae1add4309f511a78ad3aed4316ed1c2855a862fc23c30b350c2f8c198e0aa719f883a4ad543090b0585824cc3e661f7305cd85bac624d5ca185918248c46fd4ca18fff85eb4c94154a185768334ac9430b0304918214af1435a2106db56286b4420a4eb450c38cc2e6609330f99833ac19e61f9b189357c862d8a3d50b790cb92418b14f21985387ffaee4316f32b90c7dc4a64208f0a390c24c416917b2186708abc2b64308631ab45ac8615d208e905125cc86157623f0a990c20043fe22e871a8383222ba430d4904a483a329a430dc70be38209c3eb616db06ed822ec1b7609db11f85c48612e217f8a890cf444113961218f8e8e61c1a3237c9065985ba4156617eb052e5988648f60e92a310c31641bc20b68ad10c2bd4779d6a219ce882d2a944308d506a05c8861896094b1558588867e020c00a110c300410120b610bb08364298431f9106f099702a8433da1068e5908610021f250f8e8378c148a0e79060987ea42f520a5d05c0833a42f0626a6a7e0c7c941a8a3c57059a839228f831fff3ae0829d4ab823e771a9c87ccc2dd609e325408c79c16325481068c5d7065e3209e2aae0d0104b58165c18fc885e442fc2089105489270618022e21040454706180208090bff8310414821761058b87c5c1d2e08b9067a8cd342f215ac1840087c943e3a0de30fff99a0413c60c9b054d83a6c13362f19049982ccc3e6608b3071987dcc1be6088b05c58212c2f560e6b048d82e6c10160e4b052d85bac2e160b8107108288418420921070c95504c8820d1d052e919048d0221b91555555063fe21fff040e87eb46ea228f6b4a0c28b41c6217f1065d82aec19b616db061d8281c12760d790fc887d14142146418f9287c743e320c69149889ddc4a0208a5059e82ae4459e0a79153787b4417ea094cb220c7c943e3a17ff064e82ea43e32293113bb8209410854041840087c941bc61fff050087d04118266813f408278c19360a9b074d8bc6412660b330f9982ecc11160b8b05cd87fac2dd61fdd069a8380c1a060d1d060987c643ea62d27041282b62fd031f1d052e8278c19d2099b1b1c83862cd032fb904f551a063e4a094505818214ad5032ab306bc52a0610020c9b04cd824cc11660e330b8582c641a32086914235520610021f1d06f187ffc19d208e9052e827ac17d617eb049987ccc15660cab0b8d8326c3e560cb304f1830d4170217a90f6083304114617ad06c9822d2fa0309a1129c57406ca022edeb680c7c943fb20a39061c8f93aca0308b92c809e4064dbe1fb6ac80d4404d2030c772480c3a446eae22b8a880cc9fc10121f1d1eff827dc145a74010499827ac14ba0ce9158f826a41cee0c85071885fc411760abb3e00c7d6c2db61ebb049d8e3bae8030de30bff87ffc1d1609ab06b5833ac18360c9b178f835d413c61ee305a985c7417260c6d160385c0c135233269effc7fc43e4a1f1d06f185ffc3ffe257f04f187b8c1c46237f0499826ac19d62f1f06ba82d4c2e3a0c131c2885e6c3f361fc50b6482ccc3e66178b05f58297419d20b3d0b6c48dfe3e3a0de304f582e6c679d257f8bff87ffc19360e9b049987ccc3ee60b9b06d585bac1aea2aa6993fc20042ffe1fff05d4880fc563e236f04748e80417021741046082d044d7e0d2304f18326c15360e9b049982ccc3e661f7305cd831ac1b5616eb0f86835d4654d26bf8f92827dc112a0a2d1b1f824cc1736233f04f182a6c1d360b330f998262c16d60dcb0b758dabc10ca0d5906cc48cfe1bc60be3051182c8c18260e7704a9838c41d26088304628a8e26c7f1f1d0bff87ffc1d1609ab06b5833ac19360d7504f185c74144616dd1f93480fe1bc61fff071985ccc12661f330f65835ac19d60c9b0fcd8278c3dc60a2306918304c58ae0b53068e4bb7e117232df136fc2a0c10222339052c4cb7e3e4a1fb7051c8b7ec3e660cf315308917c5f3e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92305918d9c418260a5d0b7682f145ad15629a31482bd4ef9146298f9287ffc3fa676d0b514c20b454414a298f9283214110a0e7706bb89b7ca0520a450fdb94ac413520c77044c94d441b321f5b0fb08b292e05364c905cd540a63e4a0a393c80500a63ffe0a753ae08d0c463825ca0bbe4c26d43e4a0ad523c4838d492020c77061c823f43e4a0e8f0b8291f04184672c930e491724f3920b233e2451726b39279c98642839dab3935ca104998326c4d1e088506bb587268e9266c90531835dc3e0a0e773b64c2c8c12464f48b364c3214b5920923073b56b26190a0e77059195322e5936b4923a4827dc145a7789073b82c8c12464f492a64d1324c99309331fa7513263e4a1f1d06f187ffc13d60b9b2ca8829741826173d0412823b44b714f498f8e8378c10c617a3174d51d263ffe09ad071199422d6931fff05fb830b4e49209f70691826b41c4645490f718e3d41b460c633fc4515263e4a1f1d06f187ffc19360e9b1537824cc3e6608a5044582e2c13d60b9b0b758297418260d1d067487d4c55563636b924dde241cee0b2324249f1263e3a1ee3064d8266c54de0933045987ee413d6170b12878386290930da32e50824cc1936268f3fc4c35dcbf1309710ffc8c12417e17789b4a09a6c41c627408a3c4c7c942dee6d01047e83a3c2e0a5d01074758e26101208bb055d87d6c2db61ebb049d895baab131ff10fff85eb478ae3f76acc4c3454121969898fff826b471e97189844e835ec1bf60b87062385f64146a3fef05de82062ad131f250f8e8378c3ffe4c51063187e8c14ba0c130bd6829148aa17c898f8e912241bc56c898bff968242e2d7489841699222a91309ad2e8459226549249b0a244c318c3f464150ac44c7fc43e3a0de30fb9830ac2f560e6b05cd8322417ea0c132bd885e8c4b7233c1072685cf41d620954a584cbc64eb8236a90f71833ac6f424950ae84c7ffc2e3a16eb0f9983a6cd4c1650986f19f824182659098fff85e8c11da0d1d2884c5bac3e664109874d87b8afc130b9b0fcd824cc3e660c9b1da7998263e3a0beb21d08d4e2b41308fd04cb5a8263ffe66b104ba95ac2a4131eef062f8a98284131f5b066d87aec19766870a604d41c4c2417409955985fc2a81317070f8387d6c2db61ebb055d9a1c290130be30f5d826ec2f761f5b066d8376c3df60bfb06d38316448f62e48a3f8c5ffc11fa175f3ef85afc6100e0e070b5c87fe2a7e317e104b68dfba87e354710f925f7c61d0a5df19b7092f42dbe30dc70be38209c3eb616db06ed828ec1b7609db2da8527c62ffe0b3f074296bc497a20dc70be38209c3eb616db06ed828ec1b7609db3f1856bc63fb278710bff87ffc2d7e16cd2db897ac43e660b0b249887c942ffe4971069c838e41b9e0b2f25e885f1c104e63d10b6d8376c3f5e0dbb04ed83414aee309a93068838643ed208eeadb8c31d496e16b71869c8373a96e349710bf882fc4180251710bc087c84101274710fad828ec2e764bd104c898f4412920d30a4b8c22ec3eb67470a8b8c3004101274710fad828ec117617f105f892f44178e17c704138336c2db60ddb0f9d836ec13b60d4130688270416e20dc904c85d1c61b8e4bd0aa38d0ec4108a09a918cc5e1c69a424bd0ac38c5ba414b968719b248202290e317510bf85c1c663921ffea838cbe84121560718bc88a6444f020bf0afd8cc3bc575d6fb1840082d0411821734abd8c7fc43e4a0de30fff87eb47f916bb18b7087b441c9173b1aa5087ffaa7631f25051c90ec63e4a0de3042290ac4135252b104bc85f1411320c1306c98e49ad3631745171c526c6180217f105f8828c41ce20d40bf58d18841cb15eb18fcd91cc2dd6308570f9c96882ed633c373b1855ac6d1426930b358c7ffc12ea0c152b9856ac61aa20b510b7852ac63ffe0e75161354ac64a621f24b158c37143df142b18f928341442ed5cb193eb83002d963080905f185d6c15b61f5b0b6d87bec2e0e0dbb057d8269c19ca0e2504928349415320d892b5083a4aee6331af211055cc6f6620dd4b398c5d041ba1473198c89a682f6630e2b12b88ed82d6630c2105c052cc61bc617ff07458292c18362629063c8364c2e054d318fff826b4182a27a706868c6446f42086ab498df404100149318bff822e42e721f4eb098c2a1c7b4e0986bf18c33d4608d5e31bb6882c3adc630ce531f085c1aec630c01040482d842ec2483105c8568c6c7a22900b518c31c493814a318ff88378c3ffe4f21176382c7411a63b66b618c301c140e1f5b066d85d6c3d760cbb11f8560c62ffe08b90bbf520c62ffe08b90f8b540c62ffe08b90f7f500c610e20bf8bfe8c20242f920bc90bc882fc46e62093ab3e8c23f42dbd47d186fa9a182f7a3084b06a5832e42df14bd1844e829f42efa0adcb1e8c300410120dc70be38209c3eb616db06ed822ec1b7609db05f885fc43fa20c3117b0547467d6e26b720e8c28ec12761f5b0b6d85d6ce64176d1847e83a3aada30ad115cc59b4679a267e111f85eb46d3c23b30ad68c3004112a37491aa482632a5a3097105aa87d3285a329013e68c371c3eb608bb0f785334611ca0cc2ba68ca4041b8e17c7041387d6c2db60ddb051d836ec13b65f50b068c2024110a38e8bfa8c2d0c77615f5186fa822e4608d4f51863a8c11aeea316f52ba8c3004112a3749251087f52b6a30d393ea85ad463e4a1fff06228b0daa6a30be306fd82a9ccc417d518fc885e441802080906f085f8479020d40a2a8c380c10a579518591831e2b2a317ab05fa8cf0292a31f1d06f185e8c10c6415186098288c14b95e51b070827ac17d617eb049987ccc15660e7335285694616aa38f0b528c33cc196678e0b928c300411ea0b5511788cf6416860a9925f0531463e3a3b2f06f15514618020a3b054385e443faa089116c852146113a0e7d17f454146112a1fd505438261c3eb616db12d353e4618460d8cbbc8c5f843f215791be888a9241802080905f18db8479a217f11510822ec19761f5b066d8201c1c0e0cc7043d8281c3e8e) (ReplayFast.packedGroup 6 0x5504a3c2c32542df97b85ab0298614a70a1f5b051d93082a70b0809044e85d6c3d7608fb06c496d44153217e1071d8336c10f609fb071394fc41cb2083d07415861618020809044e8ec042db60adb0fed82aec130e6221051d87d6c3d760d89041885f843de20e7106a082a543f821fd5071e8fe42a90b21cf07488d1a2890b0df514808371c2f8e082736f887d6c2db60ddb05ed820ec147608bb073d836ec13b647058fc89ffe43de20831051882842e60b1f25048587b2c19360e190432829143f72480505715541615220bed0bc8830a4788e0a3ab482c2bd41986276138c454416455e2a60b082c7c94dc0a0d8f058282b3adc0b1f250b828341418dd5605840483594198a3cd106c4568162ffe47f104ff5281611fa0afeb902c33ac15d616eb049982ccc3e6609eb05cd8296cad125c68b202c7c9418727ce0bc02c2e6c14b65688b402c28841b61480586f18238c3f460c633a6c8304afff30c010404822741ce20c7106a083624152a0a3104f087f041c7a0968b9fcc28c4131953f984048227417c6244935f88271418ca0e6504b283494124a0b633e7c937841d260d89056e8308c12da0c9506c657be617e208bb055d87d6c2db61ebb049d96d42f5f3234d045d56be69a422900b57cc23f41b2d4af9a5588fe5ae5f30c2d0516838fac5f316cd1fdd87cfaf9f31f250422826a4856222873910553e61a661733065982ccc3e660ab3044d87e6c2fd64c510731503e63ffe0dad2dbc57de6180208090bf887e441382094924e051de611fa0bfebdbcd77c493e15b79840087c743ffe1fcb0435833ac18b655a1068e8214c3f1a090d058685b043dba09350b8a565e6dbe22900b4bcc7c743ffe0a5d04b187ea43d9a0c7936d08278adcf37cb9049182c8cd4f209c505fc8381cd7b20906b53cc7c943e3a607905cd87e6c12661f33048587b2c17d60865052e87e143f720e190674831dc4c620e252a0483392c0f30de3060993ee418ee0b43329c53ee63e4a1f1d26dc8219470f61ecb04998222c171609eb052e833a42f060e19046c9b6e613521f18a6dcc7c943e3a0c450fdc986e41c32090b0499827acbdc21783052e586e63fe21f1d0fff833a411d20a5d06f582fac16661f33063982fcc1ab60cf305d8832243dda3c5306695f2e63fe21f2506f1971a415c61f33064d82a6c13360cf30fc58372c3f360b5b049982ccc11660e330425827ac3f660e4b0b8582ae4d272086505228311418260c8914d48334c1b066539063b9a384c8423f0905e8594e61c4a0bf904ec8ec241a0d69398f9282714114a0bf9053c8381c2ea22728af1cd8f64d87269010f92837143ed2623904328e1ec3d960e19049982ee49931623986dc87ee43df236d7070c5b0e63e4a5c69057187ccc19360cf3064587e2c1b961f9b04998352c1bea4901063b83714f9c242b10f8c5df6617c60e930b92891eca6a20bfb35ecc7d6c19b608bb04dd9a1c2c7b31ff10f928378c3ffe1fa306318238ce9b20c1304c98291499b21f330679827cc1b960e5b043294ac4138a0bc5063b973a4a6a20c890fad82e2410da3c57045d87bec160e0a030f62829643ec2487107245336689d21f1cba6cc7c7417361f9b049987ccc1d66090b052585ccc17d64ae9200c503663e4a0be3051c830e43f6e0c7706fa8ec04544216db055d9a1c43d7609bb0fad8336c3df60bfb3aac83a4c190632f0baacc5c9448f555598f928239414ca0d650642822141cee0d77292c828e418721fb7063b837d490127259051d838ec3eb60cdb29a8827ec19060c58b92cc8c04101152598f8e8378cc23208f537cc87e8c18c608e32e748304c17361f9b049987ccc12160beb052e87ea492020e190fb4831dadf331f250f8e9ec64db321f33058585d2c17d65c690591829742dd24901070c831dc177262b0b6ccc7fc43e4a0de30bff87ffc19e60c8b0fc58372c16361f9b05ad8304c2f8a08652158831143e320c890f768334cee320ae30591836e4e9324099309093b8412160a43049985ba499330d4b0f7c5d2663e3a0e330699832cc12660b3305598242c169617eb304ccedc414b94099a480831dc3ed27ce11b6b9fca2ee330c9b04998352cf9c26900bd8cc7fc43e4a1fff04c98248c148a5c690f99833cc1b960e5b043294ac4178a0c77064494d441686086d1e2b87d6c14063776b08cc7fc43e4a1fff24f4997a4a65240190f99833cc19160d8b06e58396cffd2099304918291410ca52b105e2831dc1912535104368f15c3eb60a030f7d831643f6e46810b7b85bd49451401985858e61affd31f2506f182f8c1b961f9b05ad8304c12a617c539d890ac41b061f830fdb831dc13b20dfb05fd87d6c19b61efb07539bc82cbd30de30fd18318c11c65ce92604527a63e3a0de32cb487e8c18c608e32e748304c17361f9b049987ccc1d66090b052582fac95d30a5d0fd48386415d208f91f8487e82b9d31f250f8e8264c148a60e90f99913a61616094b05f5829743f527951047c83862c1d31ff10f9287c743ffe0cf306458372c1cb60865295882f143ef20c77044c83224a6a2086d1e2b87d6c14061efb062c87edc8d02090304d4887c4966159698f9294ca41bea6c6904c98248c148a5c690f998322c1b160dcb072d928a4a56216f7063b93284e0e253510fdb8280c3eb61efb062c571a61d360ae2b634c7c741bc65fa9060982e6c3f3609330f998242c3d960c9b05f582b8c164658713f9457ea63e4a1f1d0fff82bb42f8a46a9057182c8cdb521f33058585d2c17d60a5d0b748386417721ef8b6d4c7fc410121f2506798372c16b6086521589cec4188a1fb706c187e0c19120c770ba48276490120d8906fd85f84794946a98ff8820243e4a0c9b074d824cc3e661f7312dc8372c1b061f83043290ac418ee0c450fdb827641912480906fd85d243eb60d89051d9de42fe5308010f928378c1c321f4105dc87ee417020865051085f1413f26a21060954ca63e4a1f1d06f187ffc1c660d330b99832cc12660b330f9982acc19360d5b0fcd85fac15c6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cf5861a9b3d6df620b80a67ac7ffc159a0dcd14049e3d289eb73c52d7c5e3d62ffe6c3132ca93484cd2a6f750f7f940c42e7e0df529125bdd62ffe61750bbf960c41bea47758bc89a78411220a912fbc52dd61bc61fff04d69311454c21f73067985bcc12661f330559833ac6a72410933048216c1c3a0e2305a98e242c2eb17ff2f3a96be41a3d5e758bff9d9d4b5f216febb3ac5ffc8cea5af90fdf519d62ffe6a752d7c82dfad4eb5af9313a529d63ffe09ad178c9a982c4eb17ff0b8b85cdc1a1e0b5f2f2a87f641cca0b65249885ce41c720d3905978373cad2a1f250bff87ffc3fa61705289a826e4108a09a9215a83734167e748915248f34411760cbb0fad8336c1af60807070385f6c12f61f470b5c9ffe4dd6a2a610fb9824cc12160e190bb487da417f208eeb75ac3004113a17ff067a9091411de53f90bfc85ef415ba1fe9051e82a843fa942b58ff887c941bc617ff20ca9ecd4167e17231a9c87ccc19e60dcb0fcd90ac4a56208250fe2823bc18260c8904b88264c17120bf113609f782f66b17ff3a44822ec3eb60807070385ae472de793504778266c12e22449045985da42e160e18bc9ac5ffc4d1e1ee304778368ce24151358bff87ebcf52a6295045d832ec3eb60cdb04038381c198e0c87040087c742ffe0ad529aa98f5454c21f73067985bcc12661f3305598242c2e660beb16fd8d4e48212085b06118368cf91208ef04b8820142ed20e19075482ea43e821779052e82e043fa20d3d04108a5dac7ab089d0bff9475418ea68d5059f9c7541c6a47c1061182d543faa0a3d1c8482652e3ab09b5276a547562ffe66d5067a9a354167e70d5276acf7fc4afe0d2304f159b563e3a17ff386a87f7c3dea68d5059f9468419d616eb2884824cc3e66172b1a9c99824106a0e23059e822f468c168d587189f444be2170d58bff9d704d5422f1926228308c3dc60b3f06d1838c4eaaa0b790bbc87ae41d5208050bb483862a6ab17ff0fff83734167e0e313e88833d4be2175558f9285ffc16620971047787ae43ed20dc506bc9ef441d5209333f2ac242c1c315e55a42885ffc3e9e56950f9285ffc3ffe1f630fe985c14f8aa0dcd059f8a92479a27e30be2ac5ffcb0aa41950fd79ea54c52a08bb0fad87aecfc6158558bff94e54f52a6295045d87d6c3d764f512dca87bd43fbe5295262285d14167e0e312bc856e562ffe43e52da894a543fbd53958bff87ebc9c2a0cf53cca87e44bdf217e106f09ca52cb2b0a3b100890742f32b175b1df887d6c1ce20c71051d822ecbef141958f9287e94174a2a610bff88abcad2b787104ff59a56154e34d114d05ea562fe20bf10fe8830c4e52b0e71351854a5619ea5494b14ac5d6c77e21f5b0738831c411762da10bf8552563e3a089d0bff87ffca62a0b3f04d682d543faa0815051e82b741a7a6989064d82a6c12660b330bd5827ac18d63b91052e8348c121953158fff87fb4181a0e313a448a92479a25791065d907449ea208c50fa28336c3f2275c1061d87d1c138e0c23050882db45fa14e158f9285ffc3ffe09b9345296d94abca1fdf06e782114bbca1f4f051c826a4cfca0dcd059f87bd4112a613121f287f54e91208d506b282214b74a08ef0bc887e445322424505f082cbc192249c0b3f2c5ffc3dea43e525f282214c7c94be58bff82fc412e263e5baf2823ba87cb08bb1ed382aeabbcb0a850fba947429bcb4d2115a75d7969b4a5da0aaf2c7fc43e4a0de30fff837d4b5f224b7053282a14110a6f650f67835bc149e5ac50422828e413521edf06e685c8c6a721f33067985fcc19160d8b06e5823ac2dd61f9b215894ac494622ab70be2828bc11320c89060983664171209930fb08f29463f56f659b0a8a4041b8e08270fad8376c1476214eadb2c20043fe21f250bff87ffc3dfe17cf061f8211413ea74a50667828e4135246a530989a1942e7e0dcd0b919fe846a721f330679827cc2fe616cb06e5836ac11d616eb0fcd90ac494622ab706ba83224175a1ed135a88347412f208e105768392c17020b3335908342c1c316865844a87f5411aa54a506b28221415de42450f9796e942f221f9114c88324417c249c0add2c28ec1c76093b0fad8336c2db6175b0f5d821ec15765750a6d2c20044d1e278f064d82a6c1d360e19049982ccc3e660e2107198222c10960b9b04c58392c1b960b810ba090fc28d4b1fff05e692be4d2620e330699824cc16660c9b1b438278c4d1e54f90f715d296150a51d0aa52ca92479a241d12f505e2962e4638f928d05a2963e4a17ff071a9bf1418ea43250f7f85f3c108a73c50f92828e4135262250b9f9489414ca0885057790914a90a1f2ea192c7c94113a17ff301283064d0c20dcf0422828e413522cd705aa98894167e522505328221411de4245059783a442f220a3b049d87d6c2db6718904c385d0c46421fd4a912ca924cda162258ff887ffc1b9a172304d68d4e43e660cf304f985fcc1b9616eb0fcd9aec485622ab7064458096d0c217ff0fa797f1659ae4850b7e2dd314b38a53c535e288124b58a0e4f054296be2d78b17ff25e2c7bfce78b0afd066754f163ffe0dcd0b91826b46c4e2f190b7185c7419d60aeb049982cccf00959c58fff99b14ed8a4d212f6285cfc1b9a17233ae057b162ffe5af92762d21443e9d76c5854282214171d66c5860690b1440925ac5ad1091212d58b1f5b066d85d6c3d760e3b3ad050b162ffe1eff066782bbc150a7ad0ba62c7c94113a0be30bff83064988a75450be187f0c3dfe17cf0b9f828e4108a09a935a282bbc110a3b31045d87d6c198e52d0b5a2d09143e5e0df534f083a44e91217910532828ec3eb621cebaa2d1f443e4a17ff06e7833d4167e0a390422826a4a88a0b55212282cbc1d221791051d824ec3eb616db05c38311c130e0c27051a821d43faa174323c2509163e4a1f6906e28e1ec1c314c458fff83734a91154458bff823bc110a09711df882fc411760abb0fad85b6c5e9d4045b6f895e1414ca2a491e6890744b6a15785bdc299e1618e2) (ReplayFast.packedGroup 6 0x8ad06568385c146e0e7f0689824fc117e087d14808371c178e08270fad8336c1bb6174705638329c13b623d106a0823544f717ddd857e83004101269dd20ee82d842ec20e9706fa8cd341b2169dd860082024e3bb0d5105a885adc85a141dd8f928227417c670dd05e185f0c3f861f130f5f8333c2e7e765d0b828321410de4e1506fa93374b9bb16db049d9308299bb0c01056d8231c2d8e48dd06a0823541ce21f4ca46ec2a54e7f170dda3e885fbc3fde0df52aae5fd7618021fff0ff6835f452020dc705e38209c3eb60cdb06ed828ec3d8e0bfb04ed87e4416da2d4906a082a5413822bc8aaaeca4041b8e08270fad8376c13b60b552a285c576110a45f4a8aec32141c6217f0a0aec98542f0d7e5d84999cc12bcbb1f250422826a48489765d844e82f8c2ffe177121f685ff43ffa0c030bbf83974d8ba0abf2c189e7d2b8bb082d2cfa5b1763e4a1fff0f6693474863a0c75053a960c4d3c22269057e8330c2e9e17650b829efd454c24e9d069f828b42fe23b310ba8838c410620a310fb785ebc14c6268f20849c0a419360a9b0f99824cc166609f306458362c1b960e3307259f584a7621f5b04e7839ec3df67eb0a74ec20043fe21f1d06f187ffc135a5e0d3fd09f8248e92650925469642413c635391bdc8941c15361f33049982ccc13e616eb058d8396c1036080b063583474ab124681067687e4c126a0e0306449abb4121a0a5d3d9087b442f1a0b8106349f532863b5d1d3e8ec2bf42e9d5d1d8f9285c14f1594d1d8fff825d4ebea6d8d300e9a474d142661cb48ec7c941b4a0ba5153087dcc19e609330f998326c18b60beb357687b8acc3b1f2534d08daa456522f19215687ccc19d60aeb07528241414e61fab04b5824cc16660bf50b9582aac14b644ed061a9abb48bda0ce2b00ec20043ffe09ad060a9ecc4a7da36a93450833ac15d60933059985b542e560aab2a7654fb63e4a0ba53ec650fb63e4a7bad05d2832941d4a1705058282414d1d945ed840087fc43e3a56ed0510826c419920b81052682d04118208550f9a85b7414b956ed840083934129a3fe104909b3d2d5db5cad0f8e52bb61c622b4f040482f8c1b8e17c736d687d6c2db60ca314b4553b6172a09212e7a513b63e3a5b2136568fa9ad1db706d3e36975b492620c01040482bf4199e0d8f05c78a4041b8e17c7041387d6c2db60ddb051d822ec1b7609db306885f546c315d6d8bff87ffc3dfe1f4f2498909b4135a696d063a97f12d2db1f1d15949a2845e326d8d34d08daa43e660ceb057587eac14d6093305998256c14b60e7d110c829741a464cad0671509b62ffe3c68be36c5ffcc8da1eff0b5f87d3c185a47acb236dcf1415fa686cbc36c348cb311586d861693792d0db094f2436c30b4b5f1706d8fff82b343d9a17ff25e29deb415fa44f504a75deb62ffe16bf0fa791eb69a424850bdd6c5ffc3ffe7df52ed682b343d9a2dd10b5f87afc7f755dad856a9dab2db5b0c0104048371c2f8e08270fad85b6c1bb608bb0603836ec13b616f10438829c41b120d41053489a62ed5b17ff374694ab42d7e6aad2d56c31d4b0c16aada5ba838fce5f23fbaa956d4f34d15a78aca156caca45e3241ccae56c218cd95b0a5d2656c378c2f46495106098380ce0e178adbdfa8a9848fe968ad863a942b4f7ea2a60a856c7c942ffe5861059f828b46dc2204924289efd4b45a1fd905b2834e41c720dcf059791f041846652d0fd79db24108a562d0f71820945b9d652d844e838c42fe2287b065d87d6c19b6094704bd8281c3e8e080d0bbc826341c7a2350ab16c378ced92092338148304ab45b17ff33e68ecc42fe208ef0ba8838c410620a31053187ebc821270290f7187ccc19360a9b04f98322c1b160dcb049982ccc1c660e4b3eb094ec43eb667f506e759f3611760abb0fad85b6c2eb61ebb049d93d42a79b1fff04d69663418ea0a7522e682e6c12660c9b39c68dee28b9b5ecd1530967363ee60cf3049987ccc19360beb20e6c278c92a21ee2af66c20043fe21f250f8e8378c2ffe1fff35c6935346f720933071987dcc1036091b04f182a6c1d36099b059987ccc11661ef304058296c2dd6170b068e833b411da0c89060983514f6424fc123408be4417021ed10634829741caa086336a68373cdbe24ec53ea6c7c942ffe778cb6a6c22e4d2994d4d86f187ffc1c46738d060983a6c11da5420b4a6c20043fe21f250f8e8378c2ffe1fff1bdc824cc1c661f73040d8246c13c60a9b074d8266c16661f33045987bcc10160a5b0b7585c2c1a3a0ced04768322418260d453d9093f048d022f9105c087b4418d20a5d072a8218cf71a778d8f74838642d7a0c3907215ee36779e597904c75ae3617d6260125465ce361a460e2327a487b8a871b0e2333465f6363e4a718d0fff5b6361736085b049982acc19d616f315308daa2b31b1f250fff929d4e31b0e29153087dcc12660ceb064d91a32dd1b17ff0f7f87afcc11a73c4b346d29841825468d8fff826b413c64861070e52a363fe21f2506f187ffc13d60beb049987ccc19d60c9b0fcd8347419da08ed06448304c1a8a0e23207c85b8ac11b1ff10fff940c41bea7bf5153091fd4d3c2510d051685cfc8e9209ad3284978346a7217510f9985bac1cb60d1d2340833b42f9e0c890f68821bc2e8a373906039ab14140d510d8bf885d44bc1a520d0b9f578363fe21fff23a4826b4ca1235390f99827cc2dd60e5b068e93f045b01520d9d98838c410620a310577821bc14c6268f20849c0a419360a9b0f99824cc166609f306458362c1b960e3307259f584a7621f5b0be799fd6147665c0a3fac8a9c96117bf5867985bcc3e660ab305f58d4e48212085b24a85f7d62ffe0b8d2d7a997d43dfd75f58fff825d483e965f5a8189e7d28beb097105f85e7d6185a59f586fa996548ee949f58bff82cfc105a72f4b0fad9cc4100141f5af7a8a984fcc15ef58f8e87dcc19e609330f99838ac2e660beb149356bd6185a72f4b57ad00a4a2123430b97aca0249a426c3132ca99a54c2e9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab06358ee44f0da1ee304f18388c46fd4393860082274e6c60a05047282994150a0c85044295a4c3e5208a9065482aa43f2e1f7704078323c3f020e7705db94414ef9156938ff88227417c61fff2bb194c4c2f861fc30b8987c4c3d7e0aef0667821bc185a22af15309a2941d326e8305aa826b42e463539390291e8c3e660d1d0f688322c3f16176d064487c64169a16c9128085b1c3e5e16db1d8054c4efa261fef045f9a182fa2708010ff8820243e4a0be30fff830b4c02608ad055682d3c1b5e0b6f11578a98416aa5813049f826b4ff4217231a9c9c8148f461f33068e87b4413a217f306e587e6c19120b810b648f22418720e2f074885e443f6a2051051d5604e3e4a5c430bda82d0cb3c60e2eb009d078ce7c653e31530833cc2de61f33055982fac6a724109042d88abcf91208aeb9f1c7e3c8df953e3b741820243e4a0be30bc282a2412260caf053785fbcfeba1fcf2cf1c30e43ed247c113c78e5bc3f720e18a0f1c20043fe21f2506f187ffc135a5e633bb19fe84954668610657829bc2e463539390291e8c3e660d1d0f68827442fe60dcb0fcd8396c19120b810f7685b2418263c891164830e414061fcf074882d0cd20977638fc79a182aec70c0104048354416a216b70feb830b485a17363860082024eac60e4106a882d442d6e4d63bd7c85bc2eac71f2529318203c1cfe08bf06169528c127e61630b828f922c2c71fff04d69b98cbcc74aa315305b98e18027af938ae82fc42fe20b6f073885d448f4617232bd1836baa4c71fff22519d974113e1fef06169d28c135a72fd060087c942e0a4aa315309ebe4e2ba0bf10bf8829bc1ce2175123d185c8c195e57a386188df141a8147a3ad518326c15360933059985eac18d63b91058650e8e10021ff10f8e87ffcb5460c9b054d83a6c12660b330f99821cc10960d4b0bd5831ac2dd60cb91dc883474f0da0a5d0b748318c13f20cc9340256a8e3dc60c6334c452a8e1bc60cf30b7987ccc156641091a9c9982410b63e18ba51c5fbca9477af91be2926c289470c010f92822743e5208a9065482aa43eee0c8f0fc082fdc185a0afd05db85c14ac522a61067985bcc3e660ab305f5904246a72085b06d19f224ff116d2384169a1c29a470a853b2e5d48ebe420e92aa91c30042ffe0c41052082c5c3e2e0e9706fa947f2a24717ff0fff82b34179a17cd06e69f20c18ea0a1d2d1182c5cb3fa1f16ad11c5ffccf861eff0f9b82c3c163e175f043f85dfc167e16bf21f682d54140a1f65053283594190a2cd70fd790c94cf0a618529c287d6c14760a8732e082a543fa967c3844e82f8c117265c305ae85d742ffa1ffd06018224c19260b37072e82afc1a7e4f032e2e5970e18021f25044e9cb0cfa861f290454832a415521f970fbb8203c191e1f8105fb827dc920276fd063b85c14aab20c3920de5cb0e180208090f92822741bca0be50b6b837bc14be179f06cf87f5483fa0a8704c38361c2e0a1f5b0b6d87b6c3d76093b0b5d87e442f22515d38ae83a4415220eaf04b7830bc1b120c392f2e85f842d9d7d43b6a18c52483f96d43840487c9417c60c190b829910c115a0aad051b839fc127e08bf3d7c82d54a2ba715d06d782dbcb8861fb50bda838441d220d830717830e43ed20dc52f2e9660c74622880ae21c311c148e1f5b066d8236ca8a16443860082024e3ba08090f9282f8cdd060b850bc28227c151209130bf787fbcf5f2515d38ae832bcfeba0a6f0fe7830e43ed20dc52f2e9660c3e660cf3064587e2c1b961f9b0f8c99014fcba0d4aacc1c20042e660b0b200c9cc141c3209330fa09acc452616e83bb2e83214cd06468334be59a0e2e7e6860a341c227417c6448505e185f0c3f86086f266e97374d1497c83844e82f8c2ffe590305ae85d742ffa1ffd06018224c19260b17059b85dfc1cba0abf069f9d9743eca4f03847283594150a0c852381c37d419860927069382c9c2e4e1f5b066d85b6c1bb6175b0f5d85f6c1876097b3df082aec16764704ac81c7c943ffe67bd055282e942f4a2a61060e87dcc11e60cf3057985bcc12660b330f99822cc1566090b06558326c18b6178b05a585ccc17d60a8b04558216c8ffa17ff0f8b87cdc161e0b1f0baf821fc2d7e4cf5054283214110a1f4f0fd7823bcad1245fca3fec22e41bea59fd30fe8203c14be0e7f049f822fcf5f2515d38ae836bc16de568918a4917f63e3a557d2e34567f618020c41052083a5ca3fb334d3b18587f6a5fa41fdb97e9dbf49dfa6efd857e8313a9dfb6bc52b7e5dbf615fa0bb6ab7ed1bf415fa0c56a37ed0fb4150a0c8504a796b141c9d72fd857e87e3aa5fb080905f193df4170a1785046b87ddc1bde089f05448244c2fde1fef3d7c94574e2ba7f5d0657829bc3f9e56890fb48adc29efb0c010f8e82274cafa0de505f285e7c1b3e1fd506c387b6c2d76515d38ae83abc12de56890571955f616466098b2bec30041012497d07209c772d2fb1ebf3430525f6ccfa765d064282214d0c2086f057795a2415c60b231db88ab62ccfb0c01044e87ca411520ca9055487e0413ee447d263e99af41cee68e13480531f6190a0885073b900641aed447dac3e83214d0f9587db35e9a1f61cee080104da92404186a0c7737d882e0418420e210fac9b6e41c3167bd860087c94113a17ff395e87ca411520ca905548359c3f2e1f77040782c3c191e1f8105fb827dc15fa0bb70b82823d411725559206c906f6cd7a7ebd873b978e41aee09712fc48368cdcf166bd87189a504a2ba174535405aaf6e2c2083113485caf61802089d0bff978f41bca0be50bf285f9c2dae0def052f85d7c15be095d0bcf8367c3e4a08b906fa87f54150e0e8704c38361c3eb60cdb0b6d87b6c3d7608fb062382a9c12f609fb049d85aecd0e2179128ae9c574140a0d65054283abc12de0c4f0748830bc15320c392f2e85b3c45e27eb0af1ec5ffc987a1eff0f8b87cdc163e087f059f85afcecba0a050fb282a14190a1f4f0fd7833d4808a7544a61ec22e41802080905f19f7743e5a) (ReplayFast.packedGroup 6 0x76d0a1b5c5ffca2d66a6b04c282b9c2eae0b7704f78307c163e1f1f38b5925ae11fa0a9eb8b5de9ac3ffd516b8bff87ffc18c20c6704b385b9c17ce0a170f8b82a5cd5f27a6b8fb1969ae3d9a5122b535c5ffcb8d61737068f87efcf3961f632a15571ae3e4a1fff2cd587d8c2e0a1ecd2e6594eace0d60d2d062f936aae0d77bab26d58305c106e17f7040f829fcf4e54fab85618325c196e1f0f0b8f9448af7570de7066b823dc3dde0cdf3d3954eae10a208670bcb87d5c186e0ab73d39536aee0da0917049b8283c143e0dbf3d15566ae8ef24a05047e85b7c136e0d7f0fff98be4b5ea09beb755c20043fe217ff285583a04130208510b8487c2418ce0b970bab8335c106e09370b9b822dc196e64ab2a55c23f43d6d64ab8f9287d8c2e0a748b042b831d43e723bcea855c7c942ffe772b0fdf959cc2e0a0afd06a75dcae3e4a73cb063a97f2c3ec617052498950aca38276fd397e8c524aa561f570f778287c2e3e7672aa95da4ac2f2e08f70f878b3bc1b6d692ba715984ac825616b73915584ae15be5a2aa095d68ac15860c97046f90fb29c57089d05ae8245c166e0e5f3d15c23fca0655a2bb915930ac19be7672b915c3004101209412115c354416a20c57111785bc298574ccb057e9442aa85717ff0b7f85c5c3e2e1f37068782c3c1a3e0b1f05af85d7c10fe5032afe5defcc9d9679cb3b6891de4940a08fd0b6f826dc1afe0a9f2c305cf2eed967bf327659e72ceda25dcba3bc928149b9708fd0b6f826dc1afe0a9f3a685e72e2ffe16ff0f7f85c5c3e6e0b0f058f85d7c10fe177f2ef9827fa9d9717ff33f95db2e3e4a17ff0fb185c1495963f1106875ab2ed1961ef6a565c5ffce9965ccb3a4585bfc15fa08ceae65c5ffc16be4ccb857e8213ae99717ff068f82bf42f1d44cb8bff8343c11fa0a8eb465c20043e3a17ff0494834a416520a6704b385e5c16ee08f70bfb8283c1a1e1f0f068087c04133a6b8b06fb87c943ffe09ad0b8e833ac15d616eb0f75824cc16661f33055985eac17361fb305558286c136617cb1dc89992c140a17052c36836dacc971f2506f185dc4b7160c132a2582694b8967c4b070c82182f89709191f885712e3fe24d3114d387e24f0c1544bac25824641b6e0a852c365612e3e4a0de3194385e843fe21f250bff828e43e061fa104f1830549a621723065a85e24c3e95b8b87118278ad7176d8d2ec590e2ca7170de321c68278a87171f250b828fc42bb171f250f7b9c62c140a17050582824141b6e0a7704bb87ce495d9718b845c9e2843e4a0de304f187b8c1c3217a30531828e418720c1304bb85edc10ee092304428389414ee174519ac82bd4496e6cb131105d22e2ffe688b073382e5c161e650b3b7e5a22e2ffe770b0b8b87c5c2e6e1f37058f85d7c10fe650b37d95dc2ea3820afd22859d42c8616650b042885d5c19ae0837049b9d3428617086705738379c182e09173a685d42e192e0cb73285d7474b8e5450b862b85d3c169e0ccf0fc78313ce9a1510b8f9282814194a0ea50b8282c14120a0b67042b8315c2e9e0b4f0fc78313cd1d94a0b9480835f41b8e0bc70be38feec82ba1f5b066d85b6c14ca0d65044283214146a0e7b0f7d82a1c148e0afb04d39c9443faa2b09064c82a54fea157f3863193362cfe70d1f047e8327af7e717ff357c87c5ad7e717ff0b7f87bfca7e7177f04ff83a14bbe57df3871696812bbe7092d3dbc5b7ce17c617ff0fff87d8ca0664d233b2e87b349a3a1f4f053282214190a48b32e8e9efd411de1faf063a93a7414c62cd7059f90424e0520a2d0f998322c3f160dcb0f7187c641936093306a599014165e0e910bc8828ec3eb60aa738c4938cc3e860d9507498264cb2a16f73a3b98ff842f5a1fad13a7962228ee708010ff887c941bc61fff2c8483474ac5a0c13067685b8c148a2f9106448326c9f8256d1049985d441c6617ab0735827ac3de20b8105fa8ab6416620e5515085d9ce18ea6860ab39c23f412fd6673847e837fa8ce708fd067f5e9ce3e4a1fff0fe9971ca94e717ff0f7f85dfc3f5e0c85397a5f1ce11fa0d7eae39c7d8ca2464c738bff9548cb8661eff0f9b82c3c163e175f043f85dfc2d7e50332fd987d94ecb95fb3867a93ecadf674d230fa753ece2ffe5bb315309d974190a22af0fd756ece2ffe0b552fe287d3c3fe20de30bff87ffcecba08e505329a2cc167e09ad2551830b4190a08850fd7823bcd14a1723074c8d4e4e40a47a30f99834743da20c8b0fc587e6c19121f190b6487bb44a020c1305978264c1d223b010bc885b6c14760d470fad87fd4cd427188b459c7f34fe6548b38bff87ffc14ea6af5064287ebafe671f25044e82f8c2ffe58532e21938cc3eb60a3b05438289c174e54510bc887f5415b60891074882a44192a0a950b6d82cbc93820add32e085e1c134e0c390f5e8260c146a47c12d288308cea454e33844e85d6c3d760b873f18828d4127616db04c387f54192a0a95056e87af4e0655c33844e82f8c11727bd305ae85d742ffa1ffd04498324c166e6032b819c9eec1801503385029d972c0670df52019dd97411ca0cc3049385c9c3eb60ddb0bad87aec85c17bd3860087c94113a1fff22298379417ca1fe50b6b837bc14be179f3a6982e9454c21f73067985bcc12661f330559821ac19361fab05f58216c77225ad306cf826b4f0da36d93d69cc4641bc55ad3841687b8c13c6425306d19f2242e8e096f0fad825c4198e1f4cba69c2bd410121f250fff9054c1b3e09ad057e8313c2e0a4b753c29829d4185a1fd505438261c1b0e1f5b0b6d87b6c3d76093b0b5d85e443f22715d054883a4412de0d89061796a8c4f1e1f6905c485f84187216cf247083464bcba2d3721d15054e10121fcd0fea82a1c1d0e09870fad8336c2db61ebb0fa3824ec2f221f910548974841b1142538f718278c98a20c230757838c4131954538ba3908243e8d445386fa90e4af0a760530fff5614e1b8e08270fad8376c13b65450b029c26b4ff424aa31f188e8a451f20e7304b9824cc1666))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44c7a5519d66c15aa17ff27a39486cab421f330b5f8d4e4185a1723253953d1e2ffe09b512bf835d413560dab049987ccc1736699ab9a3c22e4d08e52472ea38357c8c8d5d47b8a39151c1bbe0bef040b8275c8fa145478bba9e01c3dce08d727cd8a402e28f089d05f185ff43ffa0893064982c5c166e0a130bef827d4bf75464786f79c91c133d5a47840483a2413ae72478bba9881aa48f0c01044e87ca411520d670fcb87ddc101e16f725c382a1413ea7f9b0b8c5a11e3ffe0e353e0d82b5414ea7a73063a9ae1ca3820afd25c385d3c189e1f8f062b82d3cd0c16b87a55193a72970f0c01044e87ca411520ca905548359c3f2e1f7704078243c96b56587844e82f8c2ffe1f5d046e82b0c178617c30fe18208c162617130f898325c1d2e16b70f878237c3efe1eff23bc87d8cf10e0ccf25519b21c1c6a503128435b21e3ffe0c3f3a859a82414ea4e9d3d395e21e3e720a8538439eeb4187d7087871a9421e2eea7f06b043c7d1c2d765ad0bf83d6c1c110a0c850577821bc4d1e423b056a826d44afd5b079c8790f94847609b51ee789adc7d6e0a3b0fad8331c15aa257f04f187b8c1a460e230b9193d2410de1ebf04049ea54dc0e0b79186485bc2dc0f0c010404830c43fa20af106a08362419aa6785041483332e40f1f250b829cf12c40f4c0704b385e5c11ee17f737b25301ef00e0ae505f382b5c10be6f64bc03c3004113a69fb05f285f942fce16d7052f9afeafff71fd5199c820243faa098706c385b6c3db6093b0b5d981c2d7f709b5056a87c94fbf663fb857e85c14189d7dfb857e8313c9cf61f2512bf9c16c13c60c2f0691830e47bfd69fb8f9294bec140a170504829ebec9df60e17051b967aa9df75b9b060082024445e5ab137505ebee2ece0c57308282d3c6e1e0b8ea97ddddec15aa290106e38209c3eb60ddb051d8276c844217ff04da895fc3dc609e307118348c46fe093304d5835d493360a372e585ddee10120be33abd87cb4195a0aad0709824fc112a0a2d14808371c3eb61f870ba387c9cfb41757ba8fe929eaaaf7290106be8371c3f8e08270fad87b6c1bb608bb054385d1c3e4e0b4704ed9e86a9cf717ff253d87d5c2eee1eef050f8347c2e3e47d0a53dc227417c617ff33dd8357416ba175d0bfe87ff4122e0b37050785dfc14264a050fb1901ec18ea09f53a4585f7a80f75fbb201985f7abf7730b70661825942eca08e51bcf59eee180208090bff976ec1c82094106a882d443e6e43bb8b5b9346afb7708fd04db576ee2ffe71bb07338379c2e2e0c97364487d8cd0c20c7504fa9c06ae37717ff211d87bfc1a1e0b0f0baf82cfca4761f63056a928ecd2760e35044a984c4c5761f4f295dc8d3c90a162bb8f9285c142ffe0a2d21f2945743faa1faf06ca982ec2d7e72f5270a83594e17708112dd287e42c1771f2506f185ffc3ffe42eb36758326c1d3609330f998212c2f560e6b04f587c6c17360dab05fa96bac1aea17e305228248c3eda5b21381d8293415726978b49dc7c942ffe1fdf29759e9cccfd65a3b27ad9b7cc190a0885051c87ebc11de09a93af2568ee2ffe0a850fa7528ee18ea1ef52ff5548ee2ffe623bbef9827fa8477643b226591de4cfa247d10747833f49bb5643bb41d824a411ee1f0f23e85a0ee136a77daa41ddbf6c3ffd703b93478298c193609330bd5839ac588d6fdb853a9d22a9fb70c852d185df6e15fa735b26ed82bd4f7b753db071a94bacd5b60ccf343054f6efbb60ccf37b28293afbb71f250b829a76cd5b54ddb8600822743e5208a9065482aa4191e4b5ab4edc3004113a0be337b282f0c3f86173f05168f73ca0a25cb10baa838ec1a820cdb0fa392372d5b7089d0fff9dd6c11ba0c3f0b9f9d42cf4e6097505c69efd4dd1a69e1051682214190a0aef04378298ce0524109288487ccc13e60e5b37b953d6e98b6725abbadda1841802089d0f94822a419520aa925adc7e04e435735b8600820243e4a089d06f282f94189e0d9f0b8282bd4a4b60a2d0fea82a1c1d0e09870fad8336c2db61ebb0fa3824ec3f221791074882a44185e0d89061c91f041a92094927c85c96e7c625e50a92dc2024133e0a2d0fea82a1cf8020986a62dc38cc2e660cb3049987ccc15660c9b0fcd85fac8399705b85a183a44bf6224ef16bb5fe6e10120b7b3e0085dea9f370dc7041387d6c1bb60a3b04ed972c2b7370c010bff8310414820b1736cd87c5a8737082d05429aaf42e316d9b874b9dcc42ecd759b867585bac12661f3305cd83a6cd3377ad333045266ea3360b1728fe5466e113a0be33b8d85ff43ffa0b372c189726cf9360d3f3e8e87c942e0a43e53a4482afc85d617af051694572f9371f65264d5726eb062749b264dc2394516d749b856a87c94e13617af058285c8cf14a257f04f15c26e3e4a0afd0ba785c14bc360abf21f2830b4f529771b8600820243e4a531b050285c1484564931210d894baa6370c0104049846c1aa20b51328d9346e17ae290105169f342ca374aa3290d87ccccc124109063182d5c110a4d62b08dc22e4dec9411b85aa87f343fa95e1baf58956843e660ceb074d824cc1736538abd0dc2254145a1fd528ae9c982e437562905db5486e3ffe16eb1d535086e18325eeabe0dc38d4e9162f1935509ab2ae837748b0f6b5506e2ffe08510bab820dc126e1737065b9ba82e03708010ff8832041112748b0ff357fae2ffe0d0f0fdf82dfcd1161fdeb3f5c5ffc1a1e087f05bf9d9743fbd4beb8f9287ffcbdd60b7704f78387c3e3e496b0fb187f4cf3d60bef38b59d22af3d717752cf5d47ac13b60ddb04138ad3aa3d72b4f06e387d6c14765cb0af75cc524b4416eeb86f187ffcab420ceb049982e6ca8c25aeb86f18304c2f4633c0b975ddc2c1bbd52eb85029bdaac5d76ea1041f50baed3421f33074d9b3ae3dc676c904f15d3ae3e726ea0aa75c5bd4dec964eb9fdd835946c2a290106e38209c3eb60ddb045d87eec150e09db3ba85bdae2ffe6eab056690dac12520e6705cb85ddc19ee1ff705878223ce2d6) (ReplayFast.packedGroup 6 0x8b304f58266ce81e21b105918248c2e060c131cbb898a2e81f1f2506f187ffca06e1fd3295885f1411320c131b7d898a2c01f1f250fff9ef5ca06e1fd306fa99eec3faa1ecd054383a1c130e0d870bcf87d6c19b616db0f6d82bf43d76097b04fd824ec2d760c4f0bc894574da46715d075782da41aca096f277b8f364adee0a390b6753bdea06e7bab04cf55bde10121f251e6c8a6442d9e0d8904d48211419224245061750bde3e4a0aa506d282e942f4a52090fb9823cc19e60df5049982ccc3e661fd504858326c16960beb06c387b6c2d76515d07579bbf43e4a1fff281b87f4c455e1ecd0bcf9c5749b6e096ebebbc7c943ffe7bd7281b87f4c9cf555778bff9ef5c10a20c6705cb85d5c19ae0837049b85cdc196e0dd7045c87c94a06e0a2d3d3b85c1415fa0856bd3bc7ffca06e5c770f6685f5c15fa64eb047a82d5494155c778f9287ffca06e1f630fe99e1dcb55a741abc3bd40dc3ec67fb6b43bdc1dc1c3e74d0b83bd81dc13de74d0b03bd7edc183e74d0bfdbc5bd4aaf55fb7a7db87c7ce9a14fb7badb822542dea0a2d1480830041b8e08270fad8376c14760a8704ed87e442f2237d70fea536deafe645fcbadbc23d4e16e78b7040487c9417c61fff3deb940dc3fa60a2d253d82a2412260bef2e3982e3452020c010fff87fb41b8e1fc704139614c3eb61edb06ed85d542e8e1ec705a38276c1a820b6d040688f42f16f1f250fff940dc3fa64f36b85bc7c943ffe50370fe982e9454c25b37279bc2b343d9a716b05f78277c9fb65ac4ad9bc7c943ffe50370fe99efd4455e5c7305f78c1ec135d6d37840482f8cf7ae0d2d0f96832b4182e0e17041b828dc2fee080f040f8217c14be0bbf0bdf829fc1cfe093f045c87c943ffe50370fb187f4c145a6c37063a85bd4e5d65a6b06ef5b0de52020c0106e38209cb0a61f5b06ed85d542e8e09db19e85c0de15ea7806a81bc5ffcf7ae49d70f7f87c5c3e6e0b0f058f821fc2efe623b059f5ef5e3ffe0c0d28eb82b341b9a16cd0bff9275c3dfe1f170f9b82c3c163e175f043f85dfc13fe16bf07429cbd293af76d13df99772aa3af1f250bff87ffcbeae1fd30fd29efcc89966c8927659b35c172e1f970fbb833dc3fee080f07078243c161e088f3d135b35e2ffe40d7326b919cc16fd64d7bc6b91de49b9578d78bff85cdc3e6e0b1f0baf87efc10fe6bf2a06bc5ffc940a177eafabc5ffce6ae09850b7387d5c2eee1eef040f8287c1a3e171f3a685cd5e2ffe455706968285c186e1ff7060f8317c1b7e1fbf063f9d3428aaf1f250bff9785c140a0ba53e2b87bfc3e2e17370f9b82c3c163e175f043f82dfc2efe74970fef9e72c3e4a17ff0b8287d3c92621f75295d5f15ed8ae720723bc5b15e3e4a0be33dcb82a4c182e0e17041b828dc101e0a5f05df85efc14fe7c733a4b87d8c2e0a0ddf05a787ce497d60c7531035ee5e11fa5f173ecb87bf41a2e0d37070f8257ce9a17d97ba4b9e65cf7e60aff054f85b7c136e7bc7051f5e65e3e4a170530cb8319c19ae76a70f6b5865e926272fd234b8318410ce0de7048b82d9cdd421fe6a34bd2a5cfa3a7c97055b9691a952f096705f382a5c102e09f532135f25e992e0cdf31758233a992f46472a4b5d25e1c6a52eaaa4bd625c109e6ea137b583a7ab12f6097063a97bacf83609f505275825efe2e6f6b2c505fc5e1c6a6206af8bc30043e4a089d0f94822a415520d670fcb87ddc1c1e0e8f3f0b85c14120a0bb706bb87ce4101209f50b8c82dec2ef61f5b0b6d87aec1c0e093b0bc88a6441b1217c920185f85eded616f6af0bc7fc43e4a17ff0fff9f69c14520e290bd29b05c112e08b70b7f832243ee60933064d8c0e4cce56c178bff9739cbc621ff10bff9279c3dfe17170f8b85cdc3e6e0b1f0baf821fc2efe09ff064483a143ee609330485833d4d3ce17ff071c924c41a720b2f06e7824b492e24bd10be38209cc7a216db06ed87ebc1b7609db2bb85a79e59ae4bd0a4f3c2bd4621e0c01045c93b9c14820e973b588365a9dcf7c73040482f8cc5ce0d8505c2837bc113e0a9f0742828ccdc6162e7b3e89f6ec8ef26860ae73c5ffce1ce1efd068b834dc1c1e0e1f04af82efc16fe48e78fbf9d342e1cf1ff10bff93d9c2e2e1737068782d7cf74d4f678ff896d9c12520e6705cb833dcf74d5b67add387fc4face7567057382ddc13de7ba6beb3c7fc4182e17f7042f9ee9aeacf1ff134b39859c192e1f0f046f9ee9ad2cf1ff1048b8283c1cbe7ba6b0b3c20043fe21f1d3133834a416520a6704b385e5c11ee0c89045c87dccb44209333f2a836dac4cf1ff136338318417ce7ba6b633d519c15ca7467856b9d342a8cf77a706f3948243ee60cf30b79824cc3e660ab3064d82fac10b609e33d698348c6db177a78ff882bd4b0c208673dd3d2a8c19115ba784288319c2eae0cd7041b824dc196e74d0bed3c20042ffe66a707408260410a20c6705cb85d5c19ae0837071b824dc2e6e08b7065b952ac3ec65aad3de39d06aed4f08570f9c9506acd4f17ff0fff9961ce14e0a97055b8223c3e3e0cdf053f823fc2dfe6673181c83a6c3e6616eb2d5685c74135a083f0bba9846ae14f08010bff9f49c1b02092905338259c2f2e0b77047b85fdc181e0a0f06879132c3ec65aad3e0d82bdc82c25ec6be93c5ffc944e7bf336449249c3e6e0b0f058f85d7c10fe0b7f29f95249e92d67c73047a9389c940a08fd3edd85b7cb0c14e27873387e5c19ee0e0f04879e89e1d1e0cfd045c9376a944f17ff0fb19a09c3dfa0d17069b8383c1c3e095f05df9d34416fd6427860082904162e69fb040b5a09e100217ff35e382a0418c20867073382b9c1bce0c17048b85c5cb55a701b3de3c22e4a9d55bc7ba7582d9ad78f08010f8e85ffcdd8e0ae50b7287b9413ca0be7056b833dc13de085f072f82d7cb55a6cc7377582e7c90da0c85055785c8c13c55ec7845c9881add8f17ff0fff9cd1c3e2e1f37058782c7c2ebe087f2263838d4f8360ad5053a9e9ccd70e6fb2b663c326c1d3609330f9987dcca435)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f250bff87ffca06e1fd326ef9c5ac3fbd7ebf8f9285ffc3ffe50370fb187f4cc11e4ddf056687b34a7be6cbf06b2832143f5e0cf530989c2ec9c296cbf8fff940dcc11e4ddf056687b34a7be72f4ac5fc7c943ffe50370fb187f4cc11e1f6533f58225416ea4ddf056694f7c905d673fbdeb9377c159a2048ad9fd28fcfa7e433f063382f9c152e523ea19fd64fc9a7d7d3f8bab827bc3e3e523ea69fdc4fcfc7e0e6705cb833dc111e503eac9fc2b0c196e08df3e1f5c4fe122e0937072f823fca07d7e3fb04794f7cf47e563f3a339f0faac7f608f29ef82adce9a17a3fb04794f7c10a274d0a51fd823ca7be655ea91fdf0fc162e0df52cfe5f0fea7be643f057387ddc183e089f2b77590fec11e53df281f8219c1cce0917064b9d342a07f53df3fef87fdcf0bd7fdfa9ef95f7cf7be0c7f23e7906baafbf53df061b91f3c87bd7bdfa9ef9e17cc11e53df06df9d342a7bf17ff369b821fa87bf17ff061b940bc3e6d6ddf8bff9577a9bbf17ff28ef9577e125209670bcb82ddc2fee0a0f068787c3cc51d51df8bff91b7c17ce0ad7067b827bc10be0e5f05af8237cc51d46df8bff9737c130a16e70fab85ddc103e62df850f8347c2e3e628eae6fc7c942ffe7bd7281b9357c2dfe1eff0b8b87c5c2e6e1f37058782c7c3f7e087f05bf85dfc167e575f0b828b1a2aebf6d1f153087c942ffe1fff3deb940dc3fa6608f3dfa88abc2d7e1faf0642927d29abf608f369b9257ccabf1efd068b834dc1c1e0e1f24735257edcbe0ac3054b82adc111e1f1f047f98a3adcbf5a5f050b830dc3fee0c1f06df831fcc51d5a5fac2f9ef5ca8be0ae70bab8235c3eee091f044f85fbc1172608f383b5517ee0be0c97065b9e17e8f9e5ceeac2fc202413120e97382fc30043e4a1fff281b87d8c3fa61771254f82814174a17053a4b9f67c18820c61063382c5c2ece08170f9c9c0dafb3f608f34cf9967c10ce09172de387f9acb3f608f2e7782144126e6eb0b4cfc30043e4a089d0fff9ef5ca06e1fd30f94822a419520aa9073382e5c3f2e090f04fb99dbcfc2d4a9f8f9287ffcda3e0a2907149d27c1cce0d6705cb91f3ae93f789f318f8214410ce47cebc4fc7fc4c11e0c61063382c5c191216f305598216cd63e771f04fa947f2ee3f1f250fff940dc3ec61fd326398205ad63f1f250fff940dc3fa659ccb18fd747c8f9e091731475747e126e628eb68fc5ffcaaee5e1f06308219c15ce0c17048b85c5c3e4a1fff3deb940dc3fa608b92edd5787e2ffe4aef3d0f8359c3eee080f2e7782c3af43f1f250bff87ffcf7ae50370fb187f4cc11e5eef0f8b87cdc163e087f0bbf82cfc15aa7d7705b287d94fdde1f4f051699fac1c6a089530478db845aa217ff35b887c94113a1fff281b87d8c3fa6608f074c928ec3faa0d9506de82b74187a65ef05c69cbd2cbdf1f250bff87ffcf7ae50370fe99823c2d7e652d305d87ebafddf0c193b7757bbeda6e51c12b77973baeddf49313ebb55bbef7ae608f046b8247c2fde08b92fdb52bbe17c617ff0b8987c4c1d2e1eff2e77c30043e4a089d0fff9ef5ca06e1fd30bb8906bc3e5208a9065482aa43f2e090f0647827dccede16f738b5822e494f5676f871a87c943ffe7bd7281b87f4c15aa0a2d0b7a82254117226df38dd87edc3d9a76fd05fb85c14aab2502935149514cff5e7ebd040087c9417c61fff281b87f4c13720e3128ae98444117663893bec83a4c3eb6174906389ff4418ee095307038e34417f20d7706e287da4848a52b11438836a43d960b81049982884f7a17faf8f9282f8c3ffe50370fe98b7ec3e660c8b06c58372c1c361f9b2887839dc1c62515d3088822ecc71277d9074987d6c2e920c713fe8831dc12a60e071c6882fe4a5620d76a0d7c227417c67bd728179a4bc178617c30fe18208c1626173f2597838d4a0620a2d0b7a8225415fa1f250fff940dc3fa6608f066785c14fe0e1ecd0f5f933742db60dbb063d9823c905e411b06b282a1c1d0e0d870fad8336c3db6175b06639821a965f1f250fff9ef5ca06e1f630fe99823ccc9e0c3f0fb282a14e2d6483b3a45831d4f7b5692f8f928227417c61fff3deb940dc3fa6628f0bfe87ff414260d3f2c18928bc2fbe716b047a9b0ba945f1fff281b828b42dea782f055f87b34d85f1f250fff940dc3ec61fd33047901eaf05f608f185b93344a949482fb0478b5448235502f859b822e43e4a1fff3deb940dc3fa6608f273d87b34aec547cf8600820243e4a7bd7304782a941b4a0ba50bd28a9843ee608f3067982bcc2de60933059987ccc11660ab30485832ac19360c5b0bc582d2c2e660beb0545822ac10b64acf07208354416a20b3721dd52b3ef7ae7ccf0b9f834fc13ee628ebe67c227417c61fff281b9823cc29e0d5d0bae85ff43ffa0c03072e960c4fa3a0c190516837d4969e1ecd055f9ad3c11ca0d6506428330c616e4702b5a7d823cb29d4b4f8f9287ffca06e1fd330479efd4455e0abf0bd783214c7a22d51334a99654a29d594fb514996549a42280928a7db0c4dee9614f844e82f8cb71e08dd05e185f0c3f86503129275993e3e4a1fff281b87d8c3fa6608f21f6830faa49f1fff281b9823c145a0df5202787b343d7e4cdd0b6d824ec4d6e1f250fff940dc3ec61fd327d5830fa809f1f250fff940dc3fa6608f11579efd410de1ebf06429e7d2b71f1f250fff940dc3fa6428f3147822e4145a0df522c788abcf7ea0e7706429128a8b1f1f250fff9ef5ca06e1f630fe987b34143a0c1d05fb99a3ced1e47fd0b7b5da3e112a0b553ffd59a3e3e4a1fff281b87f4c190a0885073b936dc1aed628fb0479d342851f4931060087c94113a1fff281b87f4ca11e1f29045482edc87360bf70f6696732a11f68773047c3004113a17ff3deb82b941bca0be5066e8379c2fce0cd70b6b823dc3dde0def062f8297c12be0d5f0baf8337c1082095d06cf9e43c145a42f6bc87c22e4921e0a2d30075243e3e4a63fb281b5443e3e4a0de30bff87ffca06e1fd304d48211485620b19048585c2c1266) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16e70fab85ddcc5bd6e7f8bff87ffcf7ae503726ef87b34dbbe5b3f0b7f87bfc2e2e1f170b9b87cdc161e0b1f05af87efc16fe177f059f85afcb37e673f0f9285ffc3ffe50370fe99823c9bbe0acd0f6694f7c2e0a79bf0552836942f4a2a610fb9823cc19e672f52539824cc16661f3304428242c19360b4b05f5936dc11dd79bfac5f9fafab37f) (ReplayFast.packedGroup 0 0x17ff29ef9b9fc130a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 52 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 52 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 52 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 116)) (b8 : f 8 = false) (b52 : f 52 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b80 : f 80 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 104, 136, 145, 153, 160, 193, 201, 207, 233] := by
    by_contra hno
    have : (pos 8 ||| pos 52 ||| pos 68 ||| neg 72 ||| neg 76 ||| pos 80 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 104 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 233).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h104, h136, h145, h153, h160, h193, h201, h207, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b52 b68 b72 b76 b80 b96 b100 b103 b116

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 4496351235)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783)))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177464438922)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)))))) (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)) (.fork (leaf 128104984289445) (.fork (leaf 128104984289417) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64325524299813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559217) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333810761)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 130305886871749)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130306960629957)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085556937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327135158341)) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)) (.fork (leaf 119311307530389) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144474900589715786290544798))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876711) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291503) (leaf 61029808201775))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 132507057856689) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 2039929)) (.fork (leaf 70926621122665) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775456473) (leaf 136905641238713)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 8523849851)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607285)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4227337) (.fork (leaf 4292877) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4227349) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4227409) (leaf 4260177)))) (.fork (.fork (leaf 4292945) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4473257) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4407775) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825761358)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14362042454))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d11438cd8c460e324110b55481c617fe3fb19ed88bec64fa237b18ee589ec63da63bb18b558aec613b233b185d788ec63d7e36d09ed8c27645b630bff1ad8c7ffc4b630d5f1cd8c267c5363088d18d8c5d34436309a51f58c7d845d6315ad1b58c2a544d631f3b1d58c31ac2eb52ab18fa485a226563174d1158c2694796315b51658c56b46963083b1258c7eac2e7538b18626856b251630bad1858c2ffc41631fff1f98c25f45e63177f1b98c257c4e631e031d98c22345663174d1998c35ec466324c10ad64f4c610022d318ed68d4c63c3a25318b548e4c612da293185808c4c62cba2131852e8f8c62e2209589718c25a4160136318ed6898c63dba3a318eee825b254631dad1918c76fc446316771e18cdb4458631edd1a18c7774486334110b554e0c61396283185e58c0c611a620318ae98ff4614162fd186058df463bb20a3893e8c76b477a316dd15e8c577412d933d185508310247a31ef11ee8c218c5ba309c51ae8c58144ba31e051ce8c302453a30ce318e8c224443a31e931f68c7e445da308990f2c4db467a2208629368c5eac2df53ad184f88ab463fd632d18b7d88b465c023cd18f9d8b34618d634d18ef58934615e238d18b788a3462b6230d185e885a2241a308011fa8c76b45ea316dd1ba8c57744ea30da11da8c5e8456a3096d19a8c2c0446a317cb1ea8c2f4c3ba52d518bad8d5462f56255186358e5463fd629518b7d8c5463e762e0090a8c2764196d3e5184488b9463f22365186a4899463fc23a518b5882c0254a31fe31928c7fb444a31efb1e28c31ac2d752c51844887e4268a308011228c7bc470a309d51428cd44460a30a511028c59447f230c9117c8c2c046f2317e1060449e4617620c409dc8c343457231fb110b04ce46100223918f788f64615c22d918b7087e426b23178512c8c588c18a5399184ce87fb25323089118c8c2c04432309651f48c5ac43c412e9186008da462cc2269186b08310275233fc1066a4aa4613b21f169948c250c1925229184ec85eda7923351116884b24610c634918fa9892462da638919c088a24611a630918f698824619863b109f88c7ca410312f1186718dc462ca627118f028271276230d2b1588c5aac66230ce31188c594c58213d1185298fd025a23171114884d44613aa25118f88829427223171105804a44617fe31118b79884462fe63e1184958dd825c2308011b08c76b44c2316d31d08c7dcc54231dcb1908c2c04442308191e08c2aa412d92c118b418328a6823096d1208c7b4c3b9538118fa98a0466442301184698804614a63fe186958228a5fc309d51bf0c31944fc325e11df0c7c4457c30a5119f0c345447c30b331ef0c7b4c13152de18b11856e26bc30b830b1c49786100239e18f788a78613aa31e18632887861a2a3ee18b458bb86131636e1846989b863da63ae18fa98ab86136632e1859988b8616023ce186048b3862fc216509a70c7b4c166524e184d287c5271c31db1067a4a38619e230e191b082bc241c308551fb0c94842e752f618bee87fa26ec33aa113b0c246476c30c5915b0c596466c30d85060148d8618023d6186608b5862ee23561862089586135a39619fd082eaa52c316fb18b0c7fec4e41216184d68f98615e22e618f9d8d98618d61dea9330c5b5474c324611530c343464c31db11130c26b478c308c91630c2cec68c317ab068d491865f42386185f28a1861ae230618f2d88186135a3fa18bd582cea5f4316d51bd0c23244f430be51dd0c5c6c57430c6b06ad4ce86121a23a184d68f68653422da1859d8d686178625a18bd58e6862df61fe294d0c26b4634336a10bd14868615e63ea18ef98ba8612320c589b50c7cec4d430c6b047d4ea863de22aa185998ca863b663ca09150c204418113ca186048b28610221f909a50c575414a124a184008e2863de228a18f388c2862ce220a186688fc862da22f21845889c026e430b21062049c8618a61fe29d90c26ec56430c411990c79ac2cd5232198608f48614222d218b9d8d4863caa25218fd585b6a72431ed30ed94a4862fb209389890c97041759212185d68f88617222e2186ae8d88616ba262186298e8862daa2a21842282642644308631110c7d4c784316d31610c234c68431ed31210c34ac704316ab1410c7c8c60431683067148086196216709fe0c27c45f8309db1be0c576c4f8317ab1de0c7eac57830b3b19e0c206c478330c10b444f7063fd62dc18bd58d706167634c092e0c327473830a9d06494a7063e420af098e0c78d42b6921c186008fb0612422ec18b9085b526d830c011360c5d845e813ac186008ab06172232c1846a88b0615aa3cc184508264259830cfd0ff64d3062e9a0cac9260c29ac117538c1846a8a306145a1fe29860c2f2441830acd0f564fd062ca60ce297a0c2584188137418f08829224e830ccd0ff14ed06103a096c95a0c3004668309f111a0c57847a831de1056a4b50613e235418fff89506128e394185b385a22528309f118a0c7cbc42830b471f20c7d9c2d112e4195208d906156e26418f8b8e9065b0216b69520c2eb4648309bd1120c7cf4788316571620c25bc3fd9344184008910617fe384185eb8a106103e0b009820c300440830b911fc0c33c45f0316f11bc0c29244f030bb11dc0c230411c12b8185ff8ce062fd223818ef48f6062cf21fdc96c0c2eb46b03173d12c0c28f43fd9398185ff8a6063ffe31818f6c8860613b23e818bbb8ba063e6e368184cc89a0615323a818f9487df255030cbb1940c5aec450317ab1e40c31ac59030b3b1a40c306c49031efb17004e206100228818f788c2062ffe2081856b8fc062d5e2f018af78dc062e7e270186048ec0616022b018ed98cc063da616d29180c5b0c12d93d0185d68b4062c7a3c009a80c79ec4a030d7b1c80c5eac52030a6b1880c7fac420316fb1f00c22ec5c0309f11b00c26b44c0315ad1d00c333454030acd1900c7f8c44031e2d0b444f0063e7a1fec9600c200468031ef11200c7d4c700309b31400c2c0460030c2f1000c2bbc1811) (ReplayFast.packedGroup 6 0x32b9840588ae63b963cb98f558b2e6138a34b993e8892e61b0a38b985428a2e62d6e30b98671882e63bb23f398f418bce62c723739851c89ce63ea23b398f0e8ace62d52333993cc88ce6107a3d3985808b4e62b5a35398b2e894e614ba39398b888a4e6129a31398b2c884e63e320d129f1cc20045c731ef11b1cc85644c730d851d1cc2a1454730985191cc3024447308111e1cccf64587316b71a1cc9f44487320d11c1cc772c507317cb181cc7b4c40730bd31feccea845fb31dd31becc5c444fb31f991decc2c0457b316a9054c4cf6610c623d98bff8f7663ffe2dd99fcc8d76645b225d986718e766195629d98b558c76611a621d98f698fb663f662ed985058db66159626d984058eb663f122ad98eec8cb666bc20d4c916cc300479b31e83166ccf56469b31f89126cc253471b315ad146cc2cec61b31f3b106cc9e647eb309a517acc5eac6eb30c6b13acc20c476b30bab15acc5d6c66b30c4111acc798415293d598fd98b56610e635598469895663da639598ff98a5663c1631598eec858e242b309c51f2cc5c2c5cb31f0b1b2cc234c4cb30ad31d2cc7d4c54b31df3192cc272c44b30cab1e2cc582c58b30c2b1a2cc9f4448b33d311c2cc5adc50b32599182cc7a0c40b31e391fccc7d445f33279912a44de661122095893ccc300477330b3b15ccc7cec673317ab11ccc31ac7b330bab16ccc77ac6b3338290b78496663b5a399984318a66617fe31998fff8866619c63e9985498ba667532369986cc89a66183a1f7c9d4cc200455330c01194cc7bc445330be11e4cc204459331fe11a4cc302449330b011c4cc5924513317c1184cc946441331fe31f8cc33345e330afd1b8cc56b44e330b3b1d8cc5cec563317ab198cc7eac46330bab1e8cc5b6c5a330c411a8cc76943ca9251984f88e4662df629198afd8c4662f5621198f358f86616762e19850d8a4a26c330acd0b44498663de23a1984318a8662fba32198f6e888663bba3c199b188b066139634198ae5890663b96381985e58a0662f96301984698806615a63fe98f698bfa62ba637e985e989fa612663be985b98afa63de633e9850588fa62e163de98b258b7a63f9635e98415897a6135639e985f98a7a63b6631e98b79887a62d563ee986058bba63ba636e99d7489ba6765233689d74c200455d308631974c2ffc45d31fff1e74c7d1c59d30a631a74c5a3c49d315f71c74c7df451d308051874c2ca441d316991fb4c27145ed30d991bb4c2e644ed31fe11db4cae0456d309a105804cda63de2236984318f5a617fe2d698bff8d5a63ffe25699a348e5a6180a296985028c5a6148a216984028f9a619c62e698f838d9a612ee266986048e9a612322a6984488c9a618b222698f2c8f1a62bd22c6984018d28268d30bff1234c7ffc70d309c51434caea460d31f7d1034c23f47f531e8317d4c2ca46f53394913d4ce0c477530a8506434aea6100233a98f7888ea64b523da985708b6a63dc235a984cc87c1a4b531ef11cd4c218c53533d2918d4c25dc43530a851f54c26145d530d851b54c77644d530c091d54c338c55531e831954c344c45530d890b1c4f2a618022ca985d68d2a62e4a24a98f928e2a6188e28a98f178c2a63fde20a98f0f8fca66e522fc89794c25bc6e5317151394cb54416b53b298f7c8aca613f209c49994cb504465316cd0ff14f4a63de22d2985948d4a62d32252986cc8e4a660520d189494c5a2462530acd0ad6484a62f563e2986358b8a6175636298bad898a618823a2985b08a8a63b4a0a949914c278444531de11e14c5d34585309a51a14c56b448533f61062a4e0a63cc2282985b083102605309851150480a6176e3fc98bee8327a5f930ab71be4c5f7412dd27c98fff8ef263d6e2bc98bee82c7a67931db711e4c5f74113d3dc98f9b8b7262fba092e9ae4c2ffc4b9335891ce4c2ffc5393258918e4c3004439309f11f64c2ffc5d931fff1b64cfe244d9309d91d64c5ebc559309bf1964c357c4593088d1e64c952459930b3b1a64c7cec499317ab1c64c31ac51930bab1864c7fac41931deb1fa4cba445e9316f11ba4c2bc44e9317d11da4c20c45693168919a4c26c4188123498b448f5263fc62d49850d8d5263cd615fa92a4c5d342b5939498f788a5263b5a314984318852617fe3e498fff8b926138a36498f1c8992670623a498b428a926150a32498f428892618123c49868c8b12619c6344986c4891261312384986898a12615323049860e823f24093168506044fe2617fe3d8897c4c25146f13174513c4c2c8c77132e8915c4ce6246713298911c4cb6246e113d8984ec85f5a5b130bff1ac4c2764183d258984ec87f1a73130a2f1b844a6264312370898c4cc1c46da121898f778fa2670e20ab69744c20046d131ef11344c7fc4751308091544c5804651309011144cdb4479130cab1644c5aac691308d31244c7b4c71130a331444c24cc61131dcb1044cce447e1327d11784cd8c414c137098f7889c2610c63b09849a8ac2640e233099e3888c26111a3d099d048b4262bf235098af8894263e6e39099b188a426139631098469884262e663e0985058b826147236098b1c89826115215d09d04ca8c454131fff1904c7b6444130ad91e04cc3c458130cab1a04c2aac481316ab1c04c234c50130ad31804c7b4c40130a0b1ff8c2fcc5fe316d31bf8c772c4fe327d11df8cd8c457e31eb719f8c2edc47e316b71ef8c24dc5be30d371af8c5d344be309a51cf8cf4c453e315ad18f8c78e443e30b3b1f78c5cec5de31f3b1b78c7d444de317ab1d78c7eac55e30c6b1978c776c45e3083b1e78c77ac59e3175b1a78c76d449e30cf11c78c5c5451e309750f1a4c3c63ffe20f19b688fdc618be2f718edb8ddc62bee27718b478edc62e9a2b718bee8cdc63dba23718eee8f5c66c622d7185948d5c62b5a2571844f8e5c6139629719c188c5c63e76217184d28f9c611a62e718fd48d9c618d6267185b98e9c63f962a718bad8c9c6570222718f5082a5278e30bff1638c2ebc68e31ebf1238c31dc70e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d358ba68b4d616523535962a894d63f5239358b2b8a4d6134a31358eda884d6152a3e358fa88b8d63d4236358f1c898d63bd23a358b058a8d615a61772991ac3004446b09f11e1ac3384586b09e11a1ac7784486b08871c1ac2ca4506b0ad9181ac2a1c406b2c551feacf0a42c8d2fd58f3d8df5612f627d586bd8ef566a022bd58bd58cf5618d623d585358f7565eaa092696eac2ffc6bab1fff12eac297c73ab095f14eac357c63ab175f10eac791c7dab0947176ac5cbc6dab1f5f136ac7b6475ab16f7156ac2ca465ab0ad9116ac223c79ab2c55166ac2c7c69ab2d55126ac79ec71ab097b146ac35ec61ab17ab106ac31ac7eab0a6b17aac5bec6eab08fb13aac22ec76ab1fa315aac5e8c66ab09ad11aac56b47aab179313f24b5567caa35558f9d8955618d63955847d8a5563f46315595e2885566caa1e029f2ac26b45cab29950ad64d9562e7626558f9d8e9563f562a5586358c95614f62255847d8f156782a1fa2962ac200468ab1dad122ac277470ab0bdd142ac318460ab096d102ac272c7f2b17cb17cac234c6f2b0bd313cac24cc772b0b7315cac7bcc672b1dd311cac77a47b2b086916cac2c046b2b1fe112cac7e44732b1799054c4a6561802319584f888656175a3e95988a8ba5618d63695860d89a562cf63a958f7d8aa563e9a32958ff188a56145a3c9584168b2562f2634958f16892563c0638958bd18a2562d12309585fe882561b3a3f158bbd8bc5619f63715857d89c5618923b1586b68ac562f563315853588c563cd63d158f2d8b4563eb635158bf5894562e2a391586788a456154217e4988ac23ec422b1fa31f0ac5e8c5c2b17131b0ac5e4c4c2b1fe31d0ac5bec542b17ab190ac31ec442b1e031e0ac2eb4582b099d05fe4d05617fe24158fff8e0563ff2281586028c056140a201584028ff9677ca2fe586af8df963db216f693f2c5c4c3fc53be58f788af963b5a33e5843188f9617fe3de597528b796674a35e596d289796774a39e59eb28a7963dfe31e58be3887963d7e3ee58bbf8bb9613fe36e5840789b96133e3ae584ee8ab9617ba32e584b688b963b963ce58f698b3963b6634e58b5589396181238e586718a3962c9230e58549883964a323f658ff18bd96199a37658afe89d962b5a3b658b9d8ad963f56336585fd88d963f060c929eb2ca2c45acb1ef11ab2c76b44acb08631cb2cfe9452cb1ed918b2c283c42cb0af71f32c57dc5ccb1f071b32c27744ccb0bdd1d32c25b454cb1dcb1932c7b4c44cb1db31e32c5aac58cb0c091a32c338c48cb16491c32c2a4c50cb25191832c7f8c40cb0afd0f014fe9612f62fa59a808de9618d627a5847d89892774b0bff15d2cf7142f5d33a585ff88e963f8e3da58f6c8221a5b4b0bff1ad2ca6944b4b17d71cd2c7afc754929a590d28c6963db20c9690d2cea947d4b1ed90afb4ba9617fe36a584df89a963db21df69d52c27c4554b33c51952c3424454b16491e52c9524594b1ef11a52c218c494b0bff1c52c2cec514b1f3b1852c22ec414b17ab1f92c31ac5e4b0a6b1b92c5bec4e4b08fb1d92c35ec564b26251992cd894464b17c71e92c5dfc5a4b09ff1a92c30244a4b1fa31c92c5ecc524b0bd31892c7aac424b0ce31f12c2a4c5c4b1f830ff14d896644a3c249312c2eb4744b17031512c7e8c3bfd322585d68889612fa1e029e12c7bc4584b08631a12c7b64484b160f1c12c7c1c504b1fa31812c3024404b17b31fe2c2f4c5f8b1eab1be2c338c4f8b0a931de2c7f8c578b0b130f014cf16718a23c596e28f7163db21f7696e2c30046b8b09f112e2c5d34738b15ad14e2c2cec638b1f3b10e2c9e647d8b17ab1762c31ac6d8b0bab1362c7fac758b1deb1562c5d6c658b16891162c7744798b0c411662c7984698b0c951262c2a8415e138c585ff8a3163dfe30c58bd7883162efe3f4584ff8bd16101e3745928c89d1655023b4598a28ad163fc6334594a288d16135a3d4597008b5162f2635458ff5895162f4639458bd585dea528b240504f84c5161802214584f88f916175a2e4586668d9162bfa26458ad68e91616762a458b9d8c9163e76224593cc8f1162f562c458fd58d11618d6244585d58e1163fd6284585fd8c1162eb620458b448fe1619262f858ee88de162f06278586208ee163fda2b858f308ce1615ca0c9491c2c7bc47b0b09f116c2c218c6b0b0bff12c2c7ffc730b0c7914c2cbe24630b35c910c2ce3e47d0b1eff1742c5f1c6d0b1fc71342c5f5c750b0baf1542c5ebc650b0c1f1142c7afc790b09bf1642c5dfc690b0d5f1242c31dc710b17dd1442c7774610b36311042c267c7e0b09cb1782c772c6e0b17cb1382c2634760b08d31582c7b4c660b0bd31182c7bcc7a0b0a0b1682c5c2c6a0b082b1282c26ac720b1db31482c5bcc620b16ab1082c774c7c0b3ff91702c30146c0b0a051302c3024740b0ce31502c5924640b0a931102c9464780b1fe31602c3334680b15ad1202c2cec700b27991402c5eac600b1feb1002c5f442d113ff984318bfe617fe37f98fff89fe6138a3bf9997c8afe611fa33f9840788fe64bf23df986718b7e61b0a35f9846c85e3a4bf30c011cfcc7a0c53f3394918fcc344c43f308a91f7cc25345df334411b7cc56b44df317c11d7cc2cec55f321290f9d4cbe617fe22f98fff8f3e616522cf99e948d3e6729224f98f4187df271f31fff147cc7b6461f30ad9107cc98647ef3087717bcc22dc6ef31eb713bcc76dc76f30bb715bcc59dc66f30ab711bcc5c1c7af31f1716bcc7cdc6af30b0712bcc24dc72f30d3714bcc201462f3088d10bcc7bc47cf30863173cceee46cf33e39133cc7bcc74f309f3153cc234c64f30ad3113cc272c78f30cab163cc7c2c68f327d1123cc271470f316b7143cc361460f30a85103cc26147f730ce317dcc30246f73081113dccfe6445b13bb984008aee63b5a33b9843188ee617fe3db984d98b6e62b6635b98ed9896e62f6639b984698a6e615a631b98f69886e617a63eb985058bae62e1636b98fe589ae613563ab985f98aae62da6) (ReplayFast.packedGroup 6 0x93317eec20cc6fbb1dd313eec2b6477bb0c4f15eec200467bb0c0111eec2e447bbb0c3116eec5d346bbb15ad12eec7cec73bb0c6b14eec2dac63bb1deb10eec5bc47dbb0cf1176ec24c46dbb0d21136ec238475bb0a41156ec2c0465bb1711116ec21a479bb1e21166ec205414a134dd8f788937617fe38dd8bee8a3766c6230dd8b3c883767b923f5d85238bd76133e375d84e589d762b963b5d8ee58ad76433a335d846988d7615a63d5d8f698b5763db2355d8499895762e16395d8b258a57617e6315d8ed9885762d563e5d857b8b9766da2365d856c899763e1e3a5d962e8a976130a325d86048897675423c5d84088ca7258bb1ef11a2ec218c48bb0bff1c2ec5ffc50bb1fff182ec271440bb1e051fcec58145f3b0ce31bcec30244f3b08911dcec7e44573b0a5119cec2264473b15d51ecec200c3cb12d9d8b248ea826b3b1fff12cec9f243ebd399d8eff8a6762fba0b9e98ceccf243f7d219d86308fa764a3a2e9d8bcf8da763ba6269d9b188ea7617a617ca954ec7e44653b0a9113da48a76593a09f09e4ec8a8413312c9d84228d2763f0a249d8ff18e2762d12289d86668c27617a23740904ec20047e3b1ef1178ec20446e3b1fe1138eca64418113b1d84008ac762e52331d84f488c7616023d1d8b888b47612ca351d9f488f2424a3b08011c8ec2e8456d1291d86008c47613e2211d8fff8f8763fb22e1d9e0e8d87612a2261d86a88e87616ce2a1d84468c87619e2221d9406877aa783b1fff160ec8e14683b322d120ec2234703b28b1140ec90b4603b0bff100ec7ffc7fdb27ed17f6c357c6fdb09d90f5b49fb617fe3bed91f68afb6183e33ed84ec82ada47db0bff1ef6cd7b45bdb25890b834d7b617fe25ed90568e7b67cda29ed8b718c7b63dc621ed86668fbb67f4a2eed95408dbb62b5a26ed859d8ebb62e762aed8f9d8cbb62f5622ed8fd58f3b618d62ced85d58d3b6113624ed8ef58e3b6133628ed847d8c3b67eda20ed9516827fa7edb0c0117b6c2eb46edb0bff13b6c5e8c76db1fa315b6c2c4c66db178311b6c7fb47adb08dd16b6c780c6adb0c7712b6cba4472db1e1914b6c5b6462db16f110b6c570417513e6d86008b9b6175a366d85ff899b67e5a3a6d8bd78a9b6137e326d863b889b613fe3c6d95408b1b65a5a346d86b6891b65d5a386d8bd58a1b61756306d8ff5881b615363fad8b7d8beb65d2237ad970089eb63fc63bad8f9d8aeb618d633ad866c88eb63bd63dad84cd8b6b611f635ad8578896b62f4639ad8fd18a6b62f8631ad8fce886b63c323ead865082ba25d5b09f11b56c27ac4d5b0b3b1d56c5dec555b09ad1956c5e8c455b17931e56c7f8c595b1efb1a56c9464495b0c6b1c56c7d24515b086b1856cba4415e120ad9fc487c5a7e5b2a2d1796cecb46e5b2b2d1396c2764116d3b2d84ec82eda565b3fa51996caa04465b2d2d1e96c33f43c052d2d85d68d4b63fda252d9a5a8e4b62f56292d8ff58c4b62df6212d97008f8b63fc62e2d8f9d8d8b63b86262d86358e8b611f617a29516c27643ced322d843c888b6111a3c2d8fff8b0b65162342d9c16890b6481a175e9c16c3004505b0bad1816c2ffc405b1fff1fe6cfb345f9b17251be6c7c944f9b1f871de6c311c579b1e2f19e6c2dbc479b09ef1ee6c307c5b9b1ed91ae6c33dc4b9b08051ce6c2ca4539b2f2918e6cb154439b0ad90b874fb36459a2ecd9a668db362df226cd86c38eb362f2e2acd86578cb36511a0a6e9166c7ffc799b0b2f1666cd0545ba934cd9a0a8933617fe38cd91268a336451a30cd84c388336170e3f4d8fcb8bd362f5e374d863789d362cde3b4d9dd28ad361652334d9aa688d361a5e3d4d962a8b53615b20d0e9aa6c95244a9b0bad1ca6c2cec529b1f3b18a6c9e64429b17ab1f26c31ac5c9b0cbb1b26c5d6c4c9b08fb1d26c7e8c549b17a31926c310c7519224d84f88f136175a2c4d85ff8d136189a244d85268e136118e284d85638c13619ae204d84df8fe362f7e2f8d843f8de365d4a278d8ad68ee3653422b8d85948ce361676238d8f9d8f6362f562d8d86358d6361976258d8bad8e63611f6298d8fd18c63615b2218d8f478fa3658aa2e8d864f8da361886268d93cc8ea363fda2a8d8fae8ca36136a17149146c2ffc791b240d1646c8034691b1fc71246c5f5c711b09ff1446caa045219308d84d6882362b5a3f0d8b168bc36145a370d866689c364a321fe29d86c310c3fd92b0d86008cc3613e2230d85668f43646422d0d8f2a8d4361882250d84248e436438216f09486c2eb4621b174d1086c56b47c1b0b3b1706c7cec6c1b17ab1306c31ac741b16fb1506c23ec641b1fa31106c5e8c781b0c431606c7fb4681b1dc31712490364c4a380d847d8a03618d6300d8f9d89522401b2fd51ffac7b645feb28751bfac789c4feb09271dfac78dc57eb1fbf19fac583c47eb2a811efac2ca45beb27751afac5d344beb15ad1cfac2cec53eb1f3b18fac5eac43eb0c6b1f7ac5bec5deb175b1b7ac7f8c4deb22f51d7ac5e7c55eb2c55197ac2b64189d22f585d68f3d65b8a2cf593cc8d3d63b8a24f58f168e3d63c0628f5867e8c3d652c220f58ff68fdd63eba2f75864a8ddd63cc2236093bac204c76eb0ccd15bac2bf466eb15ad11bac5cec7aeb17c516bac2b646aeb1fab12bac313c72eb0bfb14bacb15462eb0c9310bac5e7c7ceb0c83173ac9e646ceb1f51133ac78e474eb0a0b153ac782c64eb08d3113ac7b4c78eb1f53163ac26cc68eb0cab123ac57cc70eb0a2b12cc4a1d65b6a30758666881d615fa3fb58ad68bed62e7637b58be28ad924f6b0bff1ddac5ffc576b1fff19dac24cc476b164b1edac57542ca12db5991a8d6d6550225b590da8e6d618d629b5860d8c6d63e76248090dac5d6c7d6b0bdb175ac30ec6d6b08fb135ac7e8c756b17a3155ac320c656b24b5115ac7f8c796b16fb165ac5eac696b0b3b12a4492d6175a38b585e18a2d62f8630b58ee1882d63c063f358f1a8bcd615b23735867e89cd63fda3b3584838acd6192e33358b4b88cd6132e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d392098e34e3d4216f09469c2eb461a71fff1069cb54c7ea72d5517a9c7d7c6ea7241313a9c7a8476a70a9515a9cf54c66a71e0311a9c367417f93d538f898780a5aa71fff1aa9c59e44aa708791ca9c2ee452a71f5f18a9c253c42a709cf1f29cf14c5ca717a31b29c7e8c4ca717c311294e94e2cf232529529c5d6c4f25325396aa87d7a44a708430ff14f14e18022c538bbd8d14e15f624538bd58e14e3cd6285385d58c14e2fd62053997e8fe4e18822f9385b08de4e3fa216f093c9c30047727086b15c9c77ac672732fd11c9c31047b270b6116c9c2a546b271dc10b784964e5926399385c38a64e3f2e31938f178864e501a2e629f49c7e543c052e9386008da4e1976269384dd8ea4e2f562a938f358ca4e13d6229385ad8f24e2cd62a629649c3004692709f11249cc8a471c538938bd18a24e3f46309385218824e10461fec9f89c76b45e2708191b89c7fa44e271f291d89c31a412d92b1384008cc4e2da623138fb98f44e3b962d1397718d44e6c622513840c8e44e3fd229138b948d04a622708011089c26cc7c271db31709ccb8c6c2721231309c234c74271ed31509c7b74642717291109c2dcc782716d31609c7fa468271e6905804904e402638138f698a04e3b6630139c918ef8a40271f731ff1c772c5fc72ee31bf1cd8c44fc70c690ff44ef8e16662be38ed98cf8e129623e39b818f78e11222de385998d78e2fe625e384458e78e129629e38b558c78e754221e39b688fb8e130a2c5c9771c76b46dc71f731371c772c75c736311571cfc4412d932e38ed688b8e3b663ce390918b38e3da634e38f948938e3b96096c9c71c300451c70bad1871c9d8c41c717251fb1c7c945ec709ef1bb1c7fbc6e51276385d68ed8e17fe2b6392b18cd8e2bda23638bbf8f58e644a2d6397318d58e18d6097a92b1c27c472c7326314b1cb98c62c70c6b10b1c7cec7cc738b114da4b98e1802366384358998e3bd63a638bad8a98e65fa26289931c300444c70bad1e31c2ffc58c71fc91a31c58a448c71e291c31c24a450c709071831c2c9c40c717971fd1c315c5f4708d71bd1c335c4f4715d71dd1c5f5c57470c3719d1c7a0447471eed1ed1c7b645b470c971ad1c5d644b4729b51cd1c31ac53471deb18d1c596c43470d5b1f51c5d6c5d4708fb1b51caa444d473c231d51c78dc554716791951cf28c454731fd0f4b4f28e100a2ca385948d28e644624a390918e28e724628a3948e8c28e103220a385b98fc8e3ee62f23856c8dc8e11a627238f698ec8e2d2e2b2386558cc8e1666232384458f48e12962d239b688d48e6e06252384c28271272471ef11491c2b24624716c906044848e13663e238ed98b88e11a636238f698988e16e63a238ee58a88e6c6208189911c7a84444709a5054a4f08e2f462c238fd18d08e3b8a24238be28e08e15b228238fa18c08e190620238b4b8ff0e53862fc38f508df0e4a3a27c38b788ef0e3ea62bc38fa88cf0e11a623c385058f70e73862dc384028d70e10f225c38594878e273872c030f4b4a70e3de231c399a18870e15923ec38b648bb0e3c8a36c385a289b0e118a3ac386048ab0e136632c38ed988b0e11a63cc38f698b30e16e634c385058930e101638c39ba18a30e3d2e30c384218830e72063f4384cb8bd0e3f5235029ba1c2ca44e870a391da1c77a456871fa90eec4cd0e5f062343948e8f50e100a2d43843c8d50e16522543840c8e50e16e629438bb98c50e3ee6214384698f90e15a62e438f698d90e136626438ff98e90e12162a438b058c90e1666224384a58f10e3c722c43851c8d10e6e0624438fa88e10e3bb2284384c28c10e19e220438fd48fe0e12620cb897c1c7a5c6f0709f113c1c77ac7707085b15c1c596c67070d5b11c1c5d6c7b0708fb16c1c34e46b07093912c1c5e8c7307084314c1c2f4463071f4310c1cb00c7d0739031741c265c6d070bb91341c2a1475071fa91541cd40c65071ed31141c2ccc79071db31641c252c690737031241c5924710716891441c946461071feb1041c7f8c7e0717ab1781c5e4c6b7937038f7889c0e17fe3b038bff8ac0e3ffe33039d5088c0e18123d0385488b40e10223db49a81c202c4a070b0b1e014e40e2f8629038f5c8c40e3fc621038ad8894627c070bb91701c2a146c071fa91301c7fa474070b731501c234c64071ff31101c242c780715d9045c4b00e3d423403928e8900e192a380385788a00e19a6300384e98800e12623ffd86ba8bff615a637fd8ae989ff62fca3bfd86858aff6181633fd984688ff62bb23dfd859d8b7f62f5635fd9d68897f6132e39fd85428a7f63f520ab898fec5f1443fb25491f7ec5cec5dfb1fab1b7ec7e6c4dfb0c31049c4ebf611a60b72957ece9743de132fd96628300245fb0c011e7ec27c459fb0b3b1a7ec7cec49fb27991c7ec5eac51fb0c6b187ec7f4441fb0bd11fbec2eac5efb1feb1bbec77ac4efb0c411dbec5a2456fb1e6119bec26c415e1237d84ec859da7afb0bff16becb6f46afb1fc712bec5f5c72fb17af14bec307c62fb1ebf10bec26fc7cfb177f173ec27fc6cfb1f4f133ec31dc74fb27d1153ec272c64fb1dcb113ec5f2c78fb08d3163ec7b4c68fb0bd3123ec24cc70fb1db3143ec774c60fb3451103ec577c7f7b308d17dec2cec6f7b1f3b13dec5eac777b0c6b15dec2eac677b1deb11decba447b7b0c310b784b6f613b225bc9adec2cec135925bd86008e6f6172229bd845b8c6f63e2e21bd85db8faf6156e2ebd859b8daf62f8a26bd86188eaf62e9a2abd8ad68caf6167622bd8b9d8f2f63e762cbd8bd58d2f63f5624bd86358e2f61b3628bd8eed8c2f63f3620bd841d8fcf616d62f3d8ef58dcf62de2273d86788ecf61a422b3d84708ccf62d82233d85608f4f63b6a2d3d849c8d4f63c6a253d8fd885f62727b1dad149ec2ffc627b16e9109ecc6747c7b359d171ecd3746c7b0ccf131ec5e7c747b09ff151ec789c647b09dd111ec2f74787b0c61161ec25b4687b09cb121ec572c707b17cb141ec234c607b0ad3101ec2f4c7fbb) (ReplayFast.packedGroup 6 0x295b8b7b8c56e47d6215b9af58f96e3ebe2e5b9c0d8d96e7136265b858f8e96e15b22a5b8ed68c96e3ffe225b84478f16e4f362c5b9c918d16e1366245b8ed98e16e11a6285b8f698c16e16e6205b8ee58fe6e7e262f9b84ee8de6e17ba096c93cdc7ffc77372c9b15cdc5eac673716fb11cdc7f8c7b371e0316cdcd9546b3709ad12cdc77347337082d14cdc28b46337085f10cdc7e7c7d370a91174dc31946d3709d5134dc294475370933154dc234c6537178b114dc212c7937169505aa4b26e18f6349b8bbd8926e442a1fa29c4dc8c6c513717ab184dc2cec4137177b1f8dc26b45e3715ad1b8dc5e8c4e3717931d8dc7f8c56371efb198dc31ac6229231b86008f46e175a2d1b8f2d8d46e1976251b8b7d8e46e3fda291b8ff18c46e3c06211b9b2a8f86e133a2e1b86ce8d86e135a261b8fd18e86e105a2a1b85168c86e19f6221b85358f06e3eb62c1b854a8d06e2e2a241b8b9085f927037301b140dcf54c2b59301b85d68806e16763feb8f9d8bfae2f5637eb863589fae19763beb847d8afae3fda33eb8bc187e8a47d71fff1ef5c7e845bd70c6114b54d7ae100225eb8f788e7ae10c629eb8fff8c7ae622621eb95898fbae72462eeb8f698dbae166626eb8bf98ebae11162aeb8b558cbae6da222eb856c8f3ae75562ceb84478d3ae2fba24eb98b58e3ae102628eb86718c3ae1b0a20eb84e28fdae2c0a2f6b86048ddae1122276b8fc88edae3fc22b6b844c8cdae1932236b862c8f5ae10322d6b84348d5ae16e6256b85808e5ae11a61f5294b5c8ccc163d316b8431885ae3ffe3e6b856c8b9ae3db2366b8447899ae2dee3a6b98898a9ae5626326b8f69889ae16663c6b85398b1ae1116346b8b55891ae7a56386b9b688a1ae3f3e306b9655881ae3de23fab84f88beae2df637ab8afd89eae2f563bab8f358aeae13d633ab859d88eae14363dab84d68b6ae2b5a35ab8ee6896ae2c5a39ab96a08a6ae3d1231ab8624886ae18123eab86788baae130a36ab844889aae12620d489d55c7ffc55570ad91955c7b644557088f1e55c904c2ded2cab8ff18d2ae152624ab85168e2ae19c628ab84d68c2ae3c0a20ab859d8fcae138a2f2b8bd58dcae130a272b846d8ecae13b62b2b9d508ccae3d2a232b868882b527a571ef11695c27546a570a511295c594472570c9111504a4ae11a6168a9895c2004425709cb1f15c772c5c5717cb1b15c234c4c571ed31d15c2f4c545708b31915c774c445716711e15c2c0458571fc11a15c34c47541242b8fff88f2a70570bad1415c7ffc60570c5d1015c35b47f97274b17e5c204c6f9730cb13e5c7b64779716f715e5c5d6467973dcb11e5c95cc6fd93dcb8fff8b72e6fda35cb8fff8972e2dd239cb9e658a72e3ebe31cb96798872e11f63ecb86358bb2e3e762f4a9b65c34ac4d971f2b1d65c234c559715d31965c272c459708f31f894f32e3ffe2ccb86388d32e466624cb858f8e32e4f9228cb86308822a61970d7b1065c29ac7e9708bb17a5c7d342b59374b9350825ea4e971fff1da5c31c4569709d919a5c8ccc46971eb71ea5cd7cc5a970b1f1aa5c7d644a970c611ca5c95cc52971f5f18a5cd6744297268b1f25cc92c5c971fe31b25c5bec4c9717ab1d25c31ec54971ed915d94c92e10c6224b8fff8f12e15262c4b8f018d12e15b2244b8f6c8e12e111e284b8b7b8c12e17fa204b97718fe2e65c62f8b853d8de2e3da6278b9c918ee2e3f562b8b84458ce2e2d56238b8b9d8f62e6da22d8b86718d62e135a258b8f028e62e145a298b84168c62e138a218b8fcf8fa2e10be2e8b84c28da2e13ea2fe09345c79ec75170d7b1545c5eac65170a6b1145c7fac791716fb1645c22ec69171fe31245c26b4711715ad1445c78b4611708cd16a04822e3ffe3f0b9bf28bc2e3de2370b843189c2e3ffe3b0b97718ac2e65c6330b8f6988c2e72463d0b85998b42e2fe6350b84458942e2d56390b9b688a42e19c6310b8f018842e3e263e0b84498b82e15b2360b8ad68982e111e3a0b859d8a82e2e76320b8f9d8882e1b0a3c0b8bd58b02e3f56340b86358902e138a380b91e88a02e3fd6300b8f0d8802e16d63ff38ef58bfce100a37f38b0289fce129e3bf39f018afce181233f384e788fce2c923df396a08b7ce17a230409af9c7b644be72cf31cf9c5dec53e71f7b18f9c23ec43e717ab1f79c7eac5de70c6b1b79c5bec4de70a7b1d79c7cec55e7097b1979c56b445e73bb31e79c7d343fc52cf38bd18d3ce3f4624f38ee18e3ce66e628f38f018c3ce3cf620f386bd8fdce2f562f7385358ddce2df62773845d8edce3fc62b738b89856b266e70b1311b9c7f8c7ae70bfd16b9c5bec6ae717ab063d495ce175a39738fff8a5ce2cf23173843c885ce17723e738faf8b9ce129e367384e7899ce3db23a7399d98a9ce1ada32738411889ce2f463c738bbd8b1ce3ef63473847d891ce2f5638738fd58a1ce18d630738b7d881ce14f63fb38f9d8bece12f637b38ad689ece6da63bb385718aece17fa1e0299d9c27c447670bad1ed9cbccc5b67177b1ad9c7dec4b6708fb1cd9c5eac53671fab18d9c31ac43671feb1f59c32ec5d6716fb1b59c7e6c4d671f3b1d59c25ec55671fed1959c26b4456715ad1e59c5f1459670a431a59cf54c49671fe31c59c78b451672d411859c780c41670c491f99c2e742e712f3385d68dcce2f4627338fd18ecce2f862b3384218ccce14862a509199c2ffc7a671fff1699c7f946a6725931299c317c72670a5f1499c797c6267095f1099c357c7c670b5f1719c791c6c6709471319c359c74671e571519c255c64670b2f1119c5cbc78670d6f1619c2dbc68672a531219c31ac70670c1b1419c7cec6067167b1019c25ec7fa71efb17e9c26b46fa715ad13e9c356477a709d915e9c2b6467a71ed911e9c7adc7ba7088f16e9c5bdc6ba728d312e9c7d6c73a70a6b14e9c2fac63a70cfb10e9ce94c5da53ed3852187fb25da726d31b69cf54c3fc526d384f88eb4e3ffe2ad38bc98cb4e3c5a22d38bd18f34e5a822cd38faf8d34e1892)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a97863587bea552f1679194bcdf9c452f39231e4bc76cc592f1ed31a4bc772c71cd249784618338a712f16fb144bc7bec612f17ab104bc31ac7e2f09eb178bc21ac4a2d371784fa89c5e4e0e3b1786328ac5e72463317868a88c5e525609b29e8bc5d0c3f692d178b3c8df9a6a2f16a505804945e1802391797488a45e2de2311785788845e10623e178bd8831025c2f0cab1b0bc5aac4c2f1eab1d0bc234c542f1ed3190bc2f4c442f09331e0bc5b4c582f17b31a284d05e3ed20cdc920bc5eac702f1fab140bc366c602f1f9b14904805e2c0a0c089ff3c2ccc5fcf1db31a284df9e3ffe27e78b748ef9e5f4e2be78b7a8cf9e760e23e78f6a8f79e146a2de78bea8d79e163e25e78fcf8e79e78ce29e791338c79e71ce21e78f698fb9e16662ee78ed98db9e7a5637e49373cdb4475cf09c51573c7ce42e4532e78ed688b9e3ffe3ce78bd68b39e14ca34e78b348939e4cce1ea89c73c200451cf1dad1873c5b4c41cf1f731fb3c262c5ecf1fe91bb3c20644ecf3d671db3c25b456cf2e1119b3c227446cf16210f0a4f59e10022d6785328d59e3cd225678f0a8e59e2e820b0094b3c200462cf1dad10b3c22a47ccf0ca91733c2c046ccf1e6904b64999e3c2a3a678eec8a99e3d4a3267859a858e244cf2f9b0ed64f19e13962c678ee58d19e2f96246784698e19e3da6286785e98c19e126620678ed98fe9e3ba6345097d3c7ffc6f4f33a713d3cff1c3ebd3ba7851a8ae9e2e1a3b0699d3c7ffc474f3d271ed3c969c5b4f0b1f1ad3c5af4704d25a78ed68e69e3ffe29a792138c69e3daa21a78bea8fa9e3f3e2ea79da38da9e3da626a785998ea9e3b662aa79a288ca9e3ea622a78ee98f29e11a62ca785e98d29e16e624a78b458e29e2f9628a7840c8c29e1a2a20a7858a8fc9e14ca2f27844e825b26e4f08011393c76b4764f0c691593c21a4664f096d1193c2aa416013d278ed68b49e3ffe3527856e8949e704e392785ee8a49e13ba312784b68849e13963e278ee58b89e2f96362784698989e3da63a2785e98a89e126632278ed98889e3ba63c279a288b09e3f3e34278bea8909e3e1a3b069c13c7ffc504f0b1f1813c28d4404f1e8d1fed4ff1e578e2fc7856e8df1e4f9227c7851a8ef1e2e1a3fda95e3c7bc4678f1fff11e3cb11c7b8f1ed516e3c28d46b8f17d512e3c2c7c738f1f9f14e3cdb6c638f224710e3ced1c7d8f1ed31763c2ccc6d8f1db31363c5aac758f3d471563c5944658f0a511163cd144798f36d11663c3244698f1f531263c328c718f0c091463c234c618f0a831063c7a0c7e8f17e117a3c59cc6e8f0b7313a3c7aa410313b4784c58ad1e1a2a3347853288d1e2cca2e109ea3c7bc45a8f08631aa3c2ccc4a8f1db31ca3c222c528f16ab18a3c5944428f0a511f23cdb445c8f0ce31b23c32444c8f08a31d23c364c548f0c091923c2e241389224786958f11e79b6172a9623c2234760d34478b0982662488f08631c23c22cc508f1eb31823c234c408f0bd31fc3c32ac5f0f08ab1bc3cdb447f7527878b7282352770f16691d9d4ae1e494233878b98859c2470f08b31ec3ceb2c2d652d87847987fa26b0f36d104514961e3b5a398786958a61e3e56318784698861e2ba63e8784e58ba1e11e62ae29b43c2634163d26878ed68ea1e10c62a8785b98ca1e11e6228784698f21e2ba62c8784e58d21e195624878f958e21e12da28879b688c21e19c6208785418328a7e0f1ed31783c328c6e0f16ab1b6849c1e13aa29da9d83c7ffc560f313b1983cdfec460f1f451e83c23145a0f3fdb1a83c27644a0f1eb71c83c59e4520f1f5f1883cabec420f17c91f03c32ec5c0f16bb1b03c5eac4c0f0c6b1d03c2cec540f0c1b1903c7bec440f09ad1e03c56b4580f1dcd1a03c976c480f1f9f1c03c2b64500f09d51803c223c400f0a911ffdcfd6c5ff70c65179d4dfee7fb627fb8fff8efee15ba2bfb8fe28cfee13b223fb8f5b8f7ee3eb22dfb9e7d8d7ee724625fb84d98e7ee3b6629fb84698c7ee3da621fb85b98fbee3b962efb856c8dbee3db226fb84478ebee7e2616f6957dc2eb465f70b3d117dc30f43fd93cfb8fff8b3ee6f7634fb8faf893ee3eb238fb85128c3ea51f717ab0ff54c3ee3ffe20fb856c8fdee3db22f7b84478ddee2dee277b9b6d8edee62262b7b95898cdee3f3e237b8f698f5ee14e62d7b8b558d5ee6da2257b90358e5ee6d96297b9e3d8c5ee135a217b859d8f9ee2f562e7b8b758d9ee11b6267b84ed8e9ee3d2a2a7b856a8c9ee7582227b86888b67278f70863163dc7ffc68f70a2d123dc7f3470f71fe3143dc217c60f70813103dc27d47f770ce317ddc330c114537bb85d689eee3ffe3bbb8f5e8aeee167a33bb861e88eee3d6e3dbb8ff68b6ee3eb235bb865d896ee2d7639bb8bd58a6ee18d631bb859d886ee18363ebb8f7d8baee607636bb84d689aee2b5a3abb8ee68aaee4bb632bb8fcf88aee15b23cbb84ea8b2ee111e34bb8548892ee14a238bb9fad8a2ee166630bb8532882ee2cca3f3b8f698b8425e77085f1b9dc30b44e77082d19944ecee1952096c959dc56b466770c93119dc5cec7a771fab05fd4b4ee175a353b85de894ee3fda393b85dd8a4ee2f560cba989dc7ffc42770b1f1f1dcff6c5c772d811b1dc32ec4c7716bb1d1dc5eac54770c6b191dc2cec44770c1b1e1dc7bec5877303b1a1dc26b4487715ad1c1dc7d345077288b0ff14c0ee2b92203b85e48b5027fb70a2517edc7f145eb537db8bd589f6e167615ac9dedc300457b7171519edc325447b716c11eedc798418812ddb9b688328a6bb70ae506204976e2c5a39db85168cca253b70c6518edc27d443b72fe11f6dc32445db70bcd1fad4db6e622626db91ad8ac4a75b717f5156dc7b443ce132db845988b6e15663cdb84698b36e3da634db8fa98936e136638db85998d14251b736d104e24c36e165220db8402878e27eb71fff134d4bd6e7056375b921589d6e7ab63b5b8f3d8ad6e1af6335b98658aa2a46b734e11e954f56e3ffe2d5b84ec8d56e3d6e255b8fac8e56e3db2) (ReplayFast.packedGroup 6 0x26ef8f698ebbe17a62aef84998cbbe2ce622ef85b98f3be2e162cef85a58d3be1a5624ef8ed98e3be2d5628ef8ee98c3be3fd220ef840c8fdbe72462f6f9b688ddbe19c6276f96378edbe11462b6f86c98cdbe1402236f84108f5be138a2d6f8f548d5be19321f9092b7c76b472df0ca314b7c34ac62df0b2b10b7c7cac7cdf08d31737c2b4c6cdf15d31337c272c74df174b1537c23cc64df096d1137c7cd478df089d040c4b1be1002346f9437891be1602386f86a0822d250df08011837c76b440df17411fd7c227456a12faf8ed68debe3ea627af84e58eebe6b5e096c95d7c5aec675f2a8111d7c31ac7b5f0c1b18474b6be122609c49ad7ca6bc100125af8ed68e6be143a30f694d7c7fa4635f081910d7c29a4464d3eaf8ed68babe1a5636af8f9589abe11a63aaf8ae98aabe139632af847988abe12da3caf9b188b33a595f08b31a57c5acc495f08d31c57c574c515f1f531857c272c415f08f31f97cd8c46d9d2f2f9b688dcbe11a60caa9397c25e42b713b2f8ff48acbe1032332f843488cbe2e520b009e97cb14418112d2f84d98d4be3b66252f8bd98e4be11a6292f8f698c4be17a6212f86958f8be3b962e2f8f558d8be4fa22dda9317c2a4479ad3a2f8ba682152545f2b131917c7b4c7541222f93e88f0be7a1e2c2f858a8d0be72ee2ab69217c34ac705f1f2b1417c234c605f15d31017c272c7f9f0d8b17e7c9f441a2937cf8506856da4f9f1fed1de7c33f4579f174d11674cf3e3fd223cf94b3820627b9f1e6916e7ce59c122935cf84598973e2d6639cf84698a73e2ba631cf8fa98873e13963ecf84798bb3e44ce36cf840c89b3e6e4e1fe89d67cee5c559f21771967c899c7a1d22cf85d282152799f096d1667c32a4103134cf86008933e142238cf8f2a8a33e3b820a489867c3004419f0bad1fa7c5c945e9f1f250b8a4dd3e72460a5093a7c899c71cd3b4f8f8b8ad3e1aae334f864b88d3e3c6e3d4f8fac89c3a5a9f3b971aa7c27544a9f2267181b4e53e2cf2343694a7c361c629f084710a7c331c7c9f0a271727c5c1c6c9f09271327c591c749f08871527c9c3c168d324f91338893e2cd21fe89e27cdd2c2f452c4f8ff18d13e2df6244f8bd58e13e16b6204e9427c31ac609f175b1027c26942e293f8f93b18595a5f1f1ef11bc7c218c4f1f1fff1dc7c21342d292b8f86008ce3e175a238f8b928f63e188e2d8f84b78d63e152a258f85ad8e63e2eb6298f8bd58c63e18d6218f8ff58fa3e611e29b49747c2a142d0d368f8ed689a3e10c63a8f90878aa3e3d06328f924b825b2451f09d9053b4f23e3e6e2c8f86308a3da691f17ab1247c7fac611d388f86308a23e131a089e9847c27c4411f15c91f87c2f242d112f0f853587d6a6e1f15a50b8a49c3e2cf23b0f98898875a561f1ed31987cdc1c1145230f8ba6856d27a1f09d51687cd65c6a1f0a65068a4943e2ffe390f90bb8a43e2c1a0c3e9887c5a341afd210f93e88f83e6da22e0f86c18d83e18f20ca29307c59e4741f0ba11507c26844fed320f84008883e13963c0f8be58b03e11a6340f85e98903e1166380f8ee98a03e2ce2300f845882c02401f0cb71ffbc31845fef098d0f374dfde131a0a4693fbc200477ef0b0115fbc7d4c67ef16d311fbc774c7bef08d316fbc7b4c6bef0bd312fbc5c2c73ef0d2b14fbc76cc63ef16ab10fbc5f2c7def3923177bc76b46def0863137bcd8c475ef36d1157bc25b465ef0ca3117bc228c79ef09c5167bc2a0c69ef0d930671493de131a38f786c685e7a51ef098d04974c3de3e3a0818907bc36341a2d3f778548896da5eef1dad1bbbc218c4eef09d51dbbcee5c56ef359719bbc2c5446ef39771ebbc340c5aef0b031abbc7c8c4aef327711234e5de3b5a2977979388f5a62ef0d8d0b1b485de3b5a3e7784ea8bcda5cef089d048a4d9de1166267791c38e9de11a62a7784e58899a64ef1ec5113bce48c78ef08a3163bc26cc68ef08d30695491de10d238778ff08a1de160230779600881de3ba63fb784698bede17a637b785b989ede2f963bb79b188fc4a576f1fe119dbc21a4160123b78f878f6de57ae0af696dbc5c342d6d35b7861685a224b6f34e105284e6de3b5a29b784998c6de166621b784698fade3da62eb784e58dade131626b784b68eade666e1614955bc76b4656f0a77115bc7c9c796f0b07165bcee5c696f3597125bc25b4716f30b7145bc34342b6d30b78ed6882de18ca3f37999b8e15a5e6f3b971b9bcd65c4e6f38571d9bc3194566f096d199bc58741a29233784168be5a7a6f09d5169bc5ffc6a6f0a91129bc2944726f0933149bc234c626f1df3109bc212c7c6f1ecb171bc79646c6f1755131bc7d54746f0985151bc31942f9932378630888de131a169e9e1bc7ab4586f162d0b444d0de48260a86921bc7964706f1ed30bf94a0de18620cf0981bc7b24406f0a791febce39c5faf1ed31bebc2ccc4faf1db31e954ef5e752e1fe295ebc59e4482533d78fd587dea47af16791eebc848c5baf38e71aebc20644baf39231cebc7b4c53af0b7318ebce5ac7fcd21d79c918db6a7daf0835176bc30046daf0a95136bc325475af1da51aed4ab5e18d632d7860d85a2245af15f51a2b4f35e12b22cd79ecb8294269af374b0fd14935e150a09c49c6bc269451af174d0eda4c35e18ca20d784fa8fd5e142a2f578ed68dd5e3ffe275786518ed5e59222b578b8e87a9266af080111abc7ffc7aaf2b8716abc79c46aaf167112abc2d0472af08b114abc7a9462af0b0110abce5ac19153e5785ac8b95e2eb209769b2bc27546f2d26578bac8e95e3db20a0e952bc2c0464af1fe106cc4895e14d63c57845d826b258af0bab17484d15e2f722020922bc945c187d38579acb8a15e13aa305786328585240af0a6b1fcbc22ec4a912f9785118a5826f2f371713cbc9f44772f1dcb15cbcf19c672f1ed311cbc76cc72453d9784998b65e11a61df29acbc5a2c4b2f098b1ccbc234c532f1ed318cbc7d4c432f09b31f4bce48c7fcd2e97853c8ca5a6d2f17a3134bc208c5e65)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f413a60c7e44a98308913260c3024898316053c60c2744b1830d993460c5d3c91830b7d3860c590ca18334d70f0158306180240c184f89fd063b5a5f4185d69bd0610c64f418bff9dd0610ca57418fae99d06ab02474186bf9ed061aa65b4185129ad063b8a4b418be29cd063f8a5341856c98d062f46434184c79f5062ef65d418fbd9b50611f64d418bd59d5063f565541863599506175645418ff59e5062df659418f0d9a50612f649418f019c50616fa5141857e985063fc6414194b09f90615265e41b4209b90616e64e418bb99d9063ee6564184699990615a646418f699e9063ea65a4184e59a90619564a4184f99c9067fce524184b69890619c642418b6f9f1063e525c418f029b10613ca4c418b969d1061b3254418620991062d12444185f09e1061462584184e682922d08308012420c76b4e08317ff2820db204c0831f292020c5ca4ff03096d2fc0c5f2cdf033b9727c0c2f4cef0316df2bc0c774ccf0316e523c0c2c04f7030c3f2dc0c21a496016b818ed692e06136673818ed994e0611a663818f6990e0616e67d818b45976063b966d8184b69360644ce7581973b82062ab031dad32c0c218c8b0317ff3cc0c7ffcb30317dd34c0c9c3c93032b1338c0c961ca30316df30c0c7b4c830316e53f40c5aacbd030c3f3740cdb449d0308a33b40c328cad030cc33340c9a1c8d030ce33d40c2064b50325af3540c5a0c950317293940c25b4a50309cb3140c234c85030c8b3e40c5a2cb9031ea5048a5b20610c64c81840c9d20644ce5481962a99206a0021dcaa240c5ffcf1030ad92c40c7b64d103098f2440c2fdce1035e011887542063ce260818b389020610027f018f7897c063b5a6f018b6893c0619a27701989595c061812670184b691c0644ce7b01869896c063e526b019ab58206296031fe93980c77a4a60322673180c272c860315cb3e80c772cba0317cb3680c234c9a030ad33a80c7b4caa030bd33280c24cc8a0308333c80c774c763959019ea882c02d20309b32480c76cce20308d32880c7b4cc2030b732080c772cfc0322671f895780645fe6e0199718e48a9c03086b3b00c5d6c77b556018431998066da2460186719e80615861722ad00c7b4cd4030b332500c76cc6e9d720193439480619ba62018bd487fa284030a533e00c2b0c11455c0184f89b0063b924c0184e485a22e80322670ff455006116664018b599100611a678018ae9960061396680184799200644ce2faeb800c7b6417ed50018f69980063c0a40018b558338a7fff0b0717ffc31846fed37ff991b87eda4fff1f5d10274effe2c861fa295ffca3ec2d1133ff8b7a8943a47ff1e551effc26d414912dff8ae68d33a6bff16f112ffc33c473ff0d2106204a7fe11a631ff8ae9887fe19563eff8f958d61a5dff0c411b7fc87044dff1f65044a4ebfe2eb23dc4957fc2c0465ff0d31060448bfe2fba3cff98898b3fe562634ff8f69893fe166638ff8af98a3fe2fe630ff8445883fe2d563f7f9b688bdfe3de2377f843189dfe6d963b7f84518adfe1946337f91e888dfe148a3d7f84c28b5fe1b0a357f8604895fe7542397f86718a5fe1022317f8fcc8d11a42ff08c106204f9fe17c62e7f8bf18d9fe644a267f98478e9fe51f61e7a953fc2eb464ff0bff113fc5c0c78ff1f03163fc7ebc68ff1dbf123fc7bfc70ff0b9f143fc289460ff1fc5103fc27647f7f0ad917dfc7b646f7f167713dfc213c777f0a0f15dfcaf5c677f1dff11dfc7a347b7f380d06d14b6fe17fe35bf8fff896fe717e39bf8fd78a6fe3b7e31bf8f7f886fe2ebe3ebf85cf8bafe2f9236bf84c689afe3f8a3abf84ec8aafe15b232bf8f6c88afe2cee3cbf84278b2fe141e34bf95eb89032497f2f0f1e294e2fe7e7e28bf8fd38c2fe1a5e20bf8be48ec7a7e7f3d3f179fc5e9c6e7f092f139fca3dc767f17c9158f4acfe132a0854999fc2c14467f0ccd19484f4fe18022d3f84f88d4fe17fe253f8fff8e4fe2f92293f9e2f8c4fe5bbe213f84a88f8fe1aa22e3f8f848d8fe16ce263f860b8e8fe12ce2a3f84c68c8fe3f8a223f84ec8f0fe19e22c3f84538d0fe13d6243f8ef58e0fe2fd6283f912f8c0fe2f56203f86358ff7e3cd62fdf858b8df7e2df627df8f9d8ef7e15f62bdf8bd18cf7e135a23df8ad68f77e2f26274096efc2ffc6bbf1fff12efcdb7c73bf0a5f14efc357c63bf094710efc255c7dbf0b6f176fcda1c760d36df91cf89b7e71be3adf84f78ab7e193e32df84c688b7e4ec63cdf847c8b37e15f234df85db8937e44be087e9c6fc2ffc51bf3d5f186fced7c41bf0c1f1fafc267c5ebf0c771bafc26344ebf08f913b14ed7e111a2b5f8fe28cd7e13b2235f964985ada7abf0bff16afc897c6abf24f712afcd40472bf2e5f14afc307c62bf09ff10afc267c7cbf0af913b14b97e3f8a365f96498997e12de3a5f8b2b8a97e2f3e325f90328acb244bf1679102f4f17e3ffe2c5f86638d17e3dce245f8f778e17e18be285f844f8c17e3f8a3d1e902fc2ffc7f3f339f17cfc305c6f3f0ad913cfc7b64773f1ea715cfc904c154d339f9ecf88e7e763e16469ecfc2ffc5b3f2d1f1acfc867c4b3f09bf1ccfcba94533f2bd718cfc2b643d1d219f86008fa7e175a2e9f85ff8da7e4e3e269f8beb8ea7e183e2a9f84cf8ca7e131a229f95408f27e536a2c9f86358d27e10d6249f8bad8e27e77b6289f9d148c27e1882209f8f308fc7e15ca2f1f854a8dc7e2b4a1fec938fccc7c763f098d158fc7f144665331f8f6c88c7e15b223b69e8fc26344ac52d1f85ff8d47e3ffe251f852f8e47e1abe291f84ab8c47e16de2d16908fc7f843d313e1f8f788b87e10c6361f8bff8987e3ffe3a1f85288a87e2ca2321f8bc48887e18123c1f85a68b07e12922dae9a0fc76b4483f3def1c0fc95bc503f36d1180fc294c403f0cab1ff7c5aac5fdf26871bf7c234c4fdf1ed31df7c206457df0b4b19f7c772c47df2f270f9a4f7be10022def8ed68d7be10c625ef84c18e7be170629ef8b418c7be12da21ef84e58fbbe3b962eef8be58dbbe11a6) (ReplayFast.packedGroup 6 0x174eaba8c2004cea31ef123a8c2ffcf6a317ff2da8c7ffcd6a31f5325a8c26cce6a309cb29a8c2c04c6a3372721a8c7f84faa31f912ea8c5944daa30a9126a8c5e64eaa308912aa8c5754caa30c0922a8c792cf2a316052ca8c2b4cd2a309f3054c525463b5a715185d694546cca2615184699054613967e5184b697946103a6e518ff693946197676518bd5959463cf61e02b328c2ffc8ca30b733d28c7f2cb4a31de93528c7fa494a31f290fee5c946175a5251867e98946f0a21feca128c2004f8a30d332e28c2cccd8a30ad32628c7b4ce8a309f32a28c7dccc8a30d992228caedc3bd1785185c68ba4ab0a308013428cfc4c90a31fe93828c5f2ca0a308692c80581462e420a94a028c5ffcff235391380057e4610026f9184d993e463b667791b5c095e4611a667918f6991e4616e67b918ee596e4644ce6b91970892e462c421fe8b9c8c35d417c95391858c91642c723093321c8c5c2cfb230bf32ec8c78acdb231dd3238853646772e759184ea9564644ce659197eb8ed1a8b2308013cc8c76b4b32317ff34c8d404493230d7f38c8db244a3231f2930c8c5ca48323096d3f48c272cbd2315cb3748c772c9d2317cb3b48cee5cad2308d33348c2b4c8d231ed33d48c2f4cb52309333548c5c2c95230bf33948c78aca5231db33148c774c852339233e48c2c04b9234ec138905b2462ffe4c91b1889d24610325491913399246139644918ae59e2463b9658918be59a246772e489184699c24615a650918f699824617a6409184999fc462e165f1185f99bc463c564f118ed99dc463ba657119c9199c46e242471184009ec463de25b11a7609ac4658aa4b1185809cc462c0a53118ff08f4bac6231dad2188c2eb4fa230b732e88c5dccda231f732688c234cea230ad32a88c7b4cca231f532288c26ccf2231df32c88c272cd223162b2488c5f4ce2230b332888c222cc22339232088c25b4fc233d2b2f08c2074dc231fed2708c32ecec2317ab2b08c7c6ccc23179b3d08518463fc26820bd08c2004b4231ef13508c5ffc942317c53908c7f14a4230ad93108c263c84234ec13e08c2c04b8230a413608c7f84982316a53a08c7d04a8231da93208c7e4488231f513c08c2244b0230c093408c27449023174f3808c590c2e7150118bff98046bc027120a008c2004ffc31ef12ff0c76b4dfc3086327f0c5ffcefc30c5d2bf0df584cfc30add23f0c30f4f7c30a3d2df0c35fcd7c30a9f25f0dad84e7c3392329f0d6d84c7c32b1321f0c961cfbc35e012ef0c7b4cdbc30a7326f0c5bccebc315f32af0c222ccbc316ab22f0c3464f3c336d12cf0c228cd3c30ca324f0dd384e3c3081928f0c2dccc3c30cf320f0c9a1cfdc308d32f70c2f4cddc309932770c364cedc31f532b70c272ccdc30b8b2370c2714f5c3096d2d70c5814d5c3091d2570c5c74e5c30c092970c7a64c5c3211f2170c2454f9c30b152e70c5e44d9c30b012670c28841a9174e18400953863b5a64e18fff913863e5278e18b949638612da68e184e5923862f9670e184699438617a660e185b99038619167f618b4597d863ba66f618ff493d86160277618b1095d86122a67618f5291d861a6a7b618b9a8d07ab6c317ff38005ad863b5a4b618ed99cd8642465361969798d863da643618f8e8938afac317ff2eb0dd484dac31fe526b0dc004eac317ff2ab0d4284cac3712122b0c5ffcf2c32bd72cb0c35fcd2c30d5324b0c3234e2c31dad28b0c2ffcc2c345a120b0d1984fcc31f292f30c25b4dcc309cb2730c234cecc30b732b30c7f2cccc31fdd0ff45198610027a6184319698617fe6a618bff929863ffe7261ad50949863bd2626185b9909862ee67c618fb99718611a66c618569931863da674618fa9951863fa664618ef9911863fe678618655961862c1668618599921861116706184a5941866e06606184c29018611227fa1962e97e863f226fa1852893e8612b277a18ba295e863fc267a18aea91e861aaa7ba1840196e8616026ba18f1092e8619c673a1855894e86182663a185e790e863bb27da1851c9768610466da185bc936862e9e75a18bd19568619f665a18512892fa8b430c013cd0c5ffcb34317a934d0c7ea493430bcf38d0c208ca3430b7930d0c5e8c8343177b3f50c33ecbd4317ab3750c29ac9d430bab3b50c76ecad431f5b3350c33748d433ed73d50c2b9450515aa184009aa863b5a4aa184d99ca863b6652a1846998a863da642a184999f28616e65ca18f799b2862da64ca18ee59d286103254a18ef49928612da44a1860e9e28610d258a185809a2863fc248a1908f9c2862f321f90a850c76b4c14317ff2050c2b24fe4316c92f90c2d14de4339232790c26ccee431db32b90c234cce431ed32390c2dccf6431ef32d90c772cd643096d2590c7ca4e64308192990c77a4c6430c1d2190c2b64fa430d992e90c263cda431fe12690c21a4710175218bff95486153e65218f6c9148617ee7921a24096486a24269219c9192486d2027121856c8263aa24308013090c76b4824317ff3f10d8304bc4316253710c7f149c430ad93b10c263cac4369013310d78048c430d7f3d10d2084b4431f293510c5ca49443096d3910c272ca44315cb3110c772c844317cb3e10cee5cb84308d33610c2b4c98431ed33a10c2f4ca84309333210c5c2c88430bf33c10c78acb0431dd33410d3b04160148218bff9c086d7825021840c980863bd24021962a9ff062f525fc18fd49bf06100a4fc185e79df062e9e57c1841199f066d2e47c1866e9ef062ef65bc18bd5876ead7831dad25e0c2dcce783177329e0c7dccc78308d321e0c2b4cfb831ed32ee0c7d4cdb831df326e0c272ceb83162b2ae0c5f4ccb8309f322e0c2cccf383088b2ce0cff9cd383096d24e0c2004e38317ff28e0d7804c3830d7f20e0c354cfd831fc52f60d3b04dd8342c1058053b0610c676c185ff95b0610d266c1968891b062e227ac184c296b063f226ac184ac92b0618b272c1844c94b06180662c18b498271285831ef13e60c5ffcb9831fe13660c5a949983)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f592ca4c2894d2930ad924a4c7b64e293098f28a4c2fdcc293464920a4de924fc9316f52f24dd924dc930cfd2724d6ec43fd9764995299592618d6664984bd8780a8c930c5d24b05e926ed626a30ad24c3564e8916a498b5992926a80272498ae99492613ba62498b348b61a84931f533e24c5b4cb89308d33624c7b4c9893093313eb5d1263b5a544986389912615f24449ae849e12618ba58498bd69a12613b27f88a424c24cce09308d32824c5e2cc093084b2024cbe3c2ea97f89840097e263de26f898bff93e263ffe77898bdb95e2613ba67898b4691e268d127b898f6a96e2617aa6b898b6f92e26772e73899acb94e264e9e6389853290e267a1e7d898f69976263c2a6d898b1993626166675898ed9956267fce65899e95916262ca279898fa99662613a6698984a09262611a671898ae994626182261898b399062616e67e89850597a2619166e89860593a261312768985c495a26e80266899973820628d1308013d44c2eb4b51317ff3544c2b6495131ed93944c263ca5130bf73144c31a485134df13e44da404b9130b733644c5dcc99131f733a44c234ca9130ad33244c7b4c89131f533c44c7f4cb11309f33444c30ac91130b333844c222ca11353093044c2c04811317113f84d56c4be130d653784c7e449e133aa13b84c33f4ae131e213384c82748e130ab13d84c7fb4b6130c3f3584c2f3c96130cbb3984c308c4a8953098f7898c2610c6430985ff9f4263ffe6bb0ae84c5a34da1309d92684c7bc4ea131dad2a84c5ffcca1317b72284da024f2131ed52c84c2f54d21316df2484cee5ce21335972884c9d3cc213096d2084c899cfc131ed32f04c2cccdc131db32704cff9cec1316512b04c2944cc131f532304c274cf4130c912d04c234cd41315d32504c3024e4130b732904c2d2cc4131f4b2104c352cf81309892e04c5e24d81308192604c96bce813089d2a04c7854c8130b152204c3194f01316352c04c32d4181968098ed692026175a70098bff94026144a60098ee2900262f8a7ff1856c97fc63db26ff184c793fc617ee77f1b48095fc6cde267f1b51891fc6c1e27bf1a6f896fc616e66bf1846992fc6139673f184b694fc6103a63f18ff690fc619767df18bd5977c63e366df18bcd957c29be358513af8c5ca4103155f18ed6997c616e645f18bb99e7c63ee659f184699a7c615a649f18f699c7c63ea651f18ef9987c6139641f18b159fbc62fa65ef185999bbc611164ef19ff39dbc612da56f18f949e842cde308012378c76b4f5e340112d78d75c4d5e360f12578c7fa4e5e30b732978c5dccc5e31f732178c234cf9e30ad32e78c7b4cd9e31f532678c77cce9e309cb2a78c58acc9e317d32278c27ccf1e30b332c78c222cd1e33fe72478c25b4e1e34ec12878c7ca4dd8160f18400903c644ce7f71860a97dc613966f718ae593dc63b9677718be595dc6772e6771846991dc615a67b718f6996dc617a66b71849992dc62e16737185f994dc63c5663718ee990dc68c221650beb8c7f8416015d7186009b5c613e24d718bff9d5c62f5255718fd4995c6179e457184119e5c62f4659718bbd9a5c63ef649718bd59c5c63f56517185d5985c63fd64171862d9f9c63c365e718adc9b9c617624e718ad89d9c6188256718b44999c63ba24671850896102f4e30ac92d38c5b24d4e30ac52538ce48ce4e309b32938c76ccc4e308d32138c7b4cf8e30b732e38c772cd8e368713238531c63fd27471840c951c66e4e7120b238c5ffc88e31ed93c38c2fdcb0e350a111485a1c62ffe4871862e9c1c613b250718bdb981c6df624071854f9fec6106a5fb1b8989c002df6317ff27d8dc004ef6322672bd8dd004cf63081923d8c79a4f76317291c4056ec6106a7850b5d8c5ca497631fe139d8c7e44a763089131d8c3024876316053ed8c3664bb630a9936d8c7df49b630a133ad8c7e64138955b18bff996c61aca45b18b889e6c63f2259b19d509a6c63c4249b1904e9c6c6156251b1861f986c6179e41b186119fac6789e1e02af58c234418116eb18f24830229d630ad10f385dac62ffe56b18ff299ac6b5627000a358c3004f56360511b8756ac62ffe6ab1b89892ac6e24272b185d694ac62ffe62b195eb90ac618d27cb186bf972c61aa66cb1b058932c63bd274b18594952c6866264b18ba7912c619fa78b18fbc962c63fda68b1865d922c62f5670b18bbd942c6191a3bfeb058c2ffc816317ff3f98c7ffcbe630b733798c7dcc9e6308d33b98c7b4cae6309b33398c77cc8e630b333d98c252cb66337033598c2244966309853998c2944a66309593198c7ff42ba943318bff9f4c61a525d3185949b4c62e9e4d318fbc9d4c6191a553185d6994c6dca245318ad29e4c614865931842e9a4c63f46493199eb856eae2630bad2898c5ffcc2630cc92098ce48cfc6331132f18c35fcdc630d532718c2e34ec630af92b18cb98ccc632e932318c31acf4631fed2d18c25ec7a596a318ed6928c6175a72318bff948c680a26231854f908c6144a7c318b12970c63f8a6c31856c930c63db2743184c7950c617ee643195eb910c61afe78318b5e960c6e4a26831afe8920c6724670318ed9940c6f0a260318f69900c63fda7fd18ee58ed02bfa31dad37e8c2eb49fa317ff3be8d6744afa3093333e8c2ccc8fa308d33de8c7b4cb7a31f5335e8c272c97a31f7339e8c25b4a7a33f1331e8c207487a31f293ee8c3074bba31fed36e8c77a49ba342513ae8c32ecaba31fa932e8c20148ba317ab3ce8dbd44179d59d184009a7463b5a49d185d69c74617fe51d18bff9874692a241d184349fb463f525ed185e79bb46aea24ed184699db4616e656d1850599b462e1646d18b259eb463f965ad1954e9ab463fc24ad1ac289cb46160252d18fee98b46143a42d184f49f34619a65cd18b699b34613a64cd1840e9d346b54254d18569993463da644d18ae99e3463fda58d185f99a3462d5648d186059c346197650d1957e983463bb240d18bd59fd462e8a5f51851c9bd462ef64f5186469dd465e66) (ReplayFast.packedGroup 6 0xad9252cc7b64e4b3098f292cc2fdcc4b35319212cd75a4f8b316452e2cc3514d8b30879262cc5d3ce8b35d992a2cc5ea4c8b30869222cc7ba4f0b34b992c2cc2c04d0b31f53242cc5b4ce0b308d3282cc7b4cc0b30933202cc7bccff3347992fcccea84df331f9127ccc5924ef330be12bccc5a24cf330bd12c2051e6611227b998bcc96e6671026b99840882a6297330c0139ccc2904a7330c4131ccc2ec4873315b93eccc5a8c506d5d9984f89b6663b5a4d998bff9d6668132559984b6996663e524599ac649e66616e659998bb99a6663ee6499984699c66615a651998f69986663ea641998fe99fa6613665e9986559ba662fa64e9984f99da6616665699a14c99a66754246998fc89ea662c925a99904e9aa662d124a99861f9ca6617a25299858698a663f620cf0a14cc2004f93308632e4cc5c44d9330891264cc2c04e9337f492a4cc2904c93316a5224cc7f84f133177d2c4cc76a4d1331f41244cc338ce1331f51284cc2a4cc13322530b9c5026610027f1984e597c662b966f198be593c6611a67719856995c6617a66719849991c6616e67b1985f996c663ba66b198bf492c662e5273199c8894062a6331dad318cc5ffc863317ad3e8cc31a4ba337ce9368cc33149a3316453a8cc3514aa330879328cc5d3c8a3369193c8cc5b7cb2331ffd35a45a4663de2491984f89c46610c651198bff98466803241198fa99f86619a65e198b699b86611a64e1985699d8663da6561984999986616e6461985f99e8663b565a198ed99a8662d564a198bf49c866a03252198688988661122421986049f0663d125c198b449b0662b624c1984649d0663b9a54198b96990661a5a44198ff19e066187e581984099a06619c648198bfe9c0662b860b92a80cc7e44c0331719062c5006610027fe9860097fa6dbd26fe98f6993fa6186677e98fb995fa62fd267e98b9491fa616027be98be096fa62e226be986b292fa63c4273e9862094fa619d263e9849890fa63fa27de98adc977a62d460cf0b6f4c20049bd31ef13af4c27c4abd317ff32f4c2ccc8bd31db33cf4c29ccb3d315f334f4c5fcc93d30a2b38f4c5aaca3d35ae930f4c204c83d31fe33f74c5f0cbdd30c533774c77349dd3172d3b74c24b4add316893374c30fc8dd31e893d74cf94418115ae984319aba617fe4ae98fff9cba619c652e98fbe98ba62ffa42e99bcc9fd22f9d308012e74c5ffcd9d369012674d37c4e9d30b732a74c5dccc9d31f732274c234cf1d30ad32c74c7b4cd1d31f532474c7f4ce1d309f32874c30acc1d30b332074c222cfed353092fb4c2c04ded317c127b4c5c44eed30d652bb4c7884ced30ce923b4cea84f6d309312db4c5ac4d6d315b925b4c308c187d73698fa8833c2a6d317ff31b4c2f3c86d30bb93eb4de5a4bad317ff36b4c2b649ad31ed93ab4c263caad30bf732b4da4048ad355f126f85e5a63b5a59698bff9a5a62f5a49698b349c5a63fd2516985b9985a62ee641698fb99f9a611a65e6985699b9a63da64e698fa99d9a6136656698485999a613e6466986159e9a616665a6984459a9a615b24a698f6c9c9a6131e526985fb989a6150a426984009f1a63b5a5c69a9849b1a6e1924c6985809d1a63cba54698b88991a61972446985588ea82f0d308012c34c3454d0d30b152434c3084e0d309410580541a6c69260698edc901a63e8a7fa9846297ea613b265a8b7d4c2a449f530a513bd4c24ccaf530d3333d4c234c8f530ad33dd4c7d4cb753097335d4c27cc97530d6939d4c8684a753080131d4c76b4875339b73ed4dcb24bb53166536d4c787454ad4da985489d6a63ffa55a9a42482942cb5317ff22d4c5edcf3530a792cd4c2ee4d353087924d4c2f3ce353174f28d4dd8a4c3530cfd20d4c2bf4fd534ea92f54c2a7cdd5308353e6453aa63fca76a9b39495aa62d1a66a984f891aa6175a7aa98bff96aa66d2e6aa98bbd92aa63ef672a9867d94aa615f662a98bd590aa63f567ca98535972a63cd66ca98ff5932a6197674a98b7d952a63ff664a98f0d912a62ed678a98bf5962a6b80268a98ff6922a63fc670a99ac8942a6fc5260a98be2902a6187e7f299d6797ca62dbe6f298b9693ca62d12772985e895ca6139a3040b394c2eb48e5316f53d94cda5cb653177b3594c7dec96530afb3994c5eaca6531fab3194c79ac86531feb3e94c776cba530cbb3694c5bec9a531ffb3a94c20ecaa5317eb3294d70048a531fed3c94c7f8cb25335913494df8a492531e353894c590ca2530c313094c2ed482531f950bda5f8a613e25e298fd89b8a6165a4e299868833c2ec530c012b14c76b4cc5317ff2314d2324f4531ed52d14c20d4d4530bd52514c2a7ce45316df2914cee5cc45335972114c899cf8537bc92e14cda5cd853177b2614c7dece8530afb2a14c5eacc8531fab2214c79acf0530bab2c14c7facd0536bc92414c56ece05317eb2814d7004c053081d2014c290cff93096d2fe4c2994df931e1527e4c2a94ef93085d2be4c56a4cf930c4123e4c2ec4506d7bc98b7a96f267a1e33feb5e4c76b497930bad39e4c5ffca7931ddb31e4c32ec87931fed3ee4c3174bb93096d36e4ccffc9b9336973ae4c7decab931fab32e4c20ec8b930ad93ce4c263cb3930a9134e4c29449393093338e4c2ccca39308d330e4c7b4c83931f533f64c232cbd9372c93764dab249d9308753b64c3194ad931e353364c78548d930aa53d64c590cb5930c310bda5ab262ffe4ac9849a83032e59308012964c3454c5930b152164c59946a2d7cc985c6973266d2e6cc98bbd9332619f674c98bd59532614d664c98ff5913263eb678c9ae008f14ab1931f293464c2f742fd148c98b469ed22e19308012864c7d4cc1931df32064cf8c416017f49840097d263de26f499d5093d26181277498b8895d2610226749858091d262e520d98bda4cda5cb6935649047d5ad263b5a4b4984ea9cd26772e53499d89898bac69317ff21a4de9c4fa935a492ea4c2a7cda93083526a4c7f14ea930bad2aa4c5ffcca9309d922a4c5edcf293))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x811102457e162fa26f8584e693e163c2277858b8282922af0b1f85046459e161002478586009ee163b5a5b85bf3c9ae169be24b858bd69ce163e52538585b998e162ee64385a7609f61611a65d8585699b6163ea64d858be99d616160255858520996163fc245858b529e616188259858fa09a6162f627368a4c2cd6641801718586958bc1aa30b0afd2f42586163de2418599079fa162e625eb0af42c7b34dd0b0d432742c2c14192576858f7295a161a5a6685867a91a16156a0af4bd42c5ffcb50b1ea13542d1214950b167911485ca161802528584f898a16186242858fb89f21617625c858ad89b21618824c858b449d216135254858bd29921614220bc0a242d75e4f10b17ff2c42c2b74d10b46f92442d5814e10b53792842c76b4c10b08632042c5ffcfe0b1f592f82c9474de0b1f532782c5b4cee0b1dd32b82c234cce0b1ed32382c2f4cf60b0d792d82c5de4d60b0b732582c5c2ce60b0d2b2982c76ccc60b16ab2182c5f2cfa0b0bcf2e82c5d3cda0b39232682cdb44ea0b51052a82c360cca0b1e832282c25b4f20b0ce32c82c59a4d20b1e852482c2fa4e20b0c3904e2544163b5a61058b9190416ac027e058f6197816140a6e0584b6938164dce7605865482fa2ac0b17ff3302dffe48c0b17b73d02c3184b40b0a9f3502cb604940b0cbb3902c5aeca40b09bb3102c5eac840b0c6b3e02c79acb80b0a8d3602c27ac980b0b5b3a02c306ca80b166b3202d7004880b0af13c02d40142de158058bd89a0163b62480586209c0163ba21688a802c3004c00b24e12002c20c467a17ff98ed697fe610c66ff98bff93fe67a0277f984de95fe6197667f98b5d91fe613767bf9854f96fe62f566bf9863592fe63cd673f9a26c94fe613d663f9860d90fe62cd67df98fa9977e62da66df98ee9937e6b80275f98469957e63da665f985e9917e61a5679f98b55967e62f9669f99b68927e6edf271f98651947e6114661f9bdbc907e6187e7ef9866197be62d866ef9867193be61506096cbb7cc5ffcadf316f5337cc27d448ad46f98bff9ebe63daa5af9841a9abe617aa4af9854f9cbe62dbe52f9863098be62f4242f9a26c9f3e62f6e5cf98fa99b3e62da64cf99e809d3e611f254f98469993e63da644f9865d9e3e62d7658f984dd9a3e6191648f98b459c3e61a5650f98b55983e62f5640f986359fde63cd65f799b689bde613d64f79860d9dde62cd65779986b99de6b8024779861f9ede62c1a2516adbcc22e4d6f3083904e252de66c62737991a889472a6f308f90bdb58de61802437985d69f5e6513e4e00aebcc5894daf31fc5293c535e6138a75798b85955e6111665798469915e63da6797984e5965e6195669798b95925e6194671799b478228aa2f3088b30bcc5aac51b541798fb283102fcf34df12f3ccac4cdcf33113273cc2dccecf31ed32b3cce48cccf308d3233cc2cccf4f315f32d3cc222cd4f30a2b253cc5aace4f309cb24dc549e6100262798f78909e63b5a7c798bff971e61ab26c798512931e613b27479856c951e63db264798bdb911e6131e787985fb961e62cf26879ab5c921e657ae70799387941e6562660799889901e62fba7fb98f6997ee672466fb9a6f893ee6166677b98af995ee62fe667b9844591ee614567bb9849596ee62d566bb985b992ee66da273b9846994ee63ea663b984e590ee693727db98bd6976e63e526db9a760936e6160275b98ff0956e63f2265b98448916e6181279b98b02966e6138a69b98fcc82a6293731dad38dcc218ca373530930dcc25b4837342393f5cc31a4bd730a45375cc78149d7370c93b5cc5ff419c556b98bff99ae63d4246b986309eae64a3a5ab9854f9aae63ea64ab98ee99cae6106a52b9846998ae617a642b985b99f2e62f965cb99b189b2e6151a4cb997319d2e65d2654b98635992e6183644b9869d9e2e612f658b98f7d9a2e6180e48b9a05c9c2e6175650b98bd5982e616b62222a05cc76b4fe730bad2f9cc5ffcde737139279cc7fb4ee730c5d2b9ccfb5cce73096d239cc2d6cf6731f5b2d9cc780cd6731f29259cc5eace6730a6b299cc2bf4c6730be9219cc76ecfa730beb2e9cc7f8cda7317a9269cc7ea4ea730af12a9cc2f3cca733591229cc588cf27315b12c9cc7ec4d2730cdd249cc5d943e5971398600944e613e261398ed6904e62ffe7e39840e978e62b4a6e3984b6938e6152a76398634958e63eb6663985f4918e614d67a398594968e617d66a398ba7928e62de272398578948e63fa2623985e88ad22847308013e1cd37c4b8732b13361ccc44c98730b733a1cc7b4ca8733923321cc234c88730b333c1cc57ccb073088b341cc28ac907316ab381cd4c24a0731f53301ccdb4480730b013fecc2714bfb3171137ecc2614545d4fd98be882922efb30c61138755f66100267d98ed691f663ffe7bd984ea96f66772e6bd99acb92f6671ce73d991eb94f6612da63d98f6990f6614ca7dd99e87977663b666dd98f0a9376617ea75d99c91957662e8265d99ff39176642ae1ea4bcecc2d64e24159d986919a7661aa649d9b46c9c7663d4251d98bff98766bdb241d9854f9fb6618c22290af6cc2eb4ddb30835276cc5af4edb30af92b6cc2e34cdb30a25236cd6ec4f5b32e632d6cc31acd5b3097b256cc7bece5b33d2d296cc7fb4c5b35cd9216cc5e8cf9b31dc31832573662ef66cd9867d933662f5674d9853595366175664d98fad8bb5a89b308013c6cc5e84b1b30da105805a3662ffe48d9a8349c36615ba50d9861e983662d7a40d9957d9fd66167a5f598f5e9bd66153e4f59865d9dd66157657598b5d99d66137647598bdb9ed662f565b598fd59ad6618d64b598f359cd663eb2535984f598d662c3643598f8d9f5662f365d59858d9b5662d364d59852d9d566100e5559860d995663df645598b359e566dcb2595984629a5667246495984d99c5663b6651598469985663da6415985b99f9662da65e598ee5931c2dcb31fc5272cc2004ecb309f12b2cc5ffcccb35369232cc2894f4b31dc52d2cc5f14d4b3) (ReplayFast.packedGroup 6 0x5e9584d99ba56bd620b00a74ac76b4ed2b08b32b4ac7acccd2b2447234ac234cf52b0bd32d4ac594cd52b09cb254ac32ace52b08ab294ad7b9412d962958ed690a562f5a7c958f32972562d866c95b44a93256122a749599ab952563d66649592239125617a678958b2996256115608a2b44ac5a2c912b29ff06c55c256100250958f789825614f24095b4809fc566cee5f158b389bc563ce24f158b989dc5611625715b0c299c561812471591339ec5611a25b159ab5937c2d62b16911d5052c5613e273158b7d94c562bf663158bd590c563cd67d15859d9745614363c36b68acc44c9a2b2bd73a8ace48c45fd55158bee8cc7aca2b4915228ac2da4f22b23d12c8ac2614d22b08591d5052456158671158f9c94392a22b0d2b308ac7b4c822b08d33f0ac2cccbc2b1db3370ac57cc9c2b17f33b0ac222cac2b0a2b330ac24ac8c2b1f533d0ad4c24d0415a158b8883162d42b62150f7852856f82a721584c29485611222436b10ac76cc842b2017260a5f05610025c158b699b0563ee63b2ea60ac7bc4e82b1db32a0ac57cc793964158400910563de278158ed69605610526815861492056145270158f03940561a4e601586cb900562eae7fe5844b97f962fd26fe585b993f962ee677e5846995f9615a667e584d991f9613e67be5860496f9610226be58b0282a6297cb0b2939f2d6914103153e5848a98f9614420b00a1f2c27c4fbcb0b9124a25779610026de5a6f893796112275e585b9957963ee665e58469917963da679e58fa9967963be669e58b1592796166671e58445947969d8261e5beb887e4283cb6a49116b5fb963b622004af72c218cddcb08a32772c328cedcb0cc3333255b96126666e5859991b9611a67ae58f6996b9619566ae58b958d61a95cb08013972c7bc4a5cb08633172dfd9485cb2ee33e72dbd94b9cb0cc33672c7b4c99cb26873a72c57cca9cb16ab3272c206489cb0ce33c72dd384b1cb1e053472c584c91cb0ae13872c7b84133150e5843198396111640e58b558bc42fecb25872fb2cac3c5dc56f6592c393d967e0e2ee2bbb2c2eb4aecb08ed33b2c7bb41779476584839ed96164e5b658b749ad96111a6264a5b2c5bf41221736584ed82352a6cb0c0131b2c27c486cb09e13eb2c778414a95d658ff19b5963e0a0c92a6b2c26dceacb09d52ab2d1994cacb16c522b2c7d14f2cb37cf2cb2c76b4d2cb086324b2c3194e2cb0d1528b2c90bcc2cb168b20b2c228cfccb0ca32f32c234cdccb16c32732c330ceccb09cb2b32c32acddf1666585418338a8ccb3d0f155b5e996136e5a6596db9a99613aa4a6586ac9c9966b2e52659dcb888bac4cb2baf2132dc514f8cb78652e32c5becd8cb15fb2632c5eace8cb1e6b2a32c2cecc8cb0a1b2232cc23c4a917865b0a2961961ab26865a452921963db270658512941963b8a60658fe29019613b27fa5856c97e96536a6fa58f8b93e9618d677a5843595e963bd667a5863891e9676be7ba58ba696e9618026ba585d692e96172273a58ad694e96167663a58b9d90e962f567da58fd5976962dd66da5846d9369613b675a5867595696b54a65a59032916963fc679a58516966963c0669a594b09269619fa71a58ff6946963eba61a58b6a90696dd4a7ea584c897a96438229c0b752c27c49d4b0b493b52c7a4451c156a5860099a9613e246a596ff9ea96109235fead52c3004d54b09f12552c2e44e54b09b72952c2654c54b36572152c56dcf94b44a52e52c2bf4d94b0a552652c2154e94b09c12a52c2444c94b08492e12512963fc678a585d6962963c0668a5919b8b302914b0add3852c280ca14b2a912f92582963f622836a052cb85cfe4b22472b0057c9618026f2585c893c965b0277259e8095c962d6e6725851291c963b8a7b258be296c963f8a6b25856c92c963db2732594da94c961a6e6325849b90c9618d67d2584359749616d66d258ef59349617367525842d954962cb66525861d914963c7679258fdd96496b18a69258ba6924962b5a7125859d944962e7661258bd5904963f567e258b75978963fd66e25846d9389613b676258675958963c36662585fd91896984a7a2584db96896132a6a259b2b9289614aa7225842a948962b6e622584e09089612227c258be89709618826c258bd8833c2984b0bad3a12c2554a84b52c53212c3174884b175d3c12c3574b04b0b5d24125a0963f9a0b74a412c3004e04b09f12812ddf14c04b162d2012c28b4ff8b16892fe2c7f8cdf8b17d127e2cb7fc6bfd77c5860095f16172267c594b091f162daa7bc5959d96f16a30a6bc5868892f16190673c585ec94f16166e63c584dc90f16100a7dc58b9b97716150a6dc5bce29371613ea75c58adb9571671c265c5867a917163e420990bce2c2004b38b0bff34e2cb4bc938b392338e2d35e4a38b36d130e2c294c838b0cab3f62c2aacbd8b16ab3762c234c9d8b0ad33b62c7b4cad8b09333362c2fcc8d8b1e2b3d62c5b4cb58b1f913562c300c958b1fe13962cb8c412b152c585d698b16172242c58ff69f316153a5cc58b4e9b31662424cc58f2a9d3163fc654c5851699316561a44c584889e31610621fb4ac62c7ee4d18b0c792462c5cdce18b0b372862c5d34c18b09f12062c2eb4fe8b15ad2fa2c2cecde8b173b27a2c5eacee8b1fab2ba2c7facce8b3ad123a2c33acf68b1e1b2da2d7514d68b0bbd25a2c5d74e68b0d5d29a2c56e4c68b15b121a2c25c4fa8b30410b445751618026d4584f893516175a754585c8955163d3a6545854e915162d3a79458b9c965163caa69458f609251610920910b8a2c79eca28b348f1a805851615b641458b6d9f9162f565e458fd59b9163fd64e458b9d9d916611e2e00ab22c83842b5966458469919163da67184bd22c248411915a4585b99a91611e64a4584699c9162ba6524584e598916195642458f959f1166da24978ae22c7bc4d88b2b132622cc44ce88b0b292a22c2014c88b1ed32222ce48cf08b16f32c22c57ccd08b088b2422c5aace08b0d192822cdb44c08b0a992022c2714ff0b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3b2a46c5eacc91b0c6b2246c2eacf11b1deb2c46c5d6cd11b16f12446c2bc4e11b24e12846c2a54c11b08312046c2a84fe1b1f252f86c5af4de1b17d7062053c363b5a770d843195c3617fe670d8fff91c36d41a7b0d848196c361a066b0d858192c36144e730d8f0b94c3610de630d8b0f90c3611fe7d0d8b7f9743616be6d0d86cf934363e46750d8ba995436186a650d8be49143615ba305ebc86c2ffcb21b1fff3486c2bfc921b09ff3886c347ca21b0b173086c7d7c821b1dff3f06c21fcbc1b166f3706c249c9c1b1e373b06c5e7cac1b17533306c30d48c1b17c93d06caa04b41b2d81182f5a83696f24a0d9b689c8361146520d8651988363e86420d86419f03686aa4c0cae06c5d6cd81b0a251cda530361802740d84f89503617fe640d8fff910362f92780dacda9603612aa680dad3a9203691aa700da29a94036a06a600dad9a9003613e27ff585ff97fd63ffe6ff5b2fa93fd614be77f584af95fd61abe67f584a391fd612ae7bf58b9796fd616de6bf58ba992fd6dbea73f58ad694fd6135a63f58fa690fd6119a7df58616977d6105a2348b6fac2cec9beb17ab3afac32ecabeb2d811fed597d613e245f585ff9e7d62e9a59f584d29a7d6c5ea49f5a0fa9c7d6a9ea51f58b26987d69faa09bea0fac2ffcfdeb1f972f7ac78bcddeb1daf277ac5ebcedeb17532b7ac56b4cdeb0b3b237ac7cecf5eb17ab2d7ac31acd5eb0bab257ac32ece5eb175b297acb604c6f162f5860090bd613e27cf585ff973d613c26cf58ef0933d63f8e74f58ba98f0a2a9eb0bff327ad9dd489eb0c253c7ac5d4cb1eb0953347ac794c91eb17d7387ac307ca1eb177f307ac7f8c81eb16fb3fbac7becbeeb17ab37bac31ac9eeb09eb3bbac2d6caeeb086b220259dd6180247758f789edd613e25b7585d69add62b5a4b7599589cdd6167653758b9d98dd63e76437586529f5d62f565d758fd59b5d618d64d7585d59d5d63fd65575841d995d63bd645758bad9e5d63f6a59758f8a9a5d6106249758be89c5d61862517584ba985d619ca41758b449f9d615e25e7586209b9d62c924e7586bc9d9d63d2e56758604999d6132e467586029e9d63d86260ead3ac2ffcd4eb1fff253ac2e7ce4eb099f293ac7c7cc4eb0967213ac7a7cf8eb0d2f2e3ac25bcd8eb0b1f263ac591ce8eb0c9f2a3ac595cc8eb1753223ac30d4f0eb2baf2c3aca6d4d0eb174d243ac56b4e0eb0c6b283ac2cecc0eb173b203ac21acff6b1deb2fdac30ecdf6b1e3b27dac5eacef6b1fab2bdac236ccf6b0ceb23dac5b6cf76b09952ddad0ed4d76b1fb525dac3154e76b085529dac20c4c76b16fd21f250ed618027db585d6976d62f4a6db585d2936d6188275b58ff6956d62f6265b58af2916d611e279b58b5a823d2b36b0c0134dac2ffc936b1fff38dad7cd4a36b0b9f30dac267c836b1f1f3f5ac259cbd6b1e9f375ac34bc9d6b096f3b5ac2c7cad6b1647335ac327c8d6b16573d5ac5c7cb56b1753355ac30d4956b308d395aca6d4a56b174d315ac2cec856b0c6b3e5ac5eacb96b086b365ac77ac996b0c3b3a5ac78eca96b1feb325ada2d4896b1fb53c5ac23c4b16b17a51f0b5a2d6180248b584f89c2d6106250b58be8982d6188240b58b449fcd613627684af9ac3004de6b09f1279ac2ffcee6b1fff2b9ad2354ce6b4535239ad40d4f66b73352d9ac5d44d66b0b67259ad3f54182d733585ff94cd6ea6a63358ba690cd6134a7d35ad1a974d62ea66d358bd7934d6137e6634ba9ac7ffcaa6b0a5f329ac5cbc9269453585ff9e4d63ffe5935851a9a4d63faa0d5ea49ac3004e26b09f1289ac7ffcc26b5035209ad98d4fc6b17532f1ad58d4dc6b09e1271ac7784ec6b3c2904a3558d6efaa63d4b31ac2ffc8c6b1fc73d1ac5dfcc7a95a3586009a8d6175a4a3599589c8d62b5a52358652988d6167642358b9d9f0d63e765c358bd59b0d63f564c3586359d0d617565435841d990d62eb644358fda9e0d63e2a583584189a0d616ca483586729c0d6168e68d4a81ac2eb4c06b0bff201ac7ffcffab08832feac7bfcdfab175f27eac5d4c656177d585d695f5617fe67d586be91f562efe7bd584ef96f562ea66bd585b292f563f9a73d584d694f567f427364b1eac2ffc87ab1fff3eead0754bbab0d5f36eac255c9bab0b6f3aeac7e7cabab175332eac2d948bab1fcd3ceac26b4b3ab0b3b34eac7cec93ab17ab38eac31aca3ab0cbb30eacb6049c0141d585ff9fb562e9a5ed584d29bb56e5aa4ed58ba99db5612a656d58f2999b562bbe46d58ff19eb5616ca5ad58b7d9ab563e2a4ad58bd582d6ae5ab0c01296ac2eb4c5ab29b5216accac4f9ab0c6b2e6ac3294d9ab086b266ac5d6ce9ab0c3b2a6ac7c54c9ab1fb5226ac2d94f1ab0ce52c6ac20c4d1ab0d5706205235617fe70d58fff9435619ce60d58f1f9035610be7f558b1f97d561a7e6f55867793d562e8e775585ab95d56115e6755841f91d562ea67b55861a96d56134a6b55954092d56536a735596c094d5618d663558bad82a5286ab1dad3eaad7b9446015d55be0a9b556942a4d558f699a852eaab7c152aaad44543e456555840091556116679558659965561566695584699255615a671558f69945563ea6615584d9905563be67e558b159795613e66e558615939561666765584459e852acab6901332acd9dc8cab16713d2ac79c4b4ab6455352ac899c94ab09dd392ac272ca4ab15cb312ac772c84ab17cb3e2acc4acb8ab08d3362ac2b4c98ab1ed33a2ac2f4ca8ab172931c859156100244558ed69e1563ffe5855be0a9a1569be248558f699c15616e650558bb99815619e6405585999fe562be65f958bf99be5611164f9585159de5612565795846999e5615a6479585e99ee563ea65b9585459ae5617164b95a1ca9ce562f5a5395a98498e563d4a53e4a1cad3b04fb2b5de530ca576562ce26d95b0c2879c29b2b08013acac7bc4ab2b0b4132cac23448b2b09153ccac3024b32b0c7534cac5ecc932b08a338cac2f4ca32b1eab1b6858656100241958f789fa563ea6) (ReplayFast.packedGroup 6 0x4b1d95d79cc76536a531d863598c7610d6431d8bad9f476c43a5d1da3c682eb2da3b1fff268ececb4ea3b37ed2a8ec9cb4ca3b0bad228edb874f23b611d2c8ec7fbcd23b1e1f248ec5bb4e23b2b8f288ecaebc5c81611d85d690476bc3a7e1dab9693872bc3b09d9043b5b87613b21706a70ecaebcec3b29b52b0ec31accc3b086b230ec5d6cf43b2a912d0ec2eb4d43b2d8123c65287617fe721d860b9487613b208a6b10ec2af4843b0d3d0ff65f0762dd25c1d8fac9b07618c24c1d8fd09d076ad9a541d928e990763ea6441d86699e0762da6581d8ee99a07611a6481d85699c0763da6501d85e99807616e6401d8b859ffb63e965fed86959bfb61a164fed8ed99dfb62d5657ed8be599fb6d1da47ed8be49efb617fe5bed8fff9afb693da4bed86129cfb62ea653ed84a998fb63ca643ed8f7f9f7b63f8e5ded860b9b7b62fae4ded8bd79d7b6183e55ed84df997b62efe45ed86af9e7b6133e59ed8ff19a7b63faa40f4a4f6c2ffce3db1fff28f6d63b4c3db0b9f20f6c267cfddb09672f76c7a7cdddb0d2f2776c25bceddb0b1f2b76c591ccddb0c9f2376c595cf5db0c352d76ca6d4d5db0c6b2576c21ace5db1deb2976c7f14c5db0c012176c27c4f9db16f12e76c2bc4d9db174d2676c20c4e9db17d12a76c56b4c9db0c412276c2cecf1db09b115ff563b68a6a70ecb476c5bd491db388f26665c3b617fe50ed8fff983b6bcda40ed8b7f9fdb63dfe5f6d8fe39bdb6182e4f6d8beb9ddb62f5e576d860f99db63d7e476d84df9edb62efe5b6d86af9adb6999a4b6d9c919cdb6575e536d94da98db618d6436d84359f5b63bd65d6d8bad9b5b617b64d6db1bc9d5b615ba556da0b6995b62cf2456d9b689e5b6880a596d85ff9a5b62ffe496d86bc9c5b62ef2516d8be7985b6879a1f4ea0b6c2ffcfcdb678d04ff579b63ffe6e6db956939b618be766d852f959b612be666d85af919b62ebe7a6d84a3969b616ce6a6d84ab929b62e5e726d85b7949b6999a626d9c91909b6b8da7c6db3c687d7ab8db09f13636c5ffc98db16793a36cdb44a8db4b793236d56b488db080d3c36d9eb4b0db23333436cb60490db0cbb3836c5aeca0db17ab3036c31ac80db09eb3fd6c2cecbf5b0c1b37d6c5bc49f5b0af13bd6c26b4af5b17d1155859eb63b5a47ad84319eeb63ffe5bad86bc9aeb62ef24bad84e79ceb6129e53ad84e198eb6a20a43ad8f419f6b61b065dad86719b6b612da4dad8f429d6b62cd25b78aad6c7ffccb5b1ef522d6c217cf35b51ad2cd6c35e4d35b177924d6c273ce35b642d04a7546b613e261ad9199906b65b027ead865d97ab62d766ead8bd593ab618d676ad84f595ab6167666ad860d91ab62de27aad857896ab62b5a6aad8ed892ab618922d40b956c3004a55b09f13156d3cb4855b17813e56c7e04b95b09513656c3544995b1fe73a56c245ca95b08f13256c27ac895b1deb3c56c2facb15b17ab3456c31ac915b0a6b3856c32eca15b1f3b3056c25ec815b1f5b3f96cb604be5b15ad3796cfa4c15294f2d85d69dcb6ce5a572d8b81940d2ce5b6b2d2396df4b4f65b0b872d96c5d3483e96b2d84f892cb6189a732d856394cb619ae632d84f790cb62d7e56f4be96c2eb4ba5b55cd3696c59e49a5b612d3a96c25f4aa5b0d7d3296c5d348a5b09a52b225e4b613e2592d860d9a4b63e76492d8ad69c4b6135a512d85668d6dac25b0c012096c2eb4fc5b62f52f16caebcdc5b29b52716c31acec5b1deb2b16c5d6ccc5b0bdb2316dfb34f45b305f2d16c2b74d45b2d812516c235ce45b0c372916d3334c45b39232116cdb44f85b6bcd2e16c5bc4d85b442d0578530b63fc6742d8ff5950b6105a2060b216c2e0ca209442d84f89e0b62ffe582d849a9a0b62e9a482d8be89c0b61862502d8406980b62b5a402d8f4b9ff3610ea5fcd859d9bf363c6a4fcd8bd59df36656257cd8ff599f36190647cd8b449ef36a20a5bcd8ad88265ad79b17ff25e6c35e4e79b177929e6c265cc79b1e9721e6d4414fb9b0c832ee6c2e0cdb9b080d26e6c21d4eb9b1e35195855736f39a65cdace691736cf1a0926bce6d9e3415fd59cd86009a736175a49cd95d79c736536a51cd8635987362eb641cdb7669fb362e4a5ecd8f9287c52dd9b305f2766c5af4ed9b1e3716c055b3617fe66cd8fff91b3619c27acd850396b36120e6acd84c392b363f0e72cd8f2394b36118e62cd8ae390b362f8e7ccd8613973367ffe6ccdab068291a999b0bff3a66c7ffca99b251d3266c7d4c899b16d33c66c774cb19b08d33466c7b4c919b0bd33866c34aca19b1db33066c5aac819b17cb3fa6d0934be9b1db937a6c59e49e9b0bb93ba6c21e4ae9b24f733a6c5f248e9b514d3da6dc534b69b0b9f35a6c267c969b179f39a6c259ca69b1e9f31a6c34bc869b096f3ea6c2c7cba9b164736a6c327c9a9b16573aa6c7b3caa9b1e4f32a6c30d48a9b2a813ca6ca6d4b29b2afb34a6c31ac929b08fb1b4b5c5368a6a7e4ca8a6c2ffcc29b0b5320a6c5d4c13fd7e4d85ff979363ffe6e4db3c69393615fe764d84ff959361a3e664d858b919363ebe7a4d8eff9693610fe6a4d8b3792936124e724d8f1b949365502624d96c08958a849b088d3e26d3c34b89b790d3626c2d4c989b17c93a26c2ffca89b1fff3226d9e34889b0b9f3c26c267cb09b09673426c7a7c909b0d2f3826c25bca09b0b1f3026c591c809b0c9f3fc6c595cbf1b0c3537c6c2be49f1b35013bc6caa04af1b2afb192f59e368a6a5b8ca3c6c2a54f71b2ed71b8f56e3617fe6b8d8fff92e3615f2738daec694e36e51a638d86af90e362ebe7d8d8b5e88faabb1b0c0136c6c27c49b1b0bff3ac6c2544ab1b0d5132c6c5c248b1b1f093cc6c7f9cb31b0c1734c6c245c931b16f138c6c8584a31b16bd30c6c27ac831b1deb3f46c5facbd1b17ab3746c31ac9d1b1e6b3b46c5becad1b1f3b3346c2bec8d1b15ad3d46c5e8cb51b3d550fd15aa363c7a4a8d845e87fb2e51b0c012946c2eb4c51b0bff2146c5d34f91b09a52e46d8bd4d91b15ad2646c2cece91b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x610386779040e1a227e038fe69780e3b623a90b701c2ffc9c071fff3b01c7a84ac0750033301c21f48c071dc73d01c5f9cb40715d73501c56bc940717ef3901c2afca4070b7f3101c7dfc84071e5f3e01c5d4cb8070c353601c5f24980709d93a01c7edca80737ff3201c318488072baf3c01ca6d4b007169f3401cb60490070c6b3801c7f145cc55003be0e9800ef13a4003a50e9fff6bc7a5ffd85ff9bff618e24ffd8be49dff6cffa57fd9d96826facffb53fd23fed6ff4f7fb170739fe56ff617fe6bfd84ec92ff63f8e73fd844698ff2a7fb0bff15f658ff617fe43fdaefe9f7f64e5a17aeaefec2ffcdbfb75fd26fecaa442fad75fd85ff957f63ffe65fd97f6917f63f8a79fd8b12967f617fe69fdba3e927f62dfe71fd8f7f947f62f8e61fd8f5f907f62efe7efd84cf97bf618ee6efda26c93bf6c0fa76fd86d095bf62f4266fd8fa991bf619a67afd8b6996bf611a66afd856992bf63da672fd849994bf6191662fd8b4590bf61a567cfd8f99973f618e66cfd8ed9933f62d5674fd9c91953f6d1fa64fd85d5913f62f5678fd84f5963f6167654dcb47ec2ffc91fb6c7d387ec7b54a1fb1dd5307ec577c81fb7d7d3fbec27fcbefb174d37beddb749efb09eb3bbec77acaefb17eb33bec5eac8efb0c6b3dbec79acb6fb16fb35bec7cec96fb0afb39bec5ab4a6fb17a331bec7e8c86fb179317125f5f617fe5d7d90689b5f66da24d7dbb6e9d5f613d6557d8af5995f62f56457d8fd59e5f62df6597d8f0d9a5f6c2fa497d986b9c5f63c7e517d8ba69a572c2fb1ef120bec27c4fcfb0bff2f3ec7d14dcfb0c79273ec7d3cecfb17c52b3ec5b64ccfb0cd9233ec203cf4fb178f2d3ec2a44d4fb0c51253ec2f84e4fb0811293ec3024c4fb1649213ec5a24f8fb0acd2e3ec2f4414916c7d94da931f618d6507cba3ec30d4a8fb237d323ec276488fb08773c3ec76dcb0fb29b5343ed81f490fb0c6b383ec21aca0fb1deb3b6e581f63fd6407d860d9fef614365fbd8bd59bef618d64fbd8f359def613d657bd859d99ef63cf647bd8bbd9eef610d65bbd8afd9aef62c4a4bbd8fe29cef63de253bd85ff98ef615e243bd8b789f6f612625dbdab9e9b6f64c4a4dbdb85e9d6f62f8e55bd8bbf996f6133e45bd863b9e6f613fe59bda26c9a6f619b249bd8bd19c6f63ea651bd8669986f62da641bd86ac9faf62db25ebd8bc79baf611a64ebd85699daf63da656bd840799af6126646bd86399eaf63b665abd9c919aaf6d17a4abd8f6a9caf63baa52bd8aef98af6152242bd86289f2f610225cbd86049b2f6130a4cbd86a49d2f63b9a54bd85e6992f62d5a44bd8f1f9e2f6199a58bd85e187f8ad17b15ad245ec33345d5970bd861a942f613b260bd84d6902f62b5a7f3d991297cf63cee6f3d866693cf63fc6773d8bc985e8aae7b473d339ec30d44a91473d85ff9ecf62dfe5b3d8be39acf6133e4b3d863b9ccf689b2533d8bd098cf641a2433d8fa99f4f62da65d3d84699b4f63da64d3d86459d4f62d16553d8695994f62d56453d86189e4f6f6f2593d9b689a4f64a92493d8fa79c4f63c7e513d8f6a984f63baa413d863c9f8f661ae15deaf1ec2ffcdc7b1fff271ec2b74ec7b6c3d2b1ec59dccc7b1eb7231ec21dcf47b0ab72d1ec2edcd47b08b7251ec5c1ce47b1f17291ec31dcc47b1753211ec30d4f87b17c92e1ec2234b5d96c3d85ff930f63ffe743d84ec950f62dfe643d8f7f910f62f8e783d8fe3960f62fae683d8bd7920f6183e703d8f5f940f6137e603d8bbf900f61abe7fdd84cf97f7610c26fdd86d093f762f4277dda26c95f763ea667dd866991f762da67bdd8be496f7611f26bdd846992f7615a673dd8f6994f76126663dd864590f762d167ddd8695977763e666ddd8639937763b6675dd8b5595776724665ddb36e9177612a679dd8f29967763fc669dd8b7d927763df671dd8afd947762f5661dd8635907763cd67edd84f597b7610d66edd850d93b76111a76dd860095b765e9209f0b36ec2eb48dbb0bff3d6ed2374b5bb09ff356ec24f495bb0cbd396ec3634a5bb1fed316ec32ec85bb16bb3e6ec5eacb9bb0c6b366ec27ac99bb0b3b3a6ec306ca9bb0af1326ec5bc489bb09f13c6ec5d34b1bb17d1346ecaac42d5948dd86009c37613e250dd9b68983768eba40ddabae9fd76111a5f5d94da9bd7618d64f5d84359dd763bd62f48abaec7faccebb17ab264e51d7617fe7b5d8f6a96d763baa6b5d8aef92d76111a735db3ce94d763e9e635d863c90d7661ae7d5d8f1f975762e9a6d5d9c4b93576d2ba755d8ff5955761836655d8bd59157618d6795d84f59657610d67b78b4aec7bc492bb09f138aec218ca2bb425d30aec77ac82bb6c5d3f2ec31acbcbb1eb1372ec7cec9cbb16ad3b2ec7734acbb082d332ec30b48cbb1fe33d2ec5a24b4bb0813352ec7a2494bb0ce3392ec3024a4bb0c91312ec2e141a91425d84f89f17615e25c5dbf7285bc2d8bb09f1262ec57ace8bb1deb2a2ec7eacc8bb0c6b222ec786cf0bb083b2c2ec7cecd0bb16ad242ec20b4e0bb0c2d282ec7f8cc0bb1689202ec204cff3b08852fcec5f44df3b0a4927ced5804ef3b0b952bcec320c3f69679db1ce91e76bb3a7b9d861896e762de26b9d8be292e761432739d84f594e76482e15eab1cec7fac873b17ab3ecec27ac7b795d9d8f789b67613e24d9d85ff9d6761ab2559d8be29967619b2459d8b6c9e6762f1e599d84079a6761522499d86289c67617c2519d8408986761812419d8b249fa762d125e9d85669ba7617a24e9d85249da762c36569d8f0d99a761236469d8bd59ea763f565a9d86359aa7617564a9d8af59ca7612d67284a94ec934413e1629d857e90a76199a0854be4ec27d4b93b09c304515b2763fa22790a64ec2cece93b088d12a45527686aa08a2b24ec32ec893b17ab04f55e2763fca589da29a9a2762e1a489d85129c2762c4a509d85d69827617fe409d8fff9fc76943a5f1db68e9bc763dfe4f1d8fe39dc762fae571d8bd799c76183e471d84df9ec762efe5b1d86af9ac7618ee) (ReplayFast.packedGroup 6 0x17033a09c5db4a8270aed3209d40d4177944138fe29e04e3db25813856c9404ad0273d0f17bb5204e110e7013b68a82a1aa02729b53009c31ac8027086b3ff1c77acbfc71fbb37f1ddd94ce854fe386009df8e175a57e38b9299f8e3e4a47e384529ef8e188e5be3b38187dbad7c708a725f1c59dce7c70ab729f1c22dcc7c7170721f1c76dcc4c97de38fd487fa2bbc7736336f1c240c9bc70c273af1c76fcabc71f7f32f1c59dc8bc71f593cf1c223493c559e384009a78e52264ae4a4f1ddd8ce3c71ed928f1c283cc3c74ee320f1c77fcfdc716792f71dfd8cddc71fe53b7153b8e1a46240cbb71c7bc4adc71dad3371c77fc8dc7399d3d71c59e4b5c731133571cac4c95c777d93971ce48ca5c71ed33171c2f7c85c7088b3e71c5aacb9c736d13671c2b6499c7084f3a71df9e4a9c76d153271c5eb489c709f53c71d7794b1c70d3f3471c302491c71fcd3871c5814a1c73b913071c271481c70a850fe75fd8e5b7e5f639c919bd8e3db24f6398898283aeec71db92bb1c2be4cec7177923b1c35e4f6c71dff2db1c233cd6c71fcf25b1d998c74ad736384f894d8ee646636385fc90d8e2ff27d6384c39758e3f4e6d6385579358e2b5e756384379558e116e65638fac9158e111a7963a8b19658e1a5e69639c5f9258e4666716384629058aa2c7526330b1c76e482c70af93f31c5de4bcc70d793731c59bc9cc70a4f3b31c2b3cacc73dc53331cc44c8cc72b133d31d7114b4c708053531ce48c94c71ed33931c2a14a2f152639dd29898eb9464263856c9f18e1a1e5c63b5d19b18e10f24c6385279d18e4a9254638b9d9918e186244638b219e18e3f5658638fcd82ce2d0c708012431c76b4e0c709d52831cd65cc0c73b972031d0924ff470c652fd1c899cdf473fe727d1d36a4ef471e152bd1c7b4ccf47096d23d1c5a94f7471f732dd1ccedcb1916ba3b48092e8e724673a3a81194e8e100263a3af5190e8e44ce7da385ee9768e13ba6da384e59368e2b9675a38ee59568e2f9665a384699168e15a679a38f699668e17a669a384999268e3de671a38b859468e105661a385f99068e3c567ea38ee99e852bd474df13751c5dcc9d470ad33b51c582cad47174d3351c56b48d471f3b3d51c31acb5471deb3551c23ec954716f13951c7e8ca5471f513151c30c485470c833e51cc36c149d5ca38f789b28e3b5a4ca38b379d28e2cf254a3bbec9928e2fba44a398899e28e15b258a395899a28e3e5e48a39c919c28e1a1e50a38f699828eda2a40a3bf3c9fc8e11165f238b559bc8e13ea4f238bd69dc8e6da25723845799c8ebbca47238fe69ec8e18125b239dc89ac8e2c0a4b23926b82b3ae6470c012991c27c4c6474d232191c2544fa470d512e91c2234da47221d04785348e3b5a752384319548e763e652386ac9148e3b8a79238fe29648e3db26923856c9248ed3067123b1119448e18fa6123853e9048e3cfa7e238bb19788e138e6e238ee39388e2bae76238fdb9588e2d3e662384469188e2fee7a2386c79688ee28a6a23b9219288e19fe72238b3c9488e2fba5d54b111c3004844709f13e11d6b0cb8470ce13611c278498471de13a11c331ca8470a273211c591c884717073c11cce94b0470a873411c223490477dc33811d008c124d502384ea9808e772e4f02a011c5d34ff8715ad2fe1c5cecdf871f3b27e1c7eacef870c6b2be1c5b6ccf871deb23e1c23ecf7870c552de1c5bc4d78709b50fd152f0e3f9a73c384d694f0e674263c394d090f0e3f86301abee1c7bc4bb871dad36e1c348c9b8716793ae1c5f74ab877e7932e1c804c8b87270f3ce1cc44cb387294f34e1db454938717ad38e1c7b4ca387392330e1c27d483875de53f61c222cbd8716ab3761c5d1c9d870c093b61cdb44ad871fcd3361c58148d873b913d61cba3c13895ac3be619ab0e120e4ac384469cb0e536a52c3863598b0e10d642c38ef598bb2f98748c32e61c5adcd9870af72661c7c3ce9870d9f2a61c227cc98716572261caf5cf187179f2c61c93dcd187714539215230e111a70c394da9430e18d660c384359030e3dd67f438ef597d0e2cb66f43847d93d0e15e277438b7895d0ea48662ecb3a1c59e48e8717dd3da1d4d0cb687308d35a1c2cec968717ab39a1c7facedb95343864798d0e3dee434390099f50e62265d43b68a9b50e3da64d439c919d50e13ea554385999950e2fe6454384459e50e12565943b3c28237ad28709d524a1cee5ce287226728a1dd90cc287167920a1ddf64fc8723d72f21d5f64dc870ca92721c30c41aed764386009590e2c1e664386279190e9e067a4385dc9690e10f26a4384179290ed93a0cceb921c348c64bd524386009890e175a42438f149f10e12525c43846b9b10e186e4c438f409d10e3dda54438f8b9910e2d2e4443864b9e10eef06584386ab9a10e769e484384ea9c10e772e5043a7819810e2f4640438fd19fe0e17725f83843c9be0e132e4f83b78187a5aef07308d2bc1c2ceccf0717ab23c1c7facf70709db2dc1c5becd707658325c1c78dce70717a329c1c7e8cc7071f8321c1c27c4fb071fe32ec1ce40cdb070a2d26c1c2f0ceb0708712ac1c2d244cc165838b3c9160eda2a798384fa9660e84ba0b56b4c1c300493070bad38c1c5c94a3071f2530c1c2294830717ed3f41c7e1cbd070c473741c7bbc9d0717ef3b41c587cad0709813341c5bb48d07096f3d41c2adcb5070cf73541c5c3c9507088d3941ca6d4a5070c6b3141c77ac85071e9b3e41c596cb90708fb3641c2bc499070ce93a41d0c0ca9070d1f3241c5e8c89071fa33c41d9c0cb1071f6f3441c275491073b973841d3c0ca1070bb93041c21e4810716cf3f81c593cbe0716b93781c210c72054f03b4809dc0e4e9e57039c9188d6ace07308d2381c2cecf607173b2d81c5eacd6071fab2581c276ce60716fb2981c5b6cc607629d1c6050c0e3b5a7d038b3c9740e2fba6d03bbec9340efcf2750395899540e62266503b68a9140e3ede79038bd69640e3da669039c919240e13ea7103aef29440e7542)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad930f950fce2cf27df3856c977ce91e66df39846937ce167675f38b9d957ce2f5665f38fd5917ce2dd679f38ff5967ce13b669f38b7d927ce3c3671f38b6d947ce17f661f385d6907ce3b8a7ef38be297bce14066ef38ba693bce95e676f38ff195bceb1e666f3851691bce1aba7af390e096bcea9e66af3b9c88a38295e709f13979c2eb4a5e745b33179cacec85e71fed3e79c2d74b9e754f33679c58b499e716893a79d5a9447fd54f385c8993ce438244f38b6a9e3cedd4a0990ac79c7f8cd1e70a2d14b0523ce3db270f3a9a1943ce13aa60f39dcb903ce4e1e7f7393a797dce12ee6f738f6993dce15226a00bbb9c3004aee70b9126b959dce10f647738f3587daaf6e70add2db9c2234d6e70c0125b9c2e44e6e7714529b9ca6d4c6e70c6b21b9c7f14fae70b6b2eb9c8cccdae7557326b9c2204eae71e810470555cef2e6657386cf915ce663e2e5ebcb9c5f74b2e70bdd34b9c277492e7517338b9cc97c2bfd51738ed6985ce12da41738ee59f9ce3da65e738ed99b9ce72464e73948e9d9ce64be393cab39c76b4cce708632339c31f4f4e70a7d2d39c79f4d4e717632539c271ce4e71dc72939c5f9cc4e715d72139c56bcf8e717ef2e39c7dfcd8e71fb72639c7d64e8e7088d2a39dc514c8e72baf2239ca6d4f0e70c6b2c39c21acd0e7175b2439d4bd4e0e7169f2839dbeccc0e70add2039c5f74ff670cff2fd9c7f1464bd6fb3abd993ece19fe77b3857c95e32af67167933d9c7b648f6717f73dd9c2b64b7675d5506c75aecebbc64bb3856e9cecef36653b38ee398ece2fce43b38aeb9f6ce2b5e5db38bf79b6ce3efe5c3ca6d9c2dcceb671f732ad9c234ccb671ed310cb516ce199a3120bcd9c2234b3677eb334d9c240c93670a2738d9c785ca3670c3730d9c21bc8367161f2d765facef5665eb386709bace140e4eb384839dace130e56b38fc399ace184e5aeca359c59a412d97ab3860096acedda66ab3a15992ace1b0272b385c094ace2c4e62b3ba598249a856764b33e59c7e5cb9671e2f3659c31bc9967166f3a59cabeca9672cb5065d592ce13e244b385d69e2cee66658b38b819a2ce3e0648b3848b9c2ce3bfe50b3857c982ce174640b38bbd9fcce11f65f33857d9bcce2f564f3386359dcce3cd657338ff599cce3e7647338bf59ecce135a5b338ad69acce15e24b338fa48d862e6670c012999c27c4c66765332199c5e04fa671f812e99c2544da670d512699c2c5cea6708f12a99d927455f5653394da914ce18d679338435964ce3bd66933a099924ce2d7a71338b9e944ce147a61338f1b9614a82670c013f19c2eb4bc677c333719c5c949c6708a53b19c3204ac670d1f3319c2be48c6716f13d19c5d34b46715ad3519c5cec94671fab3919c33aca46716db3119c3154846763b5042a5f0ce18025c3385d69b0cea5da4c33846b9d0ce110254338f40990ce3dda44338f8b9e0ce2cae58338f1b9a0ce3eb24833857c9c0ce2de250338578980ce2e9a5fd2a019c5a24ffa72519261657f4e13e26fd38ad693f4e167677d38b9d95f4e2f5667d38fd591f4e3fd67bd3846d96f4e13b66bd3867592f4e2db673d3b6e994f4e2fa263d38b4490f4e3e927dd385a49774e2e922660b6e9c355c9ba709953ae9c2754aba7359732e9d660c8ba70b913ce9c3194b3a71e1534e9c2a9493a717d138e9d134ca3a74b65062a5874e180241d384f89fb4e2de25ed3ac0282bc2dda70d232769daf8ceda71f592b69c59e4cda752d32369c331cf5a71ee72d69c235cd5a70aaf2569c7bbce5a71dbf2d7654b4e175a62d3a2c990b4eef267cd3aba99734e2e066cd38b139334e122e74d38bb69534e15da64d3a81a9034a89a715ad3c69c2cecb1a7173b3469c5eac91a71fab3869c236ca1a716db159f5834e16ca6824a069c2e7cfea70bbd2fa9c27d4dea71fbb27a9c34fceea70c6b3c9655d4e1802675384f891d4ed6a67b5384a896d4e1aa26d22b5a9c5d3496a715ad39a9c2ceca6a7173b31a9c7cec86a717ab3ea9c7eacbaa70c6b36a9c2eac9aa709db3aa9c5becaaa716db32a9c77ac8aa71fbb3ca9dd94cb2a7615334a9d454c92a7173d38a9c28f4e8a55153bbb29704ac2a71fe520a9ddd94fca762532f29c2eb4dca71f6d2729c5bb417797653b17a9594e2c8e6653a9b29194e13ea7a53857e9694e2dfa6a538ba39294e3fc6725394a79494e105a2b40b129c7f1484a71ed93e29c2b64b8a744133629c5bc498a7694305785d14e3db25453856c9914edf264453ac299e14e729e0886ac29c3004d0a70bad2429caebce0a729b52829c7fb4c0a70c6b2029c5c94ff271f252fc9c5d6c3e296f93864b93e4e57ae1696bbc9c2e1caf271fa733c9c7e5c8f271e2f3dc9c31bcb7270c0135c9c5d34972741f539c9c56b4a7270d2f31c9c2cec87271f3b3ec9c27d4bb2717ab36c9c31ac9b2708af3ac9c2eacab271deb32c9c7f14522d4593b8c99e64e3db25993856c9a64e3eee4993b68a8343ae3270c0128c9c27c4c327449320c9c5e04fd271f812f49c2544dd270d512749c245ced2716092b49c2424cd2708f12349c27acf5271deb2d49c5eacd5270c6b2549c7face5270cbb2949c5becc5271f3b2149cb604f92709ad2e49c56b4d92709672649c3334e92768132a49c7f8cc9270a2d14a05124e2e9a78938ad69624e167668938b9d9224e3e7670938bd59424e3f56609386359024e17567f138ff597c4e3cb66f13846d93c4e3bb67713865d95c4e19d667138b6d91c4e10767b1385bd96c4e3bd66b138bad92c4e3f767313b60994c4e86266313850194d9286270c013e89c2eb4ba2752133689c5cf49a270a3d3a89c9384aa2709a53289c7c948a272d813c89c2204b2271e813489dd84c92270b653889c78d4a22715b53089ce35c82270c313f09c5d0cbc270afd3709c79549c271ed921f25d84e132a56138bf29984e78524613b14e9e84e10aa5a13a12e9a84e2dfa4a138bbc9c84e87ca3d16a909ddd94c4275c132109da04cf8274fe322095704e12de52ecb609c2eb49827) (ReplayFast.packedGroup 6 0x31132775df9e4edd708af2b75c7cbccdd739232375c5eb4f5d7081d2d75c9524d5d71fcd2575d7794e5d72d3b2975c2cecc5d72a2f2175c2d74f9d717ab2e75c3444d9d709db0b6a533ae180274eb85b0953ae3cc264eb9d908b60289d7556b3c75c59e4b1d770eb3475c5de491d70d7927315c3ae466650eb9dd2983ae1a5e40ebbbec9fdae62265f6b95899bdae15b24f6bbcc99ddae2fba576b9c9199dae3da6476b86879edae13ea5b6b92a49adae16664b6b8bf99cdae1116536b849598dae115e436b859d9f5ae3e765d6b8bd59b5ae18d64d6b85d59d5ae3bd66784aab5c59bccad70af922b5c8cccf2d73ba52cb5c34bcd2d70ad924b5c343ce2d75a6b28b5c2ee4c2d7087920b5c2b3cfcd70a4f2f35c9524dcd70bad2735c2cececd71f3b2b35c5eacccd70c6b2335c32ecf4d708fb1c49569aed2026a6b9c91929ae8f56726ba6f8949ae16e6626b8bb9909ae11a67c6b8569971ae3fe66c6b8485931ae2c16746b8ba6951aee8c6646b8ad6911ae149e786b8f9d961ae100a686b8594921ae18d6706b8ef5941ae11f6606b8fd1901ae2f467fab864197eae3e866fab851c93eae3c7277ab8eec95eae3ea267ab85428c10a8f5708013dd5c899cb7570bdd35d5c2774975709cb39d5c572ca7571dcb31d5c5f2c87573b9732d15f6aebd565dab84539b6ae2cee4dab8f8b9d6ae14ee55ab8446996ae575e45ab94da9e6ae18d659ab847d9a6aefd5649ab8f3b9c6ae15f251ab957d986ae3f4641ab8b218d7b2fd570d2335f157aae3de26eab843193aae9c5676ab8fc695aae109a66ab8f7391aae11ae7aab8adf96aae3b7e6aab8ef892aae2fe272ab844694aaee28a62ab95d790aae536a7cab8635972ae10d66cab8ef5932ae1ab674ab8bad952aea5ea64ab844f912aea65678ab8f6c962ae3b8a68ab8fe2922ae15b270ab8afb942ae2d1e60abbf95902ae64be1fbebf95c59e4be5733c93795c5d349e5715ad3b95c2cecae5717ab3395c5bac8e5709db3d95c5becb6574b2b3595dde2c19bd4b2b84ea9ccae1522792aa995c2b74c6572afb2195c7efcfa57728b2e95c59e4da570cdf2695c2b64ea5709d52a95c5a3cca570a912295cfa94f2577c152c95d37c4d2571ed32495c2dcce2570b332895c292cc25708d32095c2144fc570b552f15c7f84dc5716651600538ae1802762b84f8958aeab96662b8bc0918ae12a27a2b86a8968ae3c2e6a2b848b928ae3e02722b8b40948ae111a622bac15908aeb8567c2b8fe2833c2b8570b913615c27ac98570beb3a15c5eaca8570a6b3215c32ec8857176b3c15cb60411c1582b85c89a0ae3f8a482b8f6c9c0ae15b2502b8678980ae154e402b8f539ff2e13d65fcb8ef59bf2e17d64fcb8bf59df2e2f5657cb863599f2e14d647cb8f359ef2e2df65bcb8f9d9af2e2ed64bcb857d9cf2e135a53cb8ad698f2e11c243cb86669f72e3fca5dcb8ff19b72e57ae4dcb8bc99d72e2f460b16aae5c2eb4cb97614b22e5c240cf39717032ce5c7c0cd397176d24e5c2bb4e397088d28e5dad2cc3970bdf20e5dfd2cfd9740cb2f65c77fcdd9716792765dc32ced976c132b65dfd8ccd9717dd2365c7bc4f5971dad2d65c7b64d5970ad92565c283ce597084f2965cc44cc59720132165df9e4f9971f292e65ce48cd9971ed32665c5eb4e99715f32a65c222cc99716ab2265d7794f19736d12c65ca8bcd1970c092465c2044f37170cb84f89432e177660cba7a587eea81970af905d15fd2e13e25f4b8bbd9bd2e11f64f4b8bd59dd2e18d6574b8ff599d2e3e76474b84d69ed2e2b5a5b4b8b168d862d697654b25a5c2b74e6977d4b29a5c77fcc6970af921a5ce03417457d4b86919752e2cf26d4bbaa59352ea06a0b9ebaa5c7f94aa9740d334095952e74ae454bb4a59e52e481a594b8b3c9452ad2971db924a5c2be4e2971dff28a5ddf64fec5614bbdb99052e111a7e4bb8a29792e575e6e4b94da9392e18d6764b84359592e16d6664b8ef59192e10b67a4b8b2d9692e1ab66a4b8bad9292e3c76724b8fdd9492e8896624b8ff29092ea5ea7c4b861b9712ec8966c4b8b5e9312e3c6e744b8f6c9512e15b26f92b225c7f147f1d444bbbb99e12ead16584b8f6c9a12e3b8a484b8fe29c12e15b2504ba9c59812e611a404b859d9fe2e2f565f8b8b759be2e13b64f8b8b7d9de2e40ca578b85d699e2eb1e6478b8ff19ee2e3c065b8b8bc99ae2e19fa4b8baa799ce2e3eba1feca9c5dc90cc7177a8b21c5de62cfb1715ff2ec5c777cdb171f8f26c5c303ceb1716792ac5c2754cb170a9122c5d6804f829798bbb459662e2fbe698b86279262e2c1e718bb8859462e118a618b85dc9062e10f27e8bb43197a2e105e6e8b866793a2ec14a0b3ebb45c59e4e1e5568b957d99a2ee516468bb5459ea2e1b3e5a8b998f85e7ad517490b2545d4a2c2bfd728b8fe29bfcaa5170c013145c2e4485171ddf3e45c2754b91737173645c24fc9917174d3a45c56b4a9170b3b3245c5cec891717ab3c45c7eacb1171feb3445c236c911716fb3845c33aca1171e1b3045c5b6c811709953f85dec2cbe1744d33785c29549e1716c13b85c7f14ae171ed93385c23848e1743e536125ec2e18025b0b84f89ac2e175a4b0b867e9cc2e15fa530b8ff698c2e3fc6430b919b9f42e1aba5d0b85ae9b42e105a4d0b8ae29d42e188a550b867a9942e2d12450b84b89e42e1a42590b85249a42e14220c40a485c7f148215710b8bef9442e189e610ba8118583a821743f33f05dbfccbc1717df3705c27549c173b973b05c2b64ac170c4f3305cf2d48c1761453d05db02cb4171dc53505c5f1494171ed93905c583ca4174f033105c2ee4841708793e05c20bcb81750c506675b02e175a4c0b867e9d02e15fa540b8b7e9902e3fda440b8ff19e02e2c1e580b8bae9a02e9e06480b84629c02e1772500bb4319802e105e400b859f9ffce3f625ff38bc28b782dfe7308d27f9c2cecefe7173b2bf9c5eaccfe71fab23f9c5bacf7e71feb2df9c276cd7e716fb25f9c786ce7e716db29f9c2fecc7e7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78fb84a3963ee12ae68fb8b97923ee16de70fb842f943ee3f3e60fb8506903ee2faa3b06bfbdc895c1af55f7b84f89bdee17fe4f7b8bff9ddee3ffe577baf1d99dee89b2477b9b2b9edeed5765b7ba1bd9adee3e124b7b85b39cdee2bce537b8ff398deeff760c16a1bdc2ffcfaf717ff2ebdc7ffcdaf7517b26bdc78bceaf70b6f2abdc27bccaf71def22bdc7fbcf2f70c1f2cbdc787cd2f71f6f24bdc2f54e2f7175325ad545ee1002617b85ff905ee2ffe7e7b8fff979eef0f66e7b853f939ee2cfe767b84bf959ee3d8e667b8b6b919ee3d5e7a7b8f9f969ee2cbe6a7b8b6f929ee17aa727b84ec949ee2f6e627bb09d909ee80227c7bbe1d971eed4626c7bb89d931ee3cca747b8b61951ee3fd2647b840c911eed12a3dcebc3dc27c4b0f70bff343dc7ffc90f74fbb383dc2a24a0f7172f303dc76bc80f717af3fddc5d4cbf7717c937ddc2764a3354fbbbadd9deee2ea657bb84ec99eeedb7647bbb09d9eeeef8765bbbb89d9aeee3fd24bbb840c9ceeeb3c653bb93529f6eac7771fff21ddde36c128d7dbba26d976ee3db21ff6b6ddc21dc9b770bb7226d5d6ee17fe55bb8fff996ee3dfe45bb8fe39e6ee2fae59bb84df9a6ee2efe49bb86af9c6ee2bbe51bba25d986ee3baa41bb863b9faee2f925ebb847c9baeeb5764ebb84469daee536a56bb863599aee10d646bb8ef59eaee5d2262ecad5dc794c9fb56abb840092aee3d9272bbb14a94aee9d2a62bba2ad90aee2ce27cbb8f38972ee11a66cbb8b98932ee116274bb8b45952ee1a5664bba6ca82c02897708013c5dc218cb17716e9345dd84ec91777c3b385ddc4eca1771fe9305dc2064817759e33f9dd5b6cbe7709cb379dc572c9e771dcb3b9dc234cae770ad3339dc7b4c8e7709333d9dc59ccb677170b359dc34ac96770d73399dc5aaca67736d1319dc338c86777c9d3e9dc228cba775ee5369dc328c9a7716c33a9dc7a0caa771e13329dc7aa48a7709c53c9dc2804b2771e41349dc2da4927708590fc85c4ee16e6513b9797928eac2773923209dcc9dcfc7716c32fc8578ee3ea66e3b8b69938ee3ba6763b8469958ee3da6663b85e9918ee1a567a3b8b55968ee2f966a3b9b6895272947708f3391dc9a1ca47715d3311dc5b0c84771f2b04515f0ee10c65c3b86319b0ee14a64c3b86619d0ee488e543bab72990eed12a443b84519e0ee1a56583b8f959a0ee11a6483b8ae99c0ee3ea6503b84e5980ee11e6403baf2d9ff6e3daa5fdba2ad9bf6e2c4a43daa7edc254cefb71fe32bedc5beccfb71efb23edc57ecf7b717ab2dedc31acd7b71e6b25edc27ace7b7086b29edc286cc7b72e91276e50f6e17fe7ddb8bff9776e3ffe6ddb85129376e3f8a75dba8ed9576e13b265dbbfad9176e3dfe79db8fe39676e182e69db8bd79276e2cfe71dba9ad8357aa3b717ff30edd5b6c83b71ed93f6dc2b64bdb772db376dc5edc9db70bf73b6dd37c4131d56db85ff99b6e18ee46db8ff49eb6e10325adbacf19ab6e6e4e4adb9afc8203ae5b71ed9296dc2b64c5b74cdb216dd396cf9b708772e6dc7fdcd9b74df105c75336e176e74db8efb9536e9be21e8eb26dde64c116d44db8be49396af1b709f12c6dc2ffcd1b717ff246dc3224e1b71ec7286dc2f1cc1b71fc7206dc5f24a3357f5b85ff97d6e2ffe6f5b8fff93d6e2cce775b8f1795d6e16de675b84f791d6e3bde7b5b8ff796d6e183e6b5b8f0f92d6e111a735b8be493f8aa6b70bff31adc5f5c86b709bf3eadc5dfcbab715df36adc5f249ab7088d3aadcc234aab729b532add256c1675455b8b389e56e3ce2595b8b989a56e11626194a4adc5eace2b70c6b28adc2eacc2b71feb20adc77acfcb72e913b6e5796e2ca26e5bbc34829429cb71fff3b2dd466cacb70c5f332dc797c8cb70b5f3d2dc5d7cb4b71e47352dc251c94b70b67392dc255ca4b7172f312dc2dbc84b71eb73e2dc7d64b8b7088d362dc7ffc98b73b073a2dc7b54a8b70a35322dc5f5488b70b1f3c2dc7e7cb0b73b97342dc899c90b72a97382dcca5ca0b71f5f302dc76e480b708c53fcdc2ee4bf37087937cdc273c9f37094f3bcdc580caf370c0133cdc7ffc8f3736973dcdc7714b7371ed935cdc2b649737177b39cdc2beca73716f731cdc223c873717ab3ecdc79acbb37686336cdc2eac9b371feb3acdc316cab3717eb32cdc217c8b3761d33ccdc308cb3371fb134cdc33c4933715b938cdc33046e41519b84009866e3de2419b861a9fa6ed7665e9bab399ba6eea364e9b86709da6e15c2569b8b7099a6e3dc2469b85039ea6e120e5a9b84c39aa6e3f0e4a9b84139ca6e184e529b858398a6e3eb2429b84469f26ee28a5c9b95d79b26e536a4c9b86359d26e10d6549b8ef59926e1ab6449b8bad9e26ea5ea589b85239a26ee136489bbbd98789ae1371679284ddac6cc1371ed9204dc2b64fe371f072f8dc321cde372013278dc7b4cee370b332b8dc57ccce373391238dc2d14f63709992d8dc2df43c056b1bb94592c6e1a8e731b84ea94c6e10a2631b859990c6e3da67d1b856c9746e190e6d1b90099346e3db21f06ba8dc3564aa370c01328ddf86c8a3717013c8dc2a04b237088d348ddc46c923762f50b235c46e1722511b8ff29846e11c2411b940682daafc370c012f0dc2eb4dc3747eb270dc599cec371e2f2b0dc7bbccc37161f230dc787cf4370c812d0dc2604d4371f6d250dc5bb4e4370ab7290dd506cc437088d210dc2e44f83729b52e0dc31acd8371fc5260dc2dace837233304705506e1722641bb7f59106e536a781b86359606e16d6681b84709206e3fca701b8b5e9406e1a3e601b8b3c9006ebfd67feb8f6c833dabfd7241310e65bfae17224feb84c69dfae1b1a57eb847099faecee60bbca3f5c27c4f7d77dab2df5c2fe4d7d717f925f5c7e9ce7d71f9729f5c2abcc7d7086f21f5c31bcfbd708b72ef5c2234dbd744eb26f5c2b74ebd74ceb2af5c34bccbd774b322f5c76b4f3d70bad2cf5c59bcd3d7167924f5c7b64e3d70ad928f5de64cc3d71f7720f5c343cfdd709f52f75ddf64ddd7) (ReplayFast.packedGroup 6 0x5367a1b398d9e7b82308ea1b3c3004facf09f12eb3cc234dacf29b526b3c2ceceacf173b2ab3c31accacf17ab22b3c7eacf2cf086b2cb3c78ecd2cf16eb24b3c7face2cf09db28b3c5becc2cf1ffb20b3c786cfccf0cf52f33c5b54dccf0b492733c7c84eccf174d2b33c2694cccf16892333c3104f4cf21212d33c28c4d4cf0a112533c8c84e4cf1fe32933c224c149162678bff9099eab4e7c67add39719e8a8e6c6785d69319e2ea6746795d79519e3fda64678b729119e1aba786785129619e1802686784f89219e1722706798469419e536a6067859d9019e18d67fa78bd597e9e3c766fa78b7593e9e13b677a7867a95e9e2daa67a785a491e9e3e427ba7856c82642b74f5d7935d3c5d4c974f714539d3caebca74f0a2531d3c7714874f308d3ed3c780cbb4f0b3b36d3c2bf49b4f17ab3ad3de294734155a7b8d39969e15ba45a7aebc9e69e2ea659a7b1329a69e2fba49a7851293a9ae34f52a728d3c5d4cc34f626520d3c2b64fd4f7aa72f53c2894dd4f7b072753ca6d4ed4f7a8b2b53c31accd4f0b652353c5d6c6e1d7aa78b9e96a9efe4e6aa78f8792a9e57ae72a78f6c82bdaa54f17ff3153d75e4854f173d3e53dfc9c153d5ca785ff9b29e2ffe4ca78fff9d29e3d4254a7a8019929e14fe44a78b3f9e29e12fe58a78f639a29e2bce48a78b6b9c29e3d5e50a78ef79829e3e7e40a7bd428597afe4f0bad2f93c2ffcde4f17ff2793c7ffcee4f4afb2b93d351cce4f1eff2393c7f1cf64f0c172d93c5f5cd64f17af2593c307ce64f09bf2993c5dfcc64f167f2193c357cfa4f1e3f2e93c577cda4f1dd52693c7f34ea4f0a0d2a93d2d1cca4f50872293caebcf24f47472c93c31dcd24f45fb2493db89ce24f41272893c5ef4c24f0d6d0fde5049e17767e279a479c32abc4f0c4504645b89e175a4e2785ff9d89e2e9a562786569989e167646278b9d9e89e2f565a278fd59a89e17564a278ff59c89e13b652278edd9889e2df64227841d9f09e17f65c27bae39b09e3fda4c27862e9d09e2dca5427a3e39909e101e4427abe39e09e3fc658278f829a09e2bfa482786499c09e1906502786a19809e3e9e4027ad229ff1e7d5e5fc7840c9bf1e3fd24fc786519df1e63122966abe3c2a4ccf8f0a23390051f1e17fe7bc7b68a96f1efeca6bc7b7b292f1e4b0e73c78bc794f1e3e8663c7ba7090f1e19ba7dc7840c9771e11d26dc793439371e840217cebae3c3004ab8f09f132e3c2ffc8b8f0ba53ce3dab1cb38f080f34e3db454938f2b1338e3cc44ca38f4be530e3c7b4c838f39233f63c7d3cbd8f1e333763c2d0c9d8f1fb53b63c58c4ad8f1e313363c5a248d8f0c413d63c5924b58f17c1358a5ab1e18024ac784f89cb1e13fa52c78f2a98b1e2c2242c78f089f31e18825cc78b449b31e3dca4cc78f4885b52e98f0c012a63c27c4c98f0bad2263c2e44f18f40c72c63c7fb4d18f0d5d2463c5b94e18f0cf52863c5b54c18f0b4922e25031e18027f4785d697d1e174a6f47864e93d1e153a77478f2a95d1e3f6a67478f6090f928e8f17c93da3c23e4b68f308d35a3d961c53694b478f129cd1e3ca6534784a998d1e3fc643478b7d9f51e2f565d47859d9b51e2e9a0aaca6a3c5894ea8f71472aa3c2764ca8f17ff22a3c5edcf28f1ed92ca3c2b64d28f0bf724a3db454131d714784f89451e175a61478fff9051e17227e47a0239791e189a6e4785269391e3c9a764785639591e19ae664784f79191e2d7e7a478bdf9691e3c126a47852f9291e107e7247856f9491e186a624785069091e195a7c47859d9711e2e766c478bd59311e3f56744784ed9511e1976644786759111e2db6784793c39611e3fda6847867e9211e10aa7047852a9411e3f4a60478f6c82442808f0bad3fc3c7ffcbf0f528737c3c77b49f0f0bed3bc3c5c0caf0f1f0333c3c220c8f0f09e33dc3c778cb70f162735c3c245c970f175f39c3c34fca70f0bdf31c3c30d4870f1fcd3ec3d461cbb0f0a0d36c3c5f249b0f08f93ac3c26b4ab0f792d32c3c2cec8b0f0c6b3cc3c5eacb30f086b34c3c77ac930f1feb38c3cba44c3a551878b3b9861e89b6418785069fa1e9d0e5e8796579ba1e15b2084ea743c7b24ed0f16712b43c79c4cd0f09312343c7d44f50f174d2d43c7dd4d50f0bb52543c28ece50f17ab0fed54a1e13b26287ba4390a1e114e7c878f6c9721e15b26c8785539321eda2a1ea6ba43d93eca90f0c353243dc21c890f08773c43c7b64b10f0ad93443c7fdc910f6d1505c75c21ec9b67b06a843c2b6cc10f26d130a25021e2e9a7f07850697c1e195a6f07859d93c1e2e7677078bd595c1e3f5667078b7d91c1e17f65d64bd83c2894b60f1dc53583c7f14960f1ed93983c2b64a60f7afb3183d341c860f48130b835f41e3e2e5d07864b9b41eda2a1696a683c2234ea0f29b52a83daf8cca0f308d2283c31acf20f0b3b2c83c5cecd20f165b2483c5eace20f1fab2883c5becc20f0bfb2083d17ecfc0f4e072f03d136cdc0f1ec92b035381e151e7607b68a827daac0f1fcd3303c20048c0f1dad3d03da01cb40f6d153503cac4c940f1ed33903c5aaca40f36d13103dd01c840f08193e03c7fa4b80f17293603c7ca4980f312b17335d01e11e65407ad229901e2ba644078f079e01e3e565807a8c29afead00f09772403cb2bce00f16712803c24c4c00f73fb2003c7fa4fff70b732ffdc23ccdff75a4527fdc234ceff715d32bfdc35dccff70cab23fdc7cacf7f751852dfdcdb44d7f7296125fdc7d0c114573fb840094fee2f5263fb843490fee3f527dfb8580977ee16ee6dfba758937ee2b7275fb86bb957ee3c4665fba8c287f8a8bf71dad3cfdc7d4cb3f716d334fdc774c93f708d338fdc7b4ca3f70bd330fdc2dcc83f70d2b3f7dc5aacbdf717cb377dc7fa49df736d13b7dc228cadf70ca3337dc25748df725af04b65ebee136e5afb8f7b9abeeda2a0c8ea57dc76b4e5f709d5297dcee5cc5f73597217dcf43cf9f70b152e7dc25b4d9f772c9267dc5c74e9f71f532a7dd99142da564fb8fff913ee12be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e07293bc31acc4ef174d213bc2694f8ef175b2e3bc30ecd8ef1715263bd134ce8ef1fb52a3bc23947321647785ff911de2ffe78778fff961de12aa6877a5db921de128e70778f63941de178e60778fe3901de2c4e7fb7b36b97ede2ea66fb784ec93ede2e0e77b78fac95ede8f6e67b78bee970da8f6f6bb73ddbc5c34b76f0a25317a5aedecbae1646a5dbc2ffce76f17ff29dbc7ffcc76f7eb721dbc297cfb6f165f2edbc257cdb6f0d5f26dbc5d7ceb6f0b672adbc255ccb6f172f22dbc2dbcf36f17d52cdbc5d4cd36f3b0724dbc5c34e36f1fff28dbc2c7cc36f523720dbc27646b397eb785ff97adecdae6eb7a35b93ade182e76b784ec95ade114e66b78fac9f21a8d6f0bff3d5bc5ffcb56f70b7355bc77bc956f1fef395bc307ca56f1e1f315bc5d4c856f44b73e5bc7f94b96f09d9365bc2adc996f1f593a5bd70dca96f45fb325bdf15cffd544b784b79e2de13b258b7855b9a2de5f9248b78fac9975ae16f0bff285bc5ffcc16f7e37205bc7e5cfe6f0cd72f9bc5b5cde6f1dd7279bc5f5cee6f0a372b9bc5d4cce6f7d37239bc2d5cf66f73372d9bd1d94d66f1f17259bc7d64826d73378f0694cde942e63378b7490cde18e244dabe9bd1d94ba6f0801369bc7c5c9a6f1f593a9bd04dcaa6f1fe5329bd70dc8a6f5e3b3c9bc2b64b26f1697349bcb2bc926f44db389bc7b24a26f1671309bdcf5c3ce14137a61b8595afc6f0bff2f1bdbb5cdc6f6637271bc7bfcec6f17af2b1bc26fc83ad66378ba9918dec46e7a3786ac968de3db26a378efb928de765a7237b68a8c67aa46f0d5932eb588dee86e42379d7f9f0de13b264daae1bc2b74d86f7be71b18530de2fba65d6ba1bc2eb4a86f41d7321bc7c0c886f08833c1bc278cb06f45d7341bc3564906f55d7381bc7f94a06f2a7f301bc26f4806f44db3febc59dcbfaf1ec937ebd17ec9faf170d3bebc2004afaf0ad933ebc213c8faf2caf3debc59c4b7af1e7135ebdb75c97af0d3f39ebd156ca7af08b131ebc234c87af0b013eebc24ccbbaf1641154e5b75ee82e4dd7b0699d75e18d61e3aaaebc2e7ccbaf5f7b38a35175e15ba79d7b0eb9675e3fca69d78f6c9275e141e71d78bac8a9faa3af09d9226d5875e733a237ca0ebc2234d5ad7ed78f4f97b5ebef67e16b76bc2ffc9daf17ff3b6bc59fcadaf0d592aa359b5e17fe46d78bff9eb5e3baa5ad785ea859fad5af6f17256bd1a5ce5af1625216b54b5e930a62d7acab93b7285af0bff3e6bc5ffcb9af48d7366bc59fc99af5d793a6bc2b74a9af0d59326bc276489af1ed93c6bc2b64b1af5317346bd3a5c2f6d48d785ff9c35ef92e50d795d79835eef2e40d78f1f9fd5ef6ae5f578fac9bd5eceae0c76a7abd905ceeaf0c6b2babc306c7d1d67578be491d5e11f24ebabdabc2894b6af1fc535abca6d496af308d39abc31aca6af086b31abc77ac86af175b3eabc2f6cbaaf0c3b36abc78d49aaf49573aabc2b74aaaf6f9732abc30048aaf27993cabd8bb4b2af08311eed5a55ec43a0baca4abc2ffce2af6a5728abc267cc2af6f9720abc5f74fcaf27d12f2bc272cdcaf1dcb272bc234cecaf1ed32b2bc22ccccaf1db3232bce48cf4af5d952d2bca4747af96a5786009295eba3a72579c6b9495e134a625786609095e82f21714be2bc2004b8af1ef1362bc2ffc98af17ff3a2bc7ffca8af2b13322bcc44c88af1ed33c2bce48cb0af0b33342bc252c90af15d5382bc2944a0af1651302bc7f8480af08113fcbc2c04bf2f0b1106045be5e17fe4f97afbd8267aef2f62652bcbc7d64cf2f499723cbc2894f72f29b52dcbcc234d72f0c6b25cbc2cece72f086b29cbc5d6cc72f0bdb21cbc30ecfb2f17ab2ecbc78d4db2f09db26cbd065ceb2f0c012acbda65ccb2f5d1d22cbce35cf32f09a52ccbc33045dfd6997aa8a97a5a932f162d38cbc28b4a32f419730cbc289450c94197856e9fa5e5b025e978f6c9ba5e15b24e97a7039da5ebef65697857b99a5eda2a1f0ea34bc2ffcf52f177f2d4bc2b64d52f0d59254bc2764e52f1ed9294bc2e3cc52f0877214bdb4543fed7c9784f89725e3cf66c9786bd9325e912e74978bd59525e14d664978b169125e3fd67897845d9625e2d12689798478c4a2912f1e7b384bc35eca12f17ab304bc29ac812f1feb3f8bc22ecbe2f308f04d65bc5e10ea4f1786ac9dc5e17fe57178bff99c5e862e47178fe69ec5e14fe5b178b3f9ac5ebaf24b17856e9cc5ef94e53178bff98c5e137a4546a18bc2eb4fa2f0bff2e8bc5ffcda2f4e17268bc35f4ea2f177f2a8bc29fcca2f1753228bd785cf22f0add2c8bdf85cd22f0b65248bc2354e22f09db288bcff04c22f17ab208bc57246b797e17bf9387a7abc2f3225370bcf9fcfef54e178bff9d85eb02e56178b749985ee42e4617a50b9e85ebaf25a17856e9a85e137a7ca6a50bc5d4cc4c9721785ff9485e2ffe62178b3f9085e968e4746be0bc2004b82f1ef1360bc3344982f16d1157f5d05e1836541798479e4b2c82f086b220bc5d6cf02f36c12e8e5605e17fe68178bff9205ec4ce70178b3f9405e18ee6017a0f39005ee3ce7fe785b297f9eefce6fe78f2993f9e12a62c4ebbf3d9f9cafcf284f14da59f9e611e47e7922787faaf7cf1ef12df3c2ffcd7cf17ff25f3c7ffce7cf09cb29f3c772cc7cf08d321f3c7b4cfbcf09332ef3c22ccdbcf164b26f3c76ccebcf15d52af3ce48ccbcf0a5122f3c5944f3cf38bf2cf3c79c4d3cf167124f3c2624dd6171e785ff9479e133e61e78bee9fc9a83cf0bad3f73d5d9cbdcf0d6d3773c32749dcf0a9d3b73c5a74adcf4b473373d421c8dcf41273d73c5ef4b5cf0b653573d8d9c95cf0c013973c27c4a5cf308d3173ca6d485cf0b3b3e73c5cecb9cf0c6b3673c5eac99cf1fab3a73c21aca9cf175b3273c30ec89cf1feb3c73c346cb1cf0ceb3473c7c5491cf174d3873d031ca1cf1e553073d021c81cf16113fb3c7844becf0c4137b3c5a249ecf0d213bb3c2484bc4d5767a5a399d9e175a476795d79ed9e824e5b678ff69ad9e3f7a4b678b729cd9e1aba) (ReplayFast.packedGroup 6 0x47afa5579eebe14fe5baf84bf9aebe3d8e4baf8af39cebe2dae53af8f5798ebe3bde43af8f9f9f6be2cbe5dafaebc9b6be2ffe4daf856e9d6bea35e55af854f996be137a45af8bdb9e6be3eb259af8f6c9a6be15b249af85fb9c6be4826098ea8d7c5ffcc35f09d920d7c5edcfd5f1f592f57c7bc4dd5f1dad2757c5ffced5f1ed92b57c2b64cd5f0bf72357c263cf55f2b132d57cc44cd55f270f216552abe175a72af8fff94abe2ea662afad9790abe17c67caf8bf1972be178e6caf8ff3932be16da74af8676952be12be64af861a912be8e5e78af86ac962be144a68af84ec922be3db270af843b942be3fee60afa797902be3fca7f2f938797cbe177a6f2fb8658277a9e5f1ed93b97c2b64ae5f1ff73397c904c171d472f99129ecbe7cfe2b30ad97c3004d65f09f12597c7ffce65f6c2f2997c3134c65f0a4d2197c5934fa5f1e4d2e97c2b1cda5f0cd72697c27bcea5f17bf2a97c297cca5f0c352297c32b4f25f0b3b2c97c5cecd25f17ab2497c7eace25f09db2897c32ecc25f0ceb2097c5b6cfc5f083b2f17c2764dc5f0bb72717c7d64ec5f6a2f2b17c327ccc5f1ed92317c2694f45f38d72d17d9d1c18a96a2f85d6928be13ea722f841f948be779e622f8ff6908be4f0e7c2f856f970beefb226a4b617c2764866d4c2f86779d0bee82e542f8be4990be2e9a442f86359e0beb466582f861d876d2d05f0cbb2417c26ece05f17ab2817c79acc05f09eb2017c59ac4a2d7fcf8fe69d31abf9f2d8137e7c28949f9f1fc53be7ca6d4af9f0c6b173159f3e17fe47cf8bff9ef3e118e5bcf8b639af3e2b8e4bcf8be39cf3e2ea653cf84ec98f3e160e43cfbfa79f73e3eb25dcfb18d8ce42db9f0bff26e7c5ffceb9f1fff2ae7df53ccb9f0ce122e7c281cf39f09072ce7c261cd39f1f8724e7c791ce39f08c728e7c5b1cc39f15c720e7c5f1cfd9f0c272f67db80cdd9f17532767de33ced9f0a472b67d1b3ccd9f09d9058351b3e3b5a7acf8b7496b3e3eb26acf8bee92b3efe9e72cf99c894b3e126662cf859990b3eadca7ccf84699733e3da66ccf84e59333e195674cf8fb99533e2e5664cf9b689133eadf61fe8bc67c5c34b19f590f3467c2c1c919f1f593867c7b64a19f1f073067dbd3c819f33913fa7c3324be9f1ec9272d5bd3e3b5a4f4f84999dd3e1666574f846999d3e3da6474f84e59ed3e19565b4f8fb99ad3e2e564b4f97719cd3e6c62534f9b6898d3e3fd2434f84ae8228afa9f0bff2ea7c5ffcda9f1fff26a7d729cea9f64772aa7da93cca9f0a7f22a7c59fcf29f097f2ca7c7b1cd29f15e724a7c5b5ce29f1eaf28a7c77bcc29f1f3f20a7c597cfc9f16df2f27d193cdc9f5d792727c5ffcec9f09bd2b27d4c5ccc9f1f590bdb5193e2ffe7a4f854f9693ef3b25d0eb527c5894b89d4a4fb4ab9905ae49f0c012927c77f4c49f40c72127d7474f89f46b110bf5713e17fe6c4f8fff9313ee21e744f8f7f9513e3f8e644f860b9113e2fae784f8bd79613e183e684f84df9213e2efe704f86af9413e2bbe604fa0479013e18ee7f8f8fac97e3e2f926f8fb1c793e3e8a6a778f8b8695e3efb1e678fa84391e3e101e7b8f988996e3e72466b8fb64792e3e132a738f8ba694e3e6fb608dab1c7c2ffc871f5d0f04cf5f63e8a6a5d8f95d79b63e536a4d8f86359d63e10d6558f8bad9963e1802458f84f89e63e175a598f8ba69a63e134a498f8ad69c63e89a6518f859d9863e13fa418f8afe9fa3e2f565e8f8ff69ba3e3fd64e8f868d9da3e11b6568f8b7d99a3e132a468f8ff19ea3e78525a8f8f089aa3e2c224a8f8b449ca3e1882528f8f1698a3e188a428f85729f23e3e2a5c8f86909e912d91f2b132647db454e91f1ed32a47c2cccc91f16f32247c3464f11f174d2c47c2694d11f08552447c3154e11f0b7d2847c2f84c11f53f7350a5023e111a7f0f85ff97c3eb21e6f0f84cf93c3e1ab25d0ebb87c27acae1f15eb3387c77ac8e1f17ab3d87c7eacb61f0c6b3587c7fac961f1e1b3987c7ceca61f09f13187c5d34861f5f853e87cd6dc2d595d0f93cb9bfdada1f09f12687c5d34ea1f25172a87c5f44ca1f16ad2287c21acf21f0c2d156b5643e8a6a690f95d79243ed2ae4f56b887c7ffca21f5c0f3087c297c821f095f3f07c5d7cbc1f09473707c2d9c9c1f09573b07c5cbcac1f0b6f3307dc83c8c1f0add3d07da83cb41f1fe520db5a83e3ffe4a0f93e382c7ae41f1fff2907d083cc41f3ba7058f5083e3fca7c0f86ac9bfdab81f0c353607d47dc981f09d932075d03e19ee540f8b7e8e8bac81f57f72207c7f94f01f4ff72c07dbfdcd01f1f592407c59dce01f0ab72807c5c1cc01f08b72007c2edcffef08a72ffbd3594942d6ff7afbd9fc9a9fef08773bfbc7d64fdad57f7b1fb99fdeb52e47f7bb5b9efde18e25bf7a26d9afde193e4bf78be49cfde131a6b2ca9fbc32443f2163f785d690fde2e067df78441977de2bc66df78ef1937de2c4e75f7848b957de173e65f78ba6917de2e1a79f79958967de134a69f79847927de2b6a71f7b94387faaa3ef0add30fbd3bdc83ef0bdf3f7bda75cbdef27d1377bc995c772d4ef784ec9dbde95ee56f7901499bdeb5ee46f7b2bb9ebde3eb25514ad7bc7a7cd5ef17dd043b52bde3fca72f7a67b94bde178e62f78ff390bde644a7cf79f3f973de1af66cf78b868815a99ef09f13a7bdeddca9ef0c4d327bc293489ef164d3c7bc2edcb1ef1f59347bcd8c491ef09cb387bc772ca1ef08d3307bc7b4c81ef08b33fbbc76ccbeef392337bbcb6fc9eef1e713bbbc7d44aeef170d33bbce35c8eef34b106565eddee6ee5b778b339adde2e1a4b7785128f2a2e6ef437729bbc22dcc6ef1f593cc950ddebaee7d77bddb955dabaef1f1736bbc7d649aef1ed93abbc2b64fa0d5577a2bb995def4ca6be2a2bbc2eb4f2ef1f592cbbcd8c4d2ef09cb24bbc772ce2ef08d328bbc7b4cc2ef08b320bbc76ccfcef39232f3bcb6fcdcef1e71273bd7654ecef1f512b3bc5c34ccef0a25233bc7b64f4ef0ad92d3bdf21cd4ef29b5253bcaa04e4ef)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f3cdfd40fcb37f47df34dfc2764db7549bf85ff9c6fe2ffe51bfb36b986febd7e41bf8b6b9fafe186a17d6af5fc2ffcdd7f603f275fc30d4ed7f45352b5fc7bfccd7f17c7235fc5ebcf57f0c1f2d5fc26fcd57f177f255fc577ce57f099f295fd1f7cc57f0c77215fc5f24f97f08f92e5fdd2fcd97f1e3f265fc5d34897d74bf84fa952fe6cae64bf8fa29f53a897f0bff3c5fda0bcb17f3897345fdd574917f753f385fd0f7ca17f0c79305fc7ee4817f1f4f3f9fc5f3cbe7f0c31379fc7ec49e7f0cf13b9fc57acae7f1deb339fc7eac8e7f0c6b3d9fc7e6cb67f1f3b359fdb4fc967f16ad399fd27bca67f082d319fc5f14867f0a193e9fc7f8cba7f0d430b9c5b4fe12a64d3f8f2987f8aea7f1dad2a9fc2eb4ca7f0bff229fdf53cf27f1f452c9fc2314d27f1645249fc3514e27f0c79289fc7ee4c27f3b97209fcd65cfc7f1f4f2f1fc5f3cdc7f27d1271fc30c4ec7f1fb12b1fc2c54cc7f0d15231fcf43cf47f0cf12d1fc5994d47f096d251fc27ace47f15eb291fc2074c47f72c9211fc3474f87f17ab2e1fc7eacd87f1fed261fd0924e87f6fa92a1fc316cc87f1e1b221fc5da4f07f09232c1fc203cd07f178f241fc9cbce07f0905114e540fe3cf267deb01fc2ffc807f17ff3fefc59fcbfbf16c737efc5b7c9fbf08353befc2a7cafbf47df114859f7e3fea6dcea3efc7d64f7bf16792defc5f74d7bf43df340952f7e2ffe73df8f5094f7ea00663df8b639729a87bf09f13eefc2ffcbbbf17ff36efc7ffc9bbf67cf3aefd5ebcabbf1eff32efc7f1c8bbf0c173cefc5f5cb3bf17af34efc307c93bf09bf38efc5dfca3bf167f30efc357c83bf6a5f3f6fc3094bdbf1e25376fc254c9dbf1e533b6fc7f8cadbf16fb336fc7bec8dbf09fb3d6fc57ecb5bf17ab356fc31ac95bf0a6b396fc79aca5bf08eb316fc27ac85bf161b3e6fc2d6cb9bf0adb366fc7f6c99bf0b3b3a6fc31eca9bf086b326fc5aec89bf0cdb3c6fc286cb1bf755f346fc78fc91bf7d5f386fc7b54a1bf1fd5306fd9b5c81bf099f3fafc577cbebf389737afc31dc9ebf1f593bafc5f74aebf57d933afcee5c8ebf77d93dafc8f5cb6bf080f35afc32a496bf5f8539afc7d3ca6bf168931afc30c486bf1db106785f57e17fe5d5fa0cf9b57e18ee4d5f8fac9e57aeabf0c012aafc2ffccabf09f522afd4b5c133d795f8ba69657e13e2695f85ff9257e155a715f8fe69457e185a615f8aef9057e132a7e5f8b449797e17fe6e5fb32f9397e133e765fbbec9597ebf0a080eb32fc26948cbf0c553d2fc2154b4bf1e1139275a97eb43e4a5f95d79c97e2f92525f85ff9897e536a425f86359f17e10d65c5f8ef59b17e2eb64c5f85ed9d17e1876545f8f1d9917e3f76445fa0cf9e17e18ee585f8fac9a17ead3e485f856e9c17ec33e505f8ff29817e18e26f9ea02fc3334ff3f0acd2fcfd00cc13e16f9f85d693e7e17fe779f8bff95e7e126a679f8ba691e7e134a7b9f8ad696e7ea33e6b9f8fa792e7ecb3e739f840694e7e10ea639f8f1a90e7e65627d9f9c6b9767e153a6d9f8ade9367ecaae759f85ae9567e16e21f14b2cfc7d2c8b3f0ccb3ccfc234cb33f15d334cfc7d4c933f09cb38cfc23cc679d519f8bbc88bf2c33f512705d65067e17fe7e9fa52797a7e133e6e9f84fa93a7e3c7e769f847c8945aad3f1f59334fc5d348d3f15ad3d4fc2cecb53f173b354fc5eac953f1fab394fc7faca53f0d1b314fc5bec853f1e1b3e4fc2ffcb93f0c71364fc867c993f09f53a4fc5f74a93f1e3f324fc7f14893f0c013c4fc27c4b13f0bff344fd3b74913f791f384fc203ca13f2b13304fcc44c813f270f3f8fc7b4cbe3f3923378fc577c9e3f0b333b8fc5fccae3f088b338fc24ac8e3f67853d8fc7f34b63f178f358fd947c963f1689398fc5f44a63f0cf1318fc7ec4863f0d213e8fc5f3cba3f0c41368fd998c9a3f08c13a8fc7d3caa3f0d0505245947e3b62451fb75295e12f23f0c012c8fc27c4d23f5f85248fc5a24e23f1db1288fc30b4c23f0cf1208fca384fc3f17212f0fc2484dc3f1775270fc33d4ec3f08c92b0fc7ad4cc3f1f93230fd021cf43f15fd0ff15687e3de26a1f8ed69287e17fe721f8fff9487e3daa621f8fea9087ecdae7c1f84cf9707e2bbe6c1f84fa9307e3c7e741f8be49507e2e9a641fa9b79107e93de781f863b9607e3eb2681f8bee9207eafb2701fbbec9407e772e601f84079007e47ae7fef9c7397fbeee1e6fef865493fbe163a77ef8f8e95fbe155267ef8f6991fbe3e9e7bef8b1996fbe16666bef8ed992fbe111673ef8b6594fbe2d5663ef8ad590fbe18627def8bbc977be72466def9b68937be19e275ef8b28957be7c3e65ef8fd8917be182279ef8be7967be171269ef86899029293df08f938f7da0bca3df389730f7dd57483df09f13f77c5f14bddf62ef3777c5eac9ddf09eb3b77c586caddf1fdb3377c2cec8ddf6d0f3d77c33c4b5df16ad3577c76c495df1e753977c5a24a5df586f0eda58bbe180242ef84f89f3be175a5cef85d59b3be3b764cef928b9d3be2bd654ef8ef5993be3f5644ef86359e3be3c3658ef841d9a3be17f648ef8f9d9c3be2d5a50ef8416983be185a40ef8ff19fdbe2d125f6f8be89bdbe14924f6f8bca9ddbe172a576f850899dbe1926476f8eda9edbe18825b6f8f219adbe14ea4b6f8b3a9cdbe682e1feca9b7c3004c6df09f121b7c2eb4fadf0b912eb7c2b74dadf686f26b7c23e4eadf682f2ab7ce25ccadf755d22b7c5f14f2df0cd92cb7c5864d2df0c1924b7d0974e2df09eb28b7c57acc2df1deb20b7c5eacfcdf1fab2f37c31acdcdf0bab2737c35acecdf16eb2b37c786cccdf083b2337c2fecf4df1f3b2d37c5ab4d4df082d2537c30b4e4df1fe32937c5a24c4df0d912137d16ccf8df17d12e37c7fb4d8df0a492637c2d74e8df0b952a37c2844c8df1db52237c3104f0df1e750b50561be172a0a48b437c2ffc90df0c773837c7d64a0df77d93037d5f6480df080f3fd7c2074bf5f1fbd37d7c2eec9f5f17bb3bd7d1c3c3f7557af8bff99ebe3ffe) (ReplayFast.packedGroup 6 0xe9414aa0c7fd5ca831df552a0c367d8a83093f42a0cb605f2835a1d5ca0c2695b2838e414ca0c2d942e29e941c4a0aa5061b3ec94196c0b45031283080178a0c5f75628368133aaa74506ba3a9141e720b85063bbea141b2aab0506611a81418f38bf9061676be418fa8b79062f569e418b7dbb90671aeae41cd20878d39c8309554720c3005ec83174d5b20c2695ac8315ad4b20c5c55cc830b3b5320c5c858c8317ab4320c3105f48308db5d20c2305b4830995062a669063c06ea41857e9129354831ef16520c218d14830bff7920c5ffd64831fff6920e6605248316f97120c7be5448309f96120c77e504831e877e20c361d78831da76e20c5e9d388317977620c30bd58830a2f6620c2cbd18830caf7a20c5abd688309af6a20c2ebd28831faf7220c57c548830bf16220c598d08830d637c20c5d4d70830c356c20e76053083fb817420c3565508309d96420c2b6510831ed97820f6e0560831f376820c243d208317777020cac4d40831ed36020c57cd008317f37fc0c28ad7f03092b6fc0ce6053f031fe177c0fde055f034df167c0c2dcd1f0308d35ec07de0617feb7818fffb5e063dba97818eeeb9e061806a7818fbeb1e0614b2878184f485a63f70316795dc0c27643e6ddb818400a6e0613b2eb81856caae063db2cb818f9ba2e06121ef3818bbbace061522d3819589a4e063da6e3818af9a8e062fe6c3818515a0e0618b2fd81923b8e6037b032c016ec0c21a4b4299d81f2c0bb60613b2ad818512b36063f8a8d818f9bbd606791eb5818fd0b560618c295819c71824bbcb03b98152c0c24bd8b0309bd42c0cb605f3033c8f15d76e60618c2d981b3ab87cdb3303080174c0c76b553030bff64c0c5ffd13031fff78c0fc4056303092568c0c349523030b2570c0c5e1d4303084760c0c219d03030a677f40c315d7d03162f6f40c35bd3d0316ef7740c57bd5d030bef6740c207d1d030a1f7b40c78056d030d016b40c21b52d030a6d7340c5d4d4d030c356340c22350d032baf7d40d421d750371456d40fe405350309d97540c32dd55031f596540c59e5150317c97940ca6d565030c6b6940c21ad25031deb7140c356d4503175b6140d4bd505031e6f7e40c5f757903ec816e40c23bd39031fc548407b20610c6ac8184fab3206122a8c81c980bd206d12ab4818b45b52063d16948186c5b92061716a4818661b120611a684818569be2062ba6b88185e9b6206195698818f39ba2063e56a8818679b22066da288818671bc2061032b0818651b42063d061ea8c840e9405c1030b3b5040c5ead810316eb4040c7fadfe0308db5f80c276dbe0316fb4f80d874dde03db015780dca2d9e03176f4780c2755ee031e155b80c5a2dae03098b4b80c234dce031ed35380c26cd8e030b334380ce48df6033d2b5d80c7b6411eddb01856ca6c063b8aeb018587aac062e9acb01bbc5a2c062edef30184eaacc0695fed30191f087853260309157180c5a2d4603098b6180c2e2d060368957e80c234d7a031ed36e80c2f4d3a0309b37680c25cd5a031df36680c32ad1a030b337a80c222d6a030cf36a80ce48d2a0336d17280d94545ec1a50184d6b14062b5a850186169017bf20317c95c80ca6d5b2030c6b4c80c21add203175b5480d4bd592031e6f4480c318442a1f10185ffac4062ffed1018fffa4406e9fee1018f28a84062c0ec1018593a0406174efe018633af8061acede018b73a780613ceee0185f3ab806102ece018b0ba38062ea6f601861aad8075402d6018446a5806575ee6018be4a9806536ac6018635a180610d6fa018badae806a5eada018f33a680618c2ea0184ec87c9b54034cff6500c5ba514031f597900c59e56403d0016900c223524032baf7100d7f3d44031e676100c5f75040317c97e00ca6d578030c6b6e00c326d3803085b7600c30ed580317c56600c7f1518030ad97a00c7b65680316a76a00c329d28034be57200c804d480336cb6200c269d08031ed37c00c5aad700336d16c00c328d30030c837400c5d3550030c316400c7ed5100317397800c2e95600317a50ed4740062dea900195d7b8006a10ea001b8a2b0006bf9e80018f339fffe13ea5fff84739bffe2e9a4fff8be49dffee82e57ff8ad699ffe18d647ff859d9effe2e765bff84359affe3bd64bff86ad9cffe3c7653ff8bd598ffe3f5643ff8b759f7fe3fd65dff868d9b7fe11b64dff84ed9d7fe2df655ff8f0d997fe3f8a45ffa12e9e7fef23e59ff86539a7fe3b8a49ff856c9c7fe2d4e51ff9009987fe3da641ff85999fbfeb5fe5eff85019bbfedfe64eff8bb39dbfe132a56ff84ea99bfe152246ff852a9ebfe17c20850ad7fd2bfcd5ff778b0bb352bfe12aa72ff84ea94bfe152262ff84ca90bfe10a27cffa252973fe17c26cff857e8295299ff67570f935d3fe97be54ffb87f993fe2dea44ffb6e79e3fe2cf258ff84469a3fe17fe48ff8bff95dfae1ff0bff287fc5ffcc1ff4fbf207fc76e4feff16792fbfc79e4deff0c7927bfc7ee4eeff677f2bbfc8a442cfd677f85ff91dfe3ffe7b7fa83f96dfeaafe6b7f852f92dfe12be737f86af94dfe2ebe637f8f2390dfe128e7d7f84ab975fe2e5e6d7f85b7935fe2ea6757fbbdf8ec1aaaff0bff32bfcb7b48aff0c013cbfc2ffcb2ff77bf34bfdb9fc92ff084138bfc241ca2ff1f9730bfc335c82ff1dd73f3fc5f5cbcff0a37250b5b9fe17fe4e7fbc3f9d9fe3dfe567f8bd7999fe183e467f84df9e9fe2efe5a7f863b9a9fe3e9e4a7f8be79c9fe2f92527fa75d989feda7e427f8b7d9f1fe3df65c7f8afd9b1fe2f564c7f86359d1fe3cd6547f84f5991fe10d6447f850d961faf0ff175334df561fe5d22529cb43fc27c490ff0c4d383fc29341959507f84f8981fe17fe407f8f849fefe3fce5fbf860b9befe2ea651d6a7dfd0f7cdb9d77bf85ff95efe2ffe67bf8fff91efe3daa7bbfb9df96efe16ce6bbf8af392efe186a0c16b9dfc2ffca77f17ff31dfc7ffc877f49bf3edfc597cbb7f0d5f36dfc791c9b7f45353adfc5f54ab7f175332dfc2c7c8b7f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3178b0c7cc562c31fe968b0cebf4c32991618ad6b8586135aa16186668a30382c30a2540b0c7f15fcc30ad95f30c7b65bcc34bc34f30c7a9ddcc30aa75730dc25419cdce618600a3986175af6618b92ad9863e4ad6618452a59862ccee661851299c0b4cc30c016330c2eb50cc3b2617d30fe18574c317256d30c229534c30ca57530c599d54c3161f6530c320514c31f6f7930ceb3c985db2618400b49863de292618fffb898610dea261a26db09863e5e826196a7bf1863d92bc61853cb71866b2e9c619dcbbb18613aaac61996db318644ce8c6193a7bd1863ce2b461858ab51863da6946185a0b91862c66a4618599b11862ca2846184c483043f0c39ca15c30e6185b0c31e174150661861802e86184f8aa1872f42c861861ea218655f6f061865dac1861576d06195d7a41862f56e0618fd5a818612a2c06186a8a01862ea2ffa18b40afe863ecedfa18feda7e8612b6efa18b1dabe863bcacfa19d67a3e8619cef7a1847aade862e9ad7a1855182ed32f430a2573d0c7f154f430ad963d0c7b650f435f4f7dd0c2eb5774344db6dd0c29e537439da175d0c7d9d57431ef765d0c323d17432baf79d0ca6d56743367769d0da4052743565571d0c31ad47433adb61d0d4205074308fb7ed0c353d7b430c5d6ed0cfb4c3f459da19dcbbb6865a9eada184eab36864e9e8da19fbb825dbeb4309f15ad0c2eb5ab430c4d4ad0c2935cb431e4d52d0c2b1d8b4309ef42d0c2efdf3431e095cd0c2c25b343687f4cd0c2cedd343173b54d0c7ced934317ab44d0c7eade3430c6b58d0c5bada34309db48d0c32edc3430ceb50d0c5b6d834308fb40d0cabedfd431ed95f50e5a85bd431fed4f50c3175dd430ad95750ceb059d430adf4750c85dded43083f5b50c7f0dad430af90bd165a861722e6a1867ea9a8610aac6a1852aa1a863f4a0910fd50c7ffd75439ca16d50c5e3535430cc77550c7b9d554308d76550c2abd15431eef7950c32fd65431dbf6950c317d25431fbf7150c30d545431f0d6150e728505432baf7e50dc51579432afb6e50c2894bf659ca18f78bb2863b5aaca185d6b328610c68ca185ffbd2862ffeb4a18fffb52861a4694a1fc10b92862f1aa4a18fc6b1286109a84a18471be2863e8eb8a18663b628615ce98a18f73ba2862eaea8a1846bb2286155e88a18577bc2863ddeb0a18b9fb4286117e90a1865fb82863d7ea0a18adfb02863b7e80a18ef8bfc862fe2bf2184b1b7c8618be9f21b701bbc862ea6af21861ab3c861ab28f218512bdc863b8ab7218be2b5c863f8a972184ecb9c8615b2a7218f6cb1c863b6e87218b47bec862beebb218b3cb6c8656269b218f69bac861256ab218446b2c86575e8b21a843bcc86e28ab32194dab4c8618d693218435b8c861736a3218b2db0c862eb68321861dbf487cc42bd21856eb74865b029d218501bb4869be2ad21e210b348616e68d218bb9bd48619beb5218469b548615a695218ba6b9486611aa52184e5b14862c168521859dbe4862e76b9218bd5b64863f5699218b7dba48619d6a92185fdb2486818e89218ff6bc48618bab1218baeb44861aba91218601b848612daa121ac79b04863e5281218649bf886a30abe218641b788617b29e2185a7bb8861372ae218402b38863c728e218ae7bd8863f52b6218542b5886e192962185689396bcc431dad5310c2eb58c4394214310cc235f4430b3b5d10c5eadb44316fb4d10d4bd5d443089f5510ccf25944336cb4510d37c5e4430b735910c780da4439a414910c234dc4430afd5110c33f584431fdf4110c272df84358f35e10c7f8db8431fed4e10c27d5d8431f435610c588d98430c5d4610c7c8de84315cf5a10c25b5a8430d831f016508619bee421e210a90871c825a1ce210c227d084333c925957e0861002b8218ed6b608617fe98218bffba0863ffea821fce0b20863f9288218414bc0861852b0218514b40863c0e90218683b80861a4ea0218b93b00861b2e802185cbbff0610aebfc18f2bb7f063eae9fc1856bbbf063daeafc184ebb3f0617ae8fc18febbdf06106eb7c18ba9b5f06186a97c18446b9f06575ea7c1f9e0b1f063d4287c18512bef0613b2bbc194dab6f062e2e9bc18635baf0618c2abc18435b2f062eb68bc1ad0e8295be7830ad959e0c7b65a7830a9749e0c225dc7833e5751e0c27658783171741e0c59e5fb831de95ee0c2dcdbb831f734ee0c234ddb831ed356e0c26cd9b831df346e0ce48deb83d5c15ae0c5f7477c5d5c1856ca57063db2e5c1854ba9706c82ac5c18448a1706130a0c58fce0c76b5738308636ce0c2ffd338317ff74e0c7ffd538388c164e0c59b51383087d78e0c31f563830a7d68e0c79f523831f6370e0c271d43831dc760e0c779d038317e77f60c575d7d8315af6f60c5fbd3d830abf7760c2dfd5d831f7f6760c31fd1d831e5f7b60db80d6d8317536b60c30d52d83a8c17360e1b054d830b596360c2b641b1d86c185d6beb06111abac195d7b6b06a10e9ac1b8a2bab077182aac18512b2b063b8a8ac184ecbcb06536ab2c18fdbb4b0618d692c1b3d9b8b0610d6a2c18badb0b062fba82c18b4fbf306b43abcc1c720b7306611a9cc1859dbb3062f56acc184edb33062df68cc18f01bd30615fab4c1867eb53063fc694c1ac79b93063fdaa4c18516b13063eba84c1846abe3061b2a1714dc60c2b75b1833d014c60d9ecc3f6de8c18664959cb518316796460c27643f6d88c18ed6bc30610c6b0c185ffb43062ffe90c18fffb83075482a0c18f36b0306120680c18681bfd061606bf4185b1b7d06104e9f418513bbd06142eaf418f0bb3d06186e8f418437bdd062c3eb74185dfb5d0611fe97418fd6b9d0618daa7418b7fb1d063cfe874185afbed06dc06bb418ba9b6d06186a9b4186acbad079682ab418b3c88a3b96830a2545a0c7715e68309d959a0c2b65a6831ed949a0c29ddc68344db51a0c7e3d86830c0f41a0c7b25fa83088d5ea0caebdba8350874ea0dc515da8329b556a0c31ad9a83086b46a0c5d6dea830bdb5aa0c30edaa83) (ReplayFast.packedGroup 6 0xc674b28c5b9dcca382a1068b699473942c651d528a1946124afa518423ae94614ceda518b17a69462ddeea51c1508247b54a39ca16528e894514a31e777928c2edd64a308a76928c2add24a308b77128c5c1d0541a251ce50b0947132282518537bf14610febc518f13b71461a3e9c518493bb146162eac518b37b314619fe8c518affbd146a10eb45195d7b5146e28a9451a26db91463d92a451853cb11478f228451856ebe1465b02b8518bcfb614790a298518befba1465a9ea8518f6c8583b90a309554428e7285e0a3174d5828c2895a0a329b54828cc235c0a30c6b5028c2ced80a3173b4028c30edff231e3b5fc8c5eadbf231fab4fc8c5baddf2309db57c8c33ad9f230ad947c8c313def2335cf5bc8c7b65af23160f4bc8e3645cf2315f553c8dff3c167dc791ce50a1e463db2fb91856caee46144adb918ee2a6e462c1eeb918627aae46536acb918635a2e4610d6f3918badace476b22d3918bcfa4e465a9ee3919b3ba8e46d202c391a3d5a0e46e216fd919846af6461676dd918bd5a76462df6ed91c6c8ab6462beacd91cd2082cfb1b231e717ac8f1d842ce1b5918600b5646175a9591ae8eb9647d322a5918ff6b164619fa85918ad2be6468d62b9918620b6646118299918ba687953d32309a554c8fba45932317650b8a626471122f191ff48ac646188ed1918b33a46463c5ee19184f7a864612dec1918b5ea0646b81a30ceff48c27c57d23ba916f48c2a253d2316f9219b7ba462e9aae9184d2b3a462b5a8e91859dbda462e76b6918f9db5a462f5696918fd5b9a4618d6a69185d5b1a462db686918badbea471c820a94dd48c27c5b5230bad4d48f9245d5230c4d5548c793595230ac74548c7825e523687f5948c327da5230b3b4948c5cedc5231f3b5148c5af5852317ab4148c7eadf9230c6b5e48c32edb9230ceb4e48c5b6dd923175b5648c23ed99231ed94648e5a85e9231fed5a48e5245a9231fc50bd1652464ffe0bacf248c3005492309f16248ea245092309517c48c5d45712309676c48c28953123174d7448cb2c471ada891e150b2246b76e1646c448e7285e1231fe55848e2785a123d6e14848f9b85c1231dad5048c218d8123eb114048c29f5fe23167d5f88c79f5be231dc74f88c5f9dde2315af5788c5fbd9e230abf4788c798dee23e8c15b88d136dae232baf4b88c57d5ce232afb5388c28fd8e230ad94388c363df6233d375d88c7b7db6230a254d88c7f149785eb1184f8aac46175acb11c288a2c461512f3118f17acc4610ded311a26da4c462beae3118457a8c462e9ac311e288a0c463e5efd118fe6af446195add11859da74463e76ed118bd5ab44618d6cd11865da344611f6f511957dad446144ad5118fe2a54465342e5118fd1a94463f863b0ce288cb53c7b8985118600be446175ab911d088b64462e4a99118452ba446188ea9118b33b244613de89118b0fbc446a10eb111e730b44463ede9111a26db84465a9e740ed088c3005822309f14088c2eb5fc23a6115f08c7785bc230a274f08d8eeddc2315f55708c5d1d9c23174d4708c7b65ec2308875b08cb53dac230b474b08c7f35cc23e8110656698472422c611f908a18478542fa1185dfae84615beda11edf0a684613aaea119dcbaa846118aca119c91a28467242274ef908c27c564231f096908c785d37c1921184f8b88472822a211c108b08463e1244dac108e7285f82382a15e08c27c5b8230a4d4e08c7935d8230b095608da1fd98230b3b4608c5eade82316eb5a08c276da8230ad91d606504613e2e41185d6a90462beac411f008a10478542f8118526ae0463c9ad811b43fa6046107ee811859daa0462e76c8118bd5a20463f56f01184edac0461976d0118b6da40464f0e27cef008c3005402309f16008c2eb5002309517ff0c35457fc317516ff0c339d3fc3174d77f0c7f355fc30cad67f0c2ced1fc3173b7bf0c5ead6fc31fab6bf0c28ed2fc30cbb73f0c20ed4fc3177563f0c76d50fc30bb57df0c5b9577c3179d0ff676f87e7c29be1e150baf8689b6abe18fb3b2f865a9e8be18f6c82a9be7c309f159f0c2eb5a7c30c4d49f0c2935c7c31e4d51f0c782587c3687f41f0c2b7dfbc30b3b5ef0c5cedbbc33b974ef0c5eaddbc31fab56f0c899d9bc30cbb46f0c33adebc316db5af0cabedabc31ed94af0c77ddcbc396a152f0d09258bc31fed42f0d36cdf3c30ad95cf0c5f25b3c30af94cf0d336dd3c329a154f0c2ee593c308230ee7627863de2f1e18ff8ac786118ed1e184e3a4786104ee1e1bfa7a87866722c1e1a26da07861266fee18599afb8614f2dee18469a7b863da6eee18f6cabb8615b2cee184e5a3b863ee6f6e18f83adb86fc020c86eb70e72852dc3bae17370c5be54dc30d876370c5e9d0dc30a2f7d70c32bd0541bae1ce50b6b87e5c29ae18ee3bab862fceaae18ad7b2b862fde8ae1855fa0a83e5c308015970c3005a5c31ef14970c27c5c5c31fff5170fd68585c390e14170c2e05f9c308895e70c289db9c363bb4e70c7b25d9c30a795670e538599c30b474670cd65de9c33b975a70c2755a9c34d91563065387d1c2e4e1957da93861976c4e18b5da13862f56f8e18635ae3861676d8e18f7da6386144a9160f470c289551c31fc56470c2b6511c34bc37870cce9561c30a876870dc2542e8d90e1d330b838612aaa0e1dfb0b03863c2e80e18437bfd862c3ec2a0dfb0e6d85bec344db4fb0c7b25dec30a7957b0cb5359ec335cf47b0c79c5eec316715bb0e9d85aec309dd4bb0d7e45cec347ab1ee269d867b8ac761a6f8a1d86acaafb61b480aed8616e6db619cb59f05b36c30c0175b0c27c556c3ce6165b0f0a8516c30d5179b0c2d4566c3168169b0d136d26c31ec971b0c29e546c3c16161b0c2b7506c30c3d7eb0cabed7ac30cbb6eb0c2aed3ac316bb76b0c5ead5ac31fab66b0c31ad1ac30b3b7ab0c5a6d6ac30a5b6ab0c7bed2ac3916172b0c2f154ac3082562b0c2b650ac31ea77cb0c33a572c335cf6cb0c7ae532c31e7174b0c59c552c315a764b0c7ea512c3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9255e38c319db8e30a2f3701671c73942ec71fc80ab1c788e2cc71868ba31c614de6e02fa38c581d68e30d876a38c211cdc0594718593b91c62f2ea471862b9b80b88e32afb4238c2895f0e31fc539216e1c63f92d8718683a61c62e4ee87185cbaa1c610aec87195d7a1f0310e30bff7838c5ffd60e39ca16838fbec520e31fc97038c341d40e317276038c2e5d00e308577fd8c2b5d7f630bd76fd8c58dd3f630c3541507bec62ffeafb1e5d8b3ec7b7628fb1e8e8bdec618feb7b18f3fb5ec62d8e97b18f63b9ec613cea7b18af3b1ec62dae87b18b57beec63d5ebbb18af7b36c3b7630bff4dd8c5bfdd763081f55d8c2dfd2761cbb185ffa2ec62ffef3b1ce50acec613fed3b1e8e8835fb27630bff71d8c5ffd4763f5b161d8c59fd076316c77ed8c7b1d7b6309e76ed8c579d3b6316d776d8c5abd5b631eaf66d8c77bd1b63173f2cec7d6c6175ab5b185ffb56c7a3a295b18be3b96c63f8ea5b1840bb16c6182e85b18bebbe6c6175eb9b18bd7b66c6183e99b18f5fba6c7a062a9b18ff2b26c78a6289b1856ebc6c61546b1b1854eb46c63d4691b186acb86c6175aa1b185ffb06c7b96281b1863bbfac6127abeb18ff6b7ac619769eb18b5dbbac63d76aeb195d7b3ac62f568eb18635bdac614d6b6b18f6ab5ac6cdae96b18fedb9ac61676a6b1860db1ac63df686b18bedbeac62bbebab19847b6ac66b2e9ab184f8baac617feaab18ba6b2ac63f068ab1cde8bcac62d5ab2b18ff1b4ac63c7e92b18f1ab8ac63c5aa2b18632b0ac62d1282b18f0abf2c6154abcb18be8876d3b9630bad4e58c5ba5d963c3315658c7fb599630c5d4658c2d75e96317c95a58c2ffda963bf314a58c272dc9633b975258c234d896315df4258c2dcdf16366d75c58dfd2db163308d4c58c2cedd16317ab5458c5bed91630bff4458c7e0de16316435858fd345a1631fe34858c7d3dc16308455058c5e15816308794058c5e3dfe637de30be76fcc617fedf318fc1a7cc7dc62ef3185b9abcc777a2cf318469a3cc62bbef7318ef9adcc62c56d731b36ba5cc6fe96e7319846a9cc61676c7318bd5a1cc613b6fb318b7daecc7e9a2db318ff1a6cc6190aeb318429aacc61526cb318422a2cc62f0af3318b6aaccc61806d3318bc7a4cc62f9ee3318688a8cc63f520958e198c76b506630bff7e98c32ed7a632baf6e98c5ead3a6366d77698c2eed5a6315df6698c76f51a633b977a98eef456a630c5d6a98c25b52a63a5317298c590c3e9da531843c8b33b8a631dad4298c2ffdf2630a255c98fc0c5b26366d74c98c577dd263a6315498c7d6592633b974498c899de263bbd15898ef8c5a2631db94898c7de5c2630b795098c206582631fe94098c7d3dfc633b870be76f8c7dc62de318ba6a78c63f069a30f718c76b55c630bad6718c2ffd1c630c437b18c590d6c631fed6b18c7d3d2c630c5d7318c21e4799da63185ffb18c618ee8631867cbe8c62e9aba318fc1b68c758629a31865dba8c62d76aa318bd5b28c618d68a31859dbc8c62ef6b2318f7db48c69e7a16acc918c2995c4631ffd5118d36a5846339234118c56cdf8630bb35e18c2b4db86315d34e18c312dd8631f8b20246b0c6175acc318621a30c63f06f4318ff6ad0c77062d4318ff1a50c63b86e4318bd1a90c62ef6c4318bd5a10c61756f8318ff5a20c370631efb6c18c57ed30630c6b7418c79ad5063086b6418c286d10632e912fbe7c0c6575eb031857ca5743a0630bff4818c267dc06345355018caebd80639fd14018c2895ffa329b55fe8c31adbfa3175b77e867f46d51a0bacf7e8c2eb55fa30c4367e8fa6443fd98fd184f8bdf462e9ab7d18b56b5f46185a97d18416b9f462d12a7d18ff1b1f46110a87d18649bef462f2a4fd8dde8c2dcdb7a3396b26d966f462e9aebd18fc1a974357a30bff65e8c7e8d17a3177b79e8c7ded67a3b5d169e8c5ead27a31fab71e8c7b5547a366d761e8c776d07a3083b7ee8c577d7ba31e356ee8c31953ba3359776e8cee5d5ba3226766e8c5d351ba315b57ae8c2a943c29b5d18bbdb5746531e08facae8c310dcba31f831696697463fc6c5d1841685ab30ba309f17ce8c333573a31efd6ce8c5ab533a30c9374e8c30b553a308850b44727462f5689d18fd5bc7463bb6b1d1841d8c703a3a309d948e8fea85c3a30d5950e8c2eb583a31fff40e8e7285fda39cd15f68c27b5bda315ed4f68c25f5dda30d7d5768c2f8d9da317e34768c2f1deda31fe75b68c257dada30aff4b68c30d5cda31f0d5368c28958da31fc54368c7b65f5a30c015d68c5d35b5a315ad4d68c2cedd5a3173b5568c7ced95a317ab4568c7eade5a30c6b5968c2eada5a30ceb4968c5b6dc5a31deb5168d8bb585a30a554168c2305f9a30c415e68d0f95b9a30d21067867347a9a2ecd18593ab3462f2eccd1862ba334619ae4336fa68d63cd69a31f8305d175346175a94d18fffb93473942a4d1daa8b1346120684d18b81be3463e06b8d18441b63462bc698d18ef1ba346184ea8d18b13b23462c2e88d1848bbc3463f5eb0d1850fb43463efe90d18bafb83463bfea0d18b3bb034689b680d1861abfd463d92bf51853cb7d463e1a9f51c1a8bbd462d7aaf5185cfb3d472ea28f518412bdd46611eb75185d1b5d46728a1feacba8e8d45cea37f4b53a8c2e8d8ea30b7943a8c7f3df6a36a495da8d0795b6a30d3f4da8dd05dd6a31fcd55a8c5d3596a30c6b45a8c30ede6a31e3b59a8c2ed5a6a31f7549a8c7d45c6a30931053868d4617bec35196a78e95b06a32a7f7ea8c268d7aa3177b6ea8c5ead3aa31feb76a8cc23d5aa31ed966a8dfd2d1aa30a0f7aa8cb53c17bdb5518fffb554739429551cf28b954614bea5518f2fb154616be85518f23be546128eb95186b3b654616ce99518597ba5462e5ea95186b7b254616de89518fafbc5463d6eb15186c6b4546760e91518f6ab85468a6aa1518beab0546163e81518fcfbf946772ebe519133b79465d2e44dacf28e7285dca30c355728c22359ca3a6514728c7945eca316075b28c2e9daca3) (ReplayFast.packedGroup 5 0xc4099133a1026e802f809d29891acb701387f16c04c5f2530130bad7404e3fc550139ff16404f402510131fed7804c35756013f7f10fd174026197690098b5db80261376a0098bd5b002618d680098f35bffc613d6bff1860db7fc62cd64edccff8c2ffddfe3e37157f8c31dd9fe3226778f863fc61746f7f18bbdadfc615f6d7f18bd5a5fc63cd6e7f185d5a9fc63fd6c7f18bf593b730fe30bff7df8e57c577e30ba36df8c5ded37e31f7b75f8c23ed57e317ab65f8c7ead17e30c6b79f8c2ead67e31feb69f8c776d27e316fb71f8c786d47e3083b61f8c2fed07e31f3b7ef8cc23d7be38fd16ef8c78fd3be31e3576f8c31955be30bff66f8cba451be3230f7af8c31dd6be30aa56af8c899c3c2995f18be4b97c6175aa5f185ffb17c7d6e285f1863bbe7c644ceb9f1f8f8b67c793e299f186aeba7c63f86a9f1d5e8878fb93e30bad44f8ffdc43fd9f1f18ed6ac7c617fed1f1840ea47c612dae1f18532a87c63c2ac1f18552a07c73de2fef18611afbc62f9edef185dc8c93b3de30bad7778c2ffd5de31e3f6778eaf451de30c9d7b78c5d356de384f16b78c2b8d2de3a4f17378c5ab54de3caf16378c5ead0de31dfb7d78f35c575e3333f6d78c203d35e31f4f7578c2ca555e30879040c72bc613e28af185c8bcbc611b6b2f18eedb4bc6127692f184cab8bc63c6aa2f18456b0bc6461e82f18504bf3c63e92bcf1841db73c618769cf18fd5bb3c618d6acf18af5b33c615d68cf18f6dbd3c62ff6b4f18678b53c62caa94f1e6b8b93c610620910d278c2ced89e3c9d10b9d613c761e2f8f18bd5ae3c63bb6d8f18b7da63c63c6ae8f18ff1aa3c6461ec8f18bc9a23c61076f0f1925885ab361e31fdb6878c2ced21e315b57078c5ab541e31e356078c5e4d01e33bd705ed7fdc6175abf71865db7dc62d769f718f5dbbdc62f56af718635b3dc614d68f718fedbddc61676b77185ddb5dc62ef697718efdb9dc61836a7718f7db1dc62fb687718fd1bedc63b7abb718b4eb6dc72ae29b71c2e8962f3d6e30bad55b8f8dc596e32c5745b8c5eade6e3177b59b8c7e8da6e30d5d49b8e75c43fd9e3718ed6a8dc617fec371840ea0dc612dafd71866caf5c62f1edd718548a48c33ae309bb76b8c79ad5ae3166b1748735c6199a8d718afe9b593eae32baf5ab8d421daae3b5d172b8655c63c6a230ef2b8c2be54ae30bad62b8c7e8d0ae30ba37cb8c357572e31fed6cb8c327532e3169d74b8c5f2552e329b564b8c31ad12e30bdb78b8c30ed62e3be7168b8c333522e315ad70b8caced42e3173b60b8c7c1502e31fab7f38c33ac818dbe7184f8b79c62e9a9e718adabb9c689a6ae718f2ab39c63f6a8e718f1abd9c61092b67185e1b59c6962a1fe2cb38c2ffdcce3ba715338c205d8ce30bd74338c2ebdf4e3081f37016e9c6186ada71dc38a69c728e2ea71fa38aa9c7f8e2ca71c938a29c784e2f2718b7cac9c6174ed2718b179b80b24e31e517138c5e9d44e30a673701709c6575e8271b8a2a71c3f8e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa8898b9fb22262cbe8889acec835fbe113fd095844f3c25a113c0894844c7ffdc1131e575044fbc25d211c08985ffa02263ffeff09e8e8afc279762df0986afa7c263e1ae908f784e72855e131f0d0b1b73c2739428f098f50bdc27a612b709c684b5c277612970998bbb9c2617fea709fa38b1c2724e28709c338bec26186adb08dd84e728441eddb09ce50a6c276612eb09b701aac262df2cb098537a2c26791ef3098f5ebb603661309d9100774c263ffe93098f2fb8c261acea3098f2bb0c26165e830986b79400bfa130bff5e84c585dba1308374e84c7ebdda130a1f5684c7bfd9a136e0368e863427d212f5098f50ad4270a12d509cb38a54262dcee5098faba9426195ec5098b779b80b0a13087d7c84c2f9d721309d76c84c26bd32130bef28017a42617fea909f884b242613ae8909e8e885dfbe2130bff5884e7285a213b6094884c7f25c2130d075084c5c9d82130b974084c215dfc131f575f04c2f5dbc1316374f04e21c5dc130c355704caebd9c13b5d14704cabedec131fc50fd16d82617fed609e8e8a58279762e6098b7fa98262f8ec6098fe3a1826102efa09860bae8262faeda0985d7a68262f5eea09840faa826183eca098f5fa2826137ef20985bfac82710e2d209fab8a48263daae209a29aa8826cdaec20984cfa08262bbefc0986acaf0263b5adc0985ffa70266b2eec099dcbab02777a2cc09dc04a30263b72f409867cad0263ef2d40985bca502618eee4098fa7a90262f9e) (ReplayFast.packedGroup 3 0x58c4c2ffda31317ff48c4c7ffdc3139ca150c4fea258313514d40c4c31fdfd130a7f5f44c59fdbd131e7f4f44c25fddd1316c75744c7b1d9d1309e74744c579ded130ad75b44c5b5dad1316af4b44c7abdcd1315ef5344c77bd8d13173f4344c7cfd9111fa8985ffaea262ffeda89e944a6a27b912ea898b7caaa26174eca8985cba2a262c5ef2898f57aca279a1217aee944c2ffd251317ff7144c5b9d45131f576144c32bd051316ef7e44c7cfd7913cd0904df7722617fe9c898bffbb2263ffeac89ce50b3227e1128c89863fbd22614feb4898b3fb52263cfe948984bfb92262d8ea4898f63b122613ce84898af3be22615aeb8898b6bb62262d5e98898af7ba2263bde))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b76 : f 76 = true) (b88 : f 88 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b119 : f 119 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 153, 177, 193, 213, 238, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 76 ||| neg 88 ||| neg 96 ||| neg 106 ||| pos 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 153 ||| 2 ^ 177 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 238 ||| 2 ^ 251).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h177 : (2 ^ 177 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h238 : (2 ^ 238 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h153, h177, h193, h213, h238, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b76 b88 b96 b106 b119 b125

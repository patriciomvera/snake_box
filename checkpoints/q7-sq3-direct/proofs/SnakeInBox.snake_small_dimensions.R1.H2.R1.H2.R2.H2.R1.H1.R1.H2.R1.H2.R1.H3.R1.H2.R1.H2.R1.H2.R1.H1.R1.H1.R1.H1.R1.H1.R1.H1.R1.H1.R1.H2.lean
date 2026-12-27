import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))))) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)))) (.fork (.fork (leaf 88520417976457) (.fork (leaf 114908697043081) (leaf 114909770817677))) (.fork (leaf 114909770817673) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84628054144109948558278664))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770711055)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 134702322458773)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042021381)) (.fork (leaf 125907840344261) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 44535523106831) (leaf 52232104501263))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 53331750412361))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 51132995624981)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141452438435198677238186132) (leaf 1761367)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653084887) (leaf 135804250415255)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 139103053717709)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010313297) (leaf 53332555735073))))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727731888189) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4342103))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4522429)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4456921))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 14698332214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x593016a0152c8fff2936219a40cd40cd6066b815380aa20aa7055502aac8bac45f825f2117e8a54a8eaf03ac81e281e2e079003c883c9c0f280f2b479781e600f34958809e6a1b191b1c86c94338019c80cec0680035881ad80d140d0e050702c6c92acc35602970302c867ed2a745af0ec103c743ba9a4e717021ffe526e2950b17287f7c2c6ca52cca4c22fd8fb648ba44a5c22e6917e40fc4434e97cd0fff03fe03fe80edc0ede07cf03ee81f7607f207f303fed71c413cd574290d850d8c8d8e4364a19c00ce40676035881ad80d140d0e293c1016c1df68b5e1d8207ec87ff82d6c0b6007ec477da996d7c0685c61f118f89120cc3ffc86da1fe2090c8c8b47ff947f514be0530053301d081d0e0ebf03b083c3c0f1207c407c501f281f2e07cc03e723e7c0fa0048a03249481d18fc0a0e058d94800152c879c4294107e41f1c8a9645cda19198c3c0bfb2919215500a040501252e83d391eb68eee42260309c0968376a1d30292090be2061a0b75a92680bc846212e0b522c466fa19c019ec0d2a06bdd21c9c71948790ce006b91a5821aa10d528cea033b036280d24064244dd218a91c9c34780d4d39da17348fff066fa33ad42d88670033b021a81a2c0d1e06c3035dc088c06424320a18a8175c8c1e05ef813a8363826da152cc5fa47d3212c019bc0eee450751ffa3688f8ea0fc93c247c74121919168fff28e622d9816ce05b405b501d281d2e076803b503c780f200f9607d701f601fbc0fdf03f923f9c0fe80a9668efa2a980aa80a0e28e681e81163707e28ba48b96435b235bd0ce00ce706ad02a5917348a0e28e681e810a50435361a222f7817b60b1b0b1146d11f8f0a9647ff941d10a440aa6289581ff01ff40e9f03a801db81dbc0f2a079583e781f740fbb07f303fbc0ff007e668c683fed992e8fff026c946a01df6d1ab28d6a303a02ed0175714b318a163438e2058f405b87ff811f899a007ec443d02df8a33a38a5025a12944992d31ce163438e2094f8d6657bc0b53c1efa0b8e80d6c8ce70338035a80d540d5a03631330e66942a591ffe0c7e0294814a0149c0a4a1beba3d1d0f7287c25c5282e6917368fff025a021e8a2a08b1a1c14ae388253e4760035b235b96a783df423d8219c00ce424c10355035680cfc514b42c081b890dc8c98006cb8367c0fd893ea06cb0372c0dd40e36072f81bc808f24a8d1b72a2eb90bd40adf02ef24d310bc8061604dfa26983d950e64494c4a5122aba17e017348c8b47ff82c6c2c66b53c1efa0dda48d60b8e223b001ad91adc8670033901aa81ab406c6033f01604930007ec49f5011e4951a090645d7222fc15be4d60431490dac92ec2a5917368646688922ee817760c46031303138189e0654065501d481d4e077003b903cb81f7c07f921aba14a01f9e8f4a428302c7e5c0c2a590c8cd0fd465703a580e980769076b01e440fb207f003f883fa88b868c7e029401f910f428506242aa2c6a58a42a59a12450b42877218201d34074e076b83b681f340fb707fb214a00f448506957350df03ff117588bf04be4077303fdc0fc20fa703f103b9c0fd08a0e23688f2a47a5c2a590a520528286c239b81d8e4d1a1d9738a5286aa3a1a85ad433d10fc0736074583a6c9b401cf2a18c50c8479303ed80ff44a46058dcbd0a860a1dc65c7c39d80e8c0ea603a422c7e5e1d42f91f7e47330f494b91285db1d0879dd42e1163447f8837b4b1403c602c6e5dfc2c6e5e541005152c8b9b425c012e412ec0e7703ac81e280f348f1a4294814a014940eea43c0a3c390a0c090e4a4382c7c096809bf46efa1bc51b2e06ce06e5837e81b74045949e90126112aee08618fc0cde22fc12f907db28eaf03c503c5c1e4e0794079782bb8141c405d24ab23ba910f40c0b025a10cfd16bc078e458d92f8d6b328b1f035b219c016fc0ade73030486454b22e6919168fff2694a12b812bc095f0258015400aa8504d46230189018940751076f81dc41e5e07d107f501fe80ff8877e4248228380d088d0a4338019c81b0c06b40ba101ff919bc0a5e112f117107ed412191ffe4e75274c1409112d4073a075781e281e2e079103ca03cad0f30079a47752e0b409208a0e052f01a111a148d0b4343219c00ce40ce70675106ec0d6c0cfa06ad81ad00d580781460590cfd16bc078e458d816067fbc12191ffe4fe307fd03a7c0ea0076e076f03ca81f3c0fba07dd83f980ff00ffb477da124114bc068446852342d0d0c867003390339c19d40d1e035301ad819f40d5b035a033981aec06ac27faa2c681ffe4f9202c083d1d10f44ff703f622d7a298c10019da0322e9fe60b1b9fdf0fff1c52a141081443d5e321c04004645a3ffc81720f47443d01f990b0224a6220693b403f641001090c8b9a67e293ebd12d604b6039c839d81d5c075803c403c581e3e0f26079701e650ee88490466f0283814bc06844338034789f9026200f1905f80605826d83c04100117348abf02b0015841d140746076301d901f160faf07db03ef80fc28778466f0297825e20b1b23a192b050bf04bce9db0242527c9a22d81cdc0760076381da40ee00eab477322978141c0cde27ca2972d1c6c871c471da365c0d9c06d106db837380da016651b5b8ecb93100ecb858dcf91a16204868200a2439141c4f7a420882218110e0496049703a9c1d5487385c1f2917c1b6e86de46cb81b441c6c0e5f03940972c27aa1d22090c890e432333d5516d60b6f074b03b580fb20feb07f723bdd09208cde052f034290d0c867206750356c0d584f5720ea01e8510f416b50eca01f9194be0581216f81fa916bc39aa1d563e388605907503d0d3d110e6c0e86074581d481cde87545bb5029789e8aa5cb471da1b440da0166525328e8f93100e8f8243224390c8c8490494f81a111a148d0b4343219c00ce40ce70675034781ab60ce606bb01ab09e2e8a67029a01d880f8c07d20777a3e9d14bc0cde055f238190e088e0a46cb81b381b3e0d96071b01bc41c9e166512e5818890c42ca4720ea0f3aa78221f800fc48779466f029788174079e4a440302c867e8b5e03eb2160616fc89b94b968bfe253728eccb32d07509de8076607e781de90fd08581079f2dda82916218e0605898880c428fc6461538f18200a24399dd4845e045f01dc81dce87564a528297a48742e6d0c8ccee24313031381ffc8f4a466f3db9a36883bad1e96948b1bb5098810bf025cb5a58210c253742c6884064df1058f83e3c0fc80faa07e5cec49c78a2df815bc05c942c4a4fc10cc20c2e06158fedd113e884a275f0b1f03b310854090c849060ea03f3c1d1e0486424821a111a148d0b4343219c00ce40ce7067501ad819f40d5b035a035fc0d58058103bd21fa11e7c948b066f0302c10f4372209f383f190b928ade1c78a4fc10b128c2e06158227d7bf84ebe17348fff02ea02ea80c100e9a03a703b5c1db40f2707cd01fc01fde87f907fb21df183e68a0e066f01a111a1686700673834780d4c0ce60cba139e80f448c0b85770b1b1c7190aed0bf01ed213750b9a47ff831f89cae85d405d5018201d34074e076b83b681e4e0f9a07db81fc01fde87f920f9a28381f9486844685b1b440ce00ce703d1234780d4c0ce6058dc61c824323ffc9ca00e9f03b703ca81f75392a090cce4044b501ce81d5e0f17024821a111a168d0e43380339c0cec0d8606bb01b2626a5367816360400424322e699c4e4e1e44b5812d80e720e7603ac01e201e2c0f1f079303cb809208a0e0342219c01a3c078c6368913f03c0410011734856002b083a281014080e1223a498034241219173686466701a177019560656074d83a781db63827024821a111a168d0e62ce019c019ce06762523036181aec06c926cfa3f2d0bf00b1f944504014243224399be08411043f02218110e0496049703a9c0e70b8250248316701cf49486251822c7c3a4537b91d170f8e08008486450710f8d10fe04400220811080e6c0e86074b01d481cdecda0039e329041d1e8b1f230f08e6847cc376a05fd936c8431c190e1310337040c848641462b11a891cfc867026ac234a81b1c8d8f6469819c819ce062046ad90d1118549a0217348b9b46c32361d0ce0067206ad01ae41a5648d30310230a80be2109d52d616eb85cda156814ac052c03a0239f918ac2548467381a580d303df62469841b81cf6873e4b83b25b9d3051b44747d29bc5cd41001090c84090205022d8116e08bb0246039b80ec00ec703b481db00ee00eab450702c6c1d968b1f236888f988732376a03ad3290417f64d7312bd935dc9754064242cca36191b148ace0338033a80d7206a83f750c56075d214b0321d356208604a6c26b6019099aa88c5602960eba86c32361d0ce00672035501ae40d8c06b202c09358118ac4d581d750b9a4645a16650b3085780567016e486d84976191686280314934c064f42e69191686424320a18a00c540629062b10d481d748ece6698032791b1c8d8f4364219c819ce0cea06ad90d110d580adf063582f6c0b02075e484ea11e411360906422ca11a4119e0db746cbc98c8323219800b820caf42e4a184814f4983a08008fff268c2102408140e6e075783b1c1dae076e476f917ed16360ecb65d681d690a0d233e090c8fff25c5934210ea20f2f03fe317352e848d864362219c019ce068406b782c6e323c3ffc99f6896a039c81e200f240f260795317e118fc078c5bc48283a58a43ffc97c445d625f2130c81dbc0f2b07cf03ee81f760fe607f781fe01ff6ccaa458d0e388253e4cab077da297899bccce3217f87ec85af102710abc24614b35440b87ff83d1d99a007ec5accaf7810d6c8ce70338035d80d544cce05cd2dddda5842d788b9302726b32bde0435b2339c0ce00d6606b501a100d540d5a036301001090c8b9a4645a160416fc0ade24c02162525bac73402bc82f58102cbb01441502efc0b3485ba02dc81241193c84a40330bfb79e00a60da1d0b329d7952e29615dc0fff202e83bed14bc04b40c870918481388b5e03f6331cd08604a5107ff9325879523d1e08028b9a45cda1364494c409d04e322df816363769056f0e3886b32c598035b219c00d540d5a02c081625930092dd639a0226c0af20bd6021b211657602841406dba2ef81b2e05de46cb13ba85cd22df8163637691bb822b7815ecb599571d085e40bc006b645d7219c017ac06aa06ad15f6843d916a84f684a5112650271d138ccc525230a397d0e628e6646cb81b380da20db791ab0401448722e6d81388b5b252d82bf90ad4042202ef22fa809ac05f622d7a209d190e8d9706cda36dc1bae0e06036704f481b9c04984b7e894c108b2844c04ab81329143c2afa08028b9b65f8a12e00972075903c503c5c0f220f2703ca017640f34b82d078d22c7c984084d992ad0a96432321e050a0c0c0b029710cfd09c08ddf437821bc50de48d9706cd01b381b3e0dcb072f81ca80e080e4e218281cb80c4286224643a309c0c2406314783232bd0a14061a0667118610f08850002a082bb880ba0eea458d82d78226a078e455f214d9d81d172886da3ed922fc917f094b845c303f10f2a48b844a4a1e9745c2242a8f4b839d434a878d45c585cd23ffc18fc4bbc42ea018201d34074e076d03c9c1f340fb703f803fbd1f948a0e230f82c6e36142e6d0c8c85dc065583f2d163f28e21ffe074403b101e280f8c0f9b247f8f9e8200a10441d3c4a880e914b91254412e4879f410011ffe4ba44204021f80e6c073a074303a2c1d2c0e9b074fa2c6c1d1ecbab652082fee4645220439e41ac50d648670033901ae41b0e950a08008b9a47ff929110ac00561078b83e2c1f6c0fba65cba2c68141d2e4e8e864ac16568a2fec9a8d2c503ea52e3e47bc1f1897183eaa121c892a03b322c7e58a42e6d1ffe0bbb062301d481e5c0fbe03fc83fe994890d5e152c85220294814a0149c0a4a077f23d291eec8f87652192cf50bf04b53025a10e6408008401458d8dda46ee43df413258eb946ee09633435b235b90ce006720355035680cfc058124c004fa81fb6ca8d023c85c51120c8adf023492b05104e8acf28eb090e46cb21b311b368d9706cd01b380dc40df70703037ec1b9c113525a089341155c0546083da51e82ac82adc0a3c89be0a234b30258e32cb51b2c86cc42ac82adc1b2e0d9a06fb837ec0a24be31147d09aa04778e11897952c711b2c86cc46cda365c1b3406ce0371037dc1c0c0dfb06e7044d449a08aae02a30461928f41005277288274378211a413160d9a037e0a26820022a591734cacc44b5812d81cec0758078b03c7c960e8528255c8780a57ba10c08da2078045fd813711a3c86904348a19c019ce0cea0363035bc1b140b1b8d4b4ad12567a2a59191686466368929b009680780480b82c6c871a43790b19a19091e1486b646b7a18a40a580670067381b180d203760064f226d90f0c8660028081408195e8f0743c1229e815163c870b7b256d82fc02c6e4b4d1b4467dca5720f01040045cd32ae1157e056002b081d180ec84ac2458dc743a55e4ac0894f857a858d8dda40af485f891fd0a96429403ced16371fe208008a9645cd2322d95108aee058d90174871a376923d82ddc87be8264b1d72893048d5a9633452701ad91adc8670033901aa81ab406c6033f01604930013ea254685c5d15be057a4567820598e68842402e081629193c8bdb03148c7f820022b380c54187c44150599854b329110a44054c054f014a40a500a4a253d329ed0e980ed6058dc855858dca42873d03ad82ffe87a1025a0dda84c4085f8058d8ddc1086126d6918a190a1c76900094cb0731489c8397d1ccc8d970368836de33e438d90e388d970367036dc1b9cdade089825146f25047e8bc33ed91dcf040145cda271d138c885e05f7017790aec9e214b420e0f86efa1bc51b2e06ce06dd4a4985cda2eee1abd1b443f4436581b9678c625f82e6e1e8c887a1df50b1b8d5b0b1b91a148d0947106b646b7a19c019ce06b9036301b1086889e6c8b3d04014487328b1110c0887074f0e094945ea45f78e90a96473d214a247642e6d0c8cc9cd43060306818360edb0328128688f743bea2d348e4b43942365c0da20d9606e581b79b5bc2c986a6c129f1c1390e6409684a0b64ef22ae80c408e4b43942365c0da206de47814a0307a32296c4322969602fc018810ab32806152c852887150a966356a58cd8f608a4e052501ad90f7087c1433801aa81ab4058124c003f5d874c84790483211a4119e49e746cb8382c0e1c0e2f2319981b8200a36581b960dfa0413a26a820fe052042d03833854b327600f708a4e22cd217e21bcc2a598b3485f8030303d190a50497507ebb0e64096805ae874d0401448722a5992f0852202a602a780a52052805270292892f6c9b5422f022f81d6c8ebb475f2141849a286e262efa365c1c6c92d6714a0400647b90dd11e6ec8e142fc0d4d8253e4399025a0dda8321c47b04b19a1ad91adc86700339033f80d540d5a03440160493000f3f423c82419117e04690467926311b2e0db7022ca11691136088a11e085639109411d20802890e4323236581b9606ea0413a126120fe0546125e2456887ec100116fc0ade239a101802bd41d582d9885068ff10a0e2497a17e24b6cf7816b328ce7035b21b100ce006c68be9044c8ca746a4032121905875458ce08028b9b6474124bd12d404b8025c825d81cee0eaf03ac81e281e2e079003c8810381e34c956458fc9559e548781854b2191909c28ddf4378a365c0d9c06d806e5837e81cbe0dba07270405c0c44862161828309c0c240f064657a19800c340cce03c2214002dfa0459485c022990a4209470787250680a8205564e548da686a3d24a9157e0ec7078b01f62356c1005121cc91f44430221c092c092e03a422c7c4ac8a45f3c930401448732415116c045e045f024a81256075803b201da891d80eb663dd01d5914b60766458f893490dc48dc746cb81b381c6c0e5f072715ffa47f21d800f100f8b07cb123b090aa3cea91ec8b6603b483c7c1f5e48f7247607a1826cc7f8a475923bc91e048f16470878ca470c8ee826cc8eaa47087d4876583cf98d82e79291c23f1e8e88c8cf1d97087e039b01ce81d0c0e8b074b03a3d163e437642ac82adc1574055e080ba5bd80e628e66436701b441b360dcf3c63060e0613875e073dc10c245d43ffc116c076003b481db00edc87708da3353c12c1a486246251679b9e42e690d4c06b606c3017310c84862a059502eb915be15ea19168fff2457231180c980c9a03a883a980ee207fa03fe2141a42ad227c0e900f8f03b3021e8714a0fcf07c703a3c10f60fff07e3921588ff038a61df7489d02d4c8898487219191ffe092f052f8299c0a680a6a074301d100ec4078807c583e581f340f9b07cf21f480ca20506908b0fff2440221f80e6c0e96074d83a7d0ea405068da30fff243c83ca80f9c0fba03f903fbe3d84141890b648691331121951e3c0fde0fcb21ad91ade867006738337c0d720d4f1260b77a874381d840f9407d08da32662243021d381db407f990ab485e473b47b0a3d821d601e5d21560c100f2603e603ed81fbf1ec2714c3bea121c8a96432331fe1125e0a67029a029a80f100f8b07cd01f440ca245fc466b83e3d9084843005ab47b082d482c7c90628d9643682365c0da20ddf071d892d48d5a8a96429102938149407b462b20f7a857711ee81dde8a5b240c012d02d6a46ad4200a2a59149c0a4a03da23de96dcab6480378a1b381b740459422d21128104e885a02160a3b8200a92d5180e0e36438e2365c0d9c0db703710375c1bbe0e06070581c381c5e0e1a025a0116508b48abe42c10113008940c3b0413a2168085809bf44832132911ac0adb3037090e454b219198e888b6b02db02db816de0f1f07d781fc01fd40ca622e1a335c0b5247b94303092d50fc88e36471da365c0da20db703710377c1c16070e036811ee81dee8a5b0b3382c7c0802c7cf425a01169107e47ae8c670a964583a16110c1c0c27044501ea98d5a8552054f029281efe840142250209d135409bf44bb827592c6691de1a5747b7152d0a9663daa14a415dd1b0e1dee8a5b057711e6d086037721260c6b08200210056ee4264b1bb4893048d6084b41eef01165104e88470216020591214841605ad015e915bc1faa164c3536094f91d780fd487e46356a2a59149c0a4a07b723dfd8ac8969f023c8377d0de086f146cb836680d9c0d9606d38389c0e4806fc0383038781c9c0b1f0200210058ee4856e23b9a1598159e0584440b2211d1df4ddcc2bd4100517368b4b463d017790c2004c6031122c1d187e8ab7056b8ffcc0a228827451b8217d08a230da1abcbcde1abf0a965ef02d6650fc88ce7035b235d80d880670126081aa80d8c45f442c08293814940f6e47bfa2c7c096845644378a1b381b740459444da57fa3a14741821813a4a36887d4a399216988e7a85a98b9505a91f6c91cd48e6e9409452dc36aa35b22d5e350c2d5ca425144c20051b447e742bb88da20fce054b31b088da6847e052d821e809684726466bc5c5a2e2a1005152c8c7e03c60ddc8871a24c12356a2938149407b647bf316488be08b3722e6211e42c6686b6433801b180d9446f9525aa38d90e388e3b46cb81b380da20dab06db81b881b9c0731036802419202e0469046791b9c104e889a083f88ae8200a5a7c8a88c53462ef818c80b400ddf4483231fd1b2e04690467910e01b2c38334413a11443d84261c14ee459b04dfaf21c1bbe86f14379240c01b2e06ce06cf840ed1b960e3606dd01b9020fe24b5147b08ae83c6101703bd4cff84b3c8559055b82ae80abc10174b7b01cc51ccc86ce03688366c1b9ed11e8d83016e8d3e3f2a19be8ce64675a19c019ce0676035b036181b1e0d771260c6a5a2fc0fb640ffc1672077faf77db71cddc84c9637696ef5377221c6858cd498206b64321219050ce11a8a8680190a1b0ca2fa0d89062a8b3b0b4f22e607ee854b22e6919168ba705d5018240c140c16060b82e788b948c7e066b82d588cf607a2428302c7c67fc259e42ac82adc1574055e080ba5bd86ed40731473321df16dc686ce0368810c01b360dcf6d6f0a96426c814a017f60a0e058f918654734047e025a0dda88c62466c0f87059961bb42e6d8ca2855a052b014b00f808f6f63308e38c8ba24657487d0b9b466fa19c50ce006720695034bc424c201607ab21ec5184e044c0b83a92090c32de56431c048663222e38d19be8ce643380339c0d6c0d0b05cba17310b74501e1736c636461381881421a85f1056785bad15f6a3e90354a3dbd0cec04be46290f56521f21428cd642e6d178e2b6e152c8b9b4323214080a020f5643d8ae981184e044c1241218640c3416eb42f2013c50ab4053e47df058e1bb12df421c4c2fec71c6207c41fb45e10ef9040145cda19197db284b8025c825d80f14079103ca01e601e1c8f0b43c0a1418181604e046efa1bc11b2e0d9a06fd0397c0df845fd0657a2a392fd429e92134fb647d3cfb6477343ffe2eccfb643f0c3ffc12d40f2a5f6c87998645a19090c8286296ec30b8a22c2a92d51c6c871c471da365c0d9c06d10371038a81b9c06d002d8844d5bf5c2bb810d6da3e0dc486e446cb8367c1c6c06f28a69078903e72fb647d3410051ffe041021b187509f6c87f684cb88059137496bf1a5d3ed90ffd087a052dc5319f6c8ff682af091850e62a64488173ed90fd10b2682313ed91fdd3ed902830f4b8200a2e6d1ffe04b8025c812e81cee078a03ca03cad0f3005d903c721e69705a07814297430d8200a36581c7e0827426b0bef8200a1c210e148e1746cb81b380da20d9606e5836e81bcc16fd2d5b16bb191706294a5f452b191709a6209904b402c82191833c219e90ce00ce7034204a3dacac23588b1a24b522c2a2d6a2af424390c8c8e36438e315591b2e06ce031816a98200a24391714169f229a2526c1bbe86f04378a1bc91b2e0d9a03670367c1b2c0dcb037c8397c0df8070407170df2c226a37eb42d8a2358120c8476047781261104e853c04c5b7dd8200a2719138ec55744d50262c8014e0508aae8ddf43792365c1b3e06e47ddf389a173704014487238d90e388e3b46cb81b380da206e206fb837380da00906423b023bc0930882744c596be8200a24392d3e149b04832233c08d2453446efa365c1b2c0dcb0413a12611354054631b30b9b49792e2604e3c57a02b744524025a1105c8817148a1a168d0e4673819d84a90c3534364c4e3838e24d79f6dc3ffc8a3a87ce45071140c7c743ffc8a3087fc45071140c7e743ffc8a2487f245071140c7e3c1091efbc3ffc8a1a8fef45071140c7e542a5988a28a0e080b902c489108cd7228183b2c1d1f13ee08028b1f022d310548732044a1ef0890a85fd89b6854b3132912bc095f054d82a98251e868446852342d1a1c867003390339c0cec0cfb03588361819fe069e06af835d80d9213ea89c516b98689040045cd22d5889a444d4425b025bc080c08e7051701e1908f215cb2257890a85cd30f54645c10011734856002b082028101c125f45c7b76d820022e69897844ac42b00158416ac44bf079da2fec1636f2aa872ea4b5058d131285ab10e34896e0780525ab43b854b214a017f60642462b03c29874cc3a003712365c1b96f2c6152cc4a94294438b854b31261149c0a4a224f03cd9874cc3a003712365c1b96f316496a448904e3a27191ecc847986ef0b56224703cf9163e437661cc817e01636437921d30f36a1cba92d4163e438003db30e80f12512041dcc4484208c44839eed01f840f3311f2152cc34a43aa22a980aa903c2152cc478622b22a9a22ad11cc82300f4b61cba2c7c3f442e6d0c8cc37c21a4257b87bb406e246e323d2d1b2e0d9a0bc5092d44c4c149b204f01b601bb6070007138395c0dac0e4604e3a27194c6a43625646298ed31f511500b50f2a6152c855421fd928f854b23ffc1d3e076e079503ee8885c89ff055d8e2950a080f57621f83fed86c28aa60947a413605142a590a500b5620513075019ce128f70870a9645cd2322d0c54062905d7232794a5e061605439d2287ff910a9881a440e1ff70a9647ff83d1d881c0ffb52309102486c287b9455301550251e86844685a19c019ce0d1e0673035da050436dd26a4e0161b2c95cb46cb811e011dc0db70371435e858dc3fa923090275b914397d28564602152c8fff21d321b891b2e0e5f12308779d86c2c09d055301550251e8f4742d441d4854b2335c16ac43a1454b23ffc87c63772126090fb80f728a4e86f343a661d001b891b8cc39946cb836681bf40e27038c8369a1ea42a5917348c8b455304a3d0d088d0b4687219c019ce067606c3035d80d9224c16e810401454b23ffc871a377212608992c73c80f475b72b0ed9149407c2423c90f08137e89aa0c5ec3b48200a2e6d1714098b02630209d0bbc8aea1be2217c8169485467beb064261d586418200a2e6d13541d8d05f30209d0bbc8ad7022508469c14a18a80c5206b64338252f8485a2429119e0469023c382a87ff87e686cb2572d1b2e0478047701b88230c242e0dc4a2cc1b8f0b9b452d857a07db6218e125a892ad2ef48621497d09c686c32dd9c36242d5817f70d826e9c99030836238d91c768d970368836dc0da0df9616ac0b1b1bb9093061bcc57b8285a38056d6f0c560c2616338ae59e1d8f870defcf2542a5986e00f3645270f4b854b214a014963dde7db23fde175c8c2b193d04b402c80dda8714495d31f6d841b0a1b4fb64755412d130fc2c9a04e4dd3071c6f3560802890e425a0242d08b4841e049f25379f6c8ffe854b22a9c15550d3a1aed0d1a17348c8b46350319ce80c2a590a9c0551204fb7b787ff90d0474fc2d68285afaf60d881e6c0c830b9a46bb0dcf12a44fb643aa4df4c320c2a5918fc425802d410c2c866c873a0737a12c1f6cc2a59864c3ed9425802a980aa8077c039c01d580efc077803ba03bb81dec07790755c2448200a2a591736896a025c012e409740e77075781d640f120f1703c803c9c1e5e05d9077530c340960078e478d30c2809c007815f1b37ee859b82c9a0b6411fa18041bc50de486ce06cf8dfa10c8c8e4e0398818853c34188a164d0bf671aec1b67bc10a96614110a947db284ae04af0257c15560aa602aa10b68838641c620e510720859442bb216e21f600facc0a44a44034290d0c867206750356c0d580581058d82df815bc397d2565219a1f020f3e82432136483ba42ce445b01cd80eb0076103b201da81db40771858942ca216423a2c43343a3e1d8e219a1d9742c547c5086687c750af2161d075024850aec857e8fbf10cd0fcea15690ae5157e43de1e2d077e1f6e219a1f9504864645b07508148128f5bf602d9c0b680b1b03d4a1725232d028a08602445215422afc1f6f085a431c1665495886218200a2e6d12d404b8025c81ce81cee0eaf03ac81e241e2e0790079383cbc7cfc429460ddbca9848721e05290e04e05bc8a377d0de286f246cb81b381b3e0dcb06dd01b9008b2845a4485224f8850c100517368b3720561046112d404b8025c81ce81cee0eaf03c483c5c0f200f2707978f9f8121c8b1b212d9099183760781427021bc56f2293c94367024f81b74116a71c40f1a5cf201e0509c086f149e4a1b381b744f4a0860148760dd9fd8858d108d80b500a9660de0fb6509600aa602aa01df00e70075603bf01de00ee80eee077b01de41d560e6f1c2284a3d0d088d0b43380339c1a3c06a60673035d881720eeb5ce902c99cb5411f8836a0a9660de0fb6515560aa602aa1073109b2421f445b01cd80eb0076103b201da81db40ecf4947a2d3c1a16c1b648b505a820ee9085484288abf076383c581f6e0fbf20ea40a4858f8e8fa10922c7c7e744bc484080ece03e403f580fd20f1b0947a1a111a16867006738ed1c1a3d073a84048b1f1d9704864645b07c083e641f90947a2d9c0b680f1e83f10b1f1f1d05c9435b285090ce00cdf71c70c8b464d81938947c2e691916868446852342d0ce006720673834780d4c0d5b0673035d883be40b9430503059c78c911577321e3210fc0e6e073b03a1c0e8c0e9703a703a98251e86844685a19c019ce0d1e0353033981aed02e6838641bf4200a104606b43a2c73c21cf2157e07461f020f3b8200a20981d6c948572eb41bd5bc53e04858f8f3e858f8f1a854b22a98251ec1994685a6055c71c100517368b370593102b08230896a025c012e412ec073a073b83abc0f120f1703c803c9c1e5e05d905db816a0832ec17120cd2e38d7bb2a43819cd382e454b21551228c24390c8c878142702377d0de086f143792365c1b3406ce06cf8372c0e480e5f0395036e80e080e4e0397044d4191486444aeb818c50c700cba065b82af9187c8c3644fb82a3c0930948704872de45127c22ba152c8a4b052383c2d70823c3a152c8eea4258016a880ba8c0a05ad904a809c0078145278164082b8850207832df9078d4dfb908601474466fa19c519cc86745c71219c00ce40ce706750351c0d6206b6034501a781a160d8f069b01ac0279a13ea078d2df901e0cc13f43962761a099c1219191486444314018c8291aa1d7024828f9011be05185e520a0f872da1cb90d9c0d9f06dd039381c2c045a5c10062283232377d0de086f143792365c1b3406ce06cf8397c0e540e4e0397032292bae0631465b8164031142a597db284ae025802a980aa840f003be01ce00efc077803ba03bb81dec07790755839bc251e86844685a19c019ce0d1e0353033981aec40f3207c2169881720eeb5352077a9c22816a081720eeb5ce9396a8605816a081723bae08028b5e206a2104410fc0e6e073b03a1c0e8c0e9703a703a98251e86844685a19c019ce0d1e0353033981aec40d84605902e873d416a081720e7a4a4339538200a2e6d81628abf05638159015960e8b076383c581f6e0fbf040d020780bb00bb6205221a111a1686700673834780d4c0ce606bb102dd0b5038e3058da16583cf2522018160faa4be702c7df554df0c4bd2a5cb471da973df6dc1005152c841204130fb650960075645af380087c501f60947c339871c68fce71c695aa2b10e38e140c96f67fb62e6e1ffe4055077da16a8812689ff204a221adc52cdf99c52c3ffc80e4852202970295c14b40f4743e121ee508c8405642432775110ce0cdf4673219c019ce0cf603400343c1a540d3706a38342c1a4e0d8f024024f3411be3dee024822239bf1c2e6d1ffe405a07a3b01910bf0060103021015d0bbcbc015c7122c68494c1f9a80ba8fff202fa2c783f34105840b43ffc71401f9a163638e21e00b8a6854b2293c10d7015a1636d7a21636cf7a14bc3ee1025a02a591ffe05a81ff901fb17ff63ffd454d02a7c0aa43ca907a3a3ffc8012403f04852fd1c7e0440360f8506e24372237291b2e0d9f0368838d80de40e5e7c710400454b23ffc1216890a445f811b87e8e3f4946cb836580dc00def072b8397c7ea01de70322259752cb8113103dca18c80c503e384378236681b7e06f6058d8e3887bc08ce7034601a381a740d3e1fa0a28690a32850004bb8267c1eae94767ff50b9b47ff817e00c02060402ef238d90e388e3b46cb81b380da2ff267f6a85f87fb304307fed090e446da24fc127c13c61ffe382e043d0f479cec0b9b87ff8ff8508603fed1c170f4785cda599d1b2c8d9b43682365c0d9c06d1039601cc41c763fdb23050b9b47ff8dc897db63ca907a3a18040c08177a79520b9b47ff83d1d0c02060402d4017791c6c871c471dafb6c1b2e06ce036881fb10dc40dce0368024296fd6046e03e122c6c1734bb471ef02339c1ad40d76056f0fedd0af4863643470b7e056f0b3f854b23ffc6e4407ec45a70fe710dc486e446e52e0701b2e0d9f036881ee51c6c0e5f0379039786fc207c245230fc0d794e38e31ef7b7fb87ff8242d121488bf023702c6c71c43de04673833bc0d18068e034d034e81a7c0d761fc52fd1dfc343ffc7f0a8d971fa48fde47a3c3ffc1b2c06e006f3837bc0e000e57072f8fbbc0f84bf761fbb8f479c718dc91c6bce38dbf741001152c8b9a47ff813647ea006444b2eae0782262165c0319018a00f728a461fa0a13c80a823f1d1f768272c0a328f5744cb0267c09a009c6440b22eb90de0856902608366814348836437b014d8111413c20802872e56d32367c084006f21fa1082786ef81cb1f1c410051c6c930a46cb810b9340c10b84e341005121c864647ff81ec94b7a86f04378a36680d9c072a03820fc9c104e88fb420a05689151e04aa029b032e82e008a1a4318a1398177c130a080288470216010b813fc854002a4014650c7c85ea09a304004200a2a5917348b9b4279015040a32899602680267c138c8bae440b21bc5177c0414041581b380bbc88274aa0a1c1018de08eb029b11cb9f1c0f479f7da1b891b948d9703688397c1cbcdf861736890a5f77a365c1bbe072c03222597518ec0a3a02ef22f3c271436581b96dfae152c86444b2ea18c80c500518428ca283d09a0099f053709448aa0c2c6c7dbc05a86e6105a81c710e38dc52c38d9285645b208028b9b466f0f971157e0ac702b202b2c1d160e8e076383b281e2c0f8a03e301f600fb20fb703ee03efc0fc0081a040f01760176c0b1b05070de29f5e457c44874f9980f3c8c0b02970f9bd7d6285a605af01f590968087a791d3e7e043d03ea92f9c3eaa03eb22d3de474fa640c44862143090fa544d7a8d9706db836f80dc40ddf039604f48121689c746452287c46dc39394a3886ce047738ae93632184818be26bd46cb8375c1bbe06fe0703038980e52072c0265019116c3284e0463b81cc11b3406ee026c213e86ff02afa0c8c8558055b044d54bf20dcb46e7a191119148d9703688392c1ccc06224efd862183bcaf9a8712038a645abbddf82d30e3887cca3c016ae105a87bb9087b129aae2150e10870a46cb81b381b9616fd20c30b9b43232f8e50c180c1a0655819581d360e9e03b603b6c0ff43e4946050302c1e8c8b1b1f24221adc534f918484a8b1f1f973827061f2392d0e508d970368836581b9606de1f1d210c027faf3066d6e3f2e15dcf73e138eb936138d1474466fa19c519ccbe3071c50476230d067003390339c0d6c068a06858363c279a0b7e1f0e22e59161cf87608c412020800884a047f01670102c8416165f3e06090d0486454b251d1149e0cdf4338a33990ce00672067381a000d6c06b406858363c279a0b9642dd0124108e004804593859e82dd05c611d0c1419cee410010b9493f04238012a1090084244c9904004212010011734884b79ed084b0b1304bc139f0a8e0b8906b14359219c00ce40d6e6d333d38152d0a96428102a5919168a6e1e52212f0794a0a1a42a101390193c8659424d0478104f0d8f7695264b78030ad6022505849c172992dc71cf7412b8ce38d19be8ce643380339c0d6c0d0b06c787e592a6c4d812e5c2e6d0c8c8b261ecaa31180c4c0c4e032a032a80ea40ea703b801dc81e5c07d007df01fd00ff205a81ed3a10c01636f6da1816052e12650c879c710e38c78020f4a477f2e08c181622cd43962396d1b2e06ce06cb0372c1b74f65a705c0f4a4605814b80a0c0c87458d81cb11cb6b8a606cb81b381dfc8d9606e5836e82cce36b71f9f3ca642fc0302c17fc25cb471b21c711c768d97036701b441b6e0e4b06e701b407aea8a5f03a103a1c1d7e076103e503e7c7af00a0e058d8e2981ddc96657aed043005070dadc7c742e691916bd4545d581758188e0c4a032601d441d4c0edf03b881f441fd407a442d40f58508600a0e1b5b8fce858d82838152c8fce5b5ba59940efc8a4f113288ab42c8c3d514555014082e1826a30f590486535c283f419be8490433801a000d4c05c2024122bed1656172a152cbd3745b303a580ed20f1f07d781fc00f4285a81e540f355154e0aaa6f6f040042432f4710812040a045b022dc1cdc0760076b81d690b500ecb45070f49d0860dade16360a964b7e8dadd2cca0eab5189a14080a020eb75e79075c8200212197a16880f0204021f8123c0736074303a680e7885a805070f431086036b71d1f0b1b4b353cfd43a703b681f3405a805070f3fc1f94b6b74b3281df11636db6e086036b71f950a965e6a227fc155405521e76216a1e6142128162e8b3f45ed968b861382c7c08980620422c2186924d416a079603cda5e722f2a11cec075803c43cb2820022e6979aa896b025b0f2d026e419c019ce06b60685a19d879d039e81d6c07801e6502c6dbb84f3101e760f3a073d03ad80f40078002d40283879928430798b0b1b1af403bad2cca36b71e7d05a81e6022c6ddc3c2c6dc534283808008b9a5e580f2a512d604b6073b01d600f103cb204dba34796ece1a42086036b70f19074603b203e2c795684306ec736b70fa937690af5382e5c71a2c6dc7142839e51451f054b42a5914968fc2759c85a61e3aa2d981d2c0769078f81f281f5e07f007f50f22516bc07ea458d812d0732a8430043d0f0c83d0c2b7816fc2e3a1cc0a43e1d8243bdd1636e8c2121c864646cb2366d1b2e06ce06f5838181b9c06f4039882af91516054605470272c0930b2c4195f0b1b78e52564527d874884872191978628a5f0533814d01d0c074403b001d880f100f8b07cb03e680fa238e21e2d2e38c7718bc011c2403bbd78a60b5e0f9338a60777a297816bc07c95e1903ce9152c887a025a02af91c0c870446cb81b381b2c0e360378896f427d836e509792271d0f5c8f4f43da278740a000a6e07bd21504148c3b0349e6a1b190d928670033b01ad81a1cec1278362a5a0802890e454b2f001116c045e045f01cd80eb0076103b201da81db407711c710f03c714c0756452f02d781d9ebc18426c88c091554e35e49a486e246e3a365c0d9c0e36072f8393861321d9a08603c0103ab22d7809680ecf456f02df85c743b04435b219c073028b1f0ecd268b0801040144872ef1510fc08860443811101cdc0e76074381d181d2e074e07530103009243b471c710ef241cf4852e1dee210c077ce3a4d0e710b5e025a01d2515bc0b7e171d0ec110d6c867003a422c7dcc0ce2980e708b5e025a021e8115c86dc46dd236680d9c0706070f01c600de209c750900ddc876808b1f707104d91c718e298715a1ce21734bb7a1ddc8eed5174e0ed703d12eef110d6e2da1f94b8a61137077c83a881cf14d12886b721f3b871dd3a3b180f8807de079daed1c76928430043581de114bc04b4097890f7820021219773e8409045b83b7c1d96ba7473e13b9843cb01e010f18bb991c5322d6913725729dc58ee417724b8e344358e2f1c714e29871787f620f3838e21dc60e299dc4ce951c754322d1934ea520f3838aa1dd70768078f03eb81fce1f9643d021ad91ade867006738337c0d720d4f755f04d902970ebad08fc37361b0002e691916bb5045d58189018940c97064d01d441dbe05d2032503f69090c8fff05bf02b7844bc8d67435a235a90ce00672067381ad81a140d56035701b000b94858102dd04ac90b128490444f0c2f9d7d8d0b46a16259f1c710ecb9da2c4f35acac100176842e6a0d4c95a8253f37691bb909679da0415800ac22bda173487d403c603f1927ce34b0456f0b8e815ecbb04456701ad9175c867005eb01aa81ab4058125650400424322e691916a59e03ea03f1927ce0ade1bb48b8e8760886b646b7235bd0ce00672067381aa81ab40d67036301ac80cf40581095921625084804364567820a80af48bd61d80a2efc0b3485ba02dc81241193c84a403308b3f9cc60a96854b25819accc3ffc6ed2057a42ff21af16ece35ea08008486422e022ec12340ed7076722b7816fc059e46b3a1ad10ce00672035b036392d04eb44750c3adb52cf8e7f475c6eb6a1abca6491abf043402190e7fc0800b43b040b2d0b46a16e38a75b2259e0ef5040042432eb49116e045c048d03b5dcfe49a25affc1d280ed00fe7756304864645aeab516cc0b6702da01d281d2e076803b503c781f2c0fae07ef03f9c0b500b1b02e521ad91ade867006738337c0d720d4f1d5781e810a5c39dc077b299fdb47c7e3471c6d2c21636ea860e588e5a472da365c1b3406ce071b01bb01c9c1e2412b0062285cd2322d750a8bab02eb032680ea20ea6076f81dc40fa20fea02d40ea4844fa1dfa152c847e1d4301e914aec0a4f11c522aa80a04170c03d629a8c7e7496787e741001090cb9f5423f016a874603a4d1d3721024081408b6045b81d801dae0ecb5d3a214b9d20c2a590eb4886b1189a140874c03ade749c3a69439b03b6874ace29a080084865d2fa203c0810048e074d01cf110d6966a163ede5274ae8b9a4645a17500c9c0f9a03d1221ad9f44da3d4ae838e20200210d00864086b03c003cec40b414b9d1fc10010802890e440f821f8092c0e6e073b03a1c0e8c074e1d1437de9d1fa22d9cff41001746c873603ac01d840ec80eda1c7109a2dc534e89d0860368f4243212381d0c96aa08008e9603b483c7c0f940faf03f80db4d71c49a2e73fc3a2447cd342d9d1123a192cfce88114bed42e0800ae851c710e8650f100f8b1345b6d3820022a596d1e843402190e7fc102ca59e1432aa90457188ab605570b1805a860f0a4bc98b6982ed404640293046086fc20480478da23983c3496783ea41d804b3c3b2e11fe86804341219c019ce06c606b7a5a09cf7222d81cdc076003b483aad44dc3b2e73c68a5e1c2421de00b500774073781df01ddc38e21c719fd89c93a1365cedc21f80e6c0e86074b039bd4bd0e5e2738eb9d74a42875685e70adb8a448e751290c1ce273a4887a1ddf167846cb2366d0da08d97036701b441c96072c0398838ec9da42439734239b243a6012501dee84b40a628e6650d9c06da06dd0e6e5163e1f9208029d941cd5011654b7a12f2442d08a684872e6bd092ce5aa121c86465cb52299c0a68e67a1bbe86f143792365c0d9c0d9f071b039380e5c8726121c892a0495b9758777a12d0298a0abe4a3701bc41cb612f25c9b09c7854b22b7816fc2e3a03f222c7c73028670035b058cd3f7c866a06c721b210ce40cea06ad81ad01afe06ac726b06aa06ad016040b10858946150226c0c4297ae08b3378609792e50c4e3c1d59288cb78603712372925e489c746cb81b441c6c0e5e726d06465ca981ce04d48286555208ae31156c0aae16300b50c2f262da604e3a5da82b620c8a4378a32e80d9c0caf47270442461f41005121cb78609792271d728688860443812d0115c8db746dd2365c0d9c0e36072db9368200ade20726c872c472f2365c0da20d9606e583728226a090b5c50890a92d78b9b824322e691ffe0ade05bf017290b0213f04959216250948089e059fa2f6c617c10011734b8e04218016a0721e390942b0015840ac40ac603a301d900f880f8b07d781f681014080e03bc24c490968128b096d0fab843f01cd81d0c0e960737a89b8747ce41114be0e8703b081f29c5e42e691916b8f045d501828182c074e076d03e680fe007a243be2e38d0ce284b403390dc881ab60fd6456f12b29c710e3a91cec075803c403c7d16bce38c1dd68f3a075b01e841cf4226e1e7d253108010ce64fff353682d40e3611d2c0f1f03e503ebc0fe01fd80f4338d5718d359551eb35f3820022a591734856002b083a280e8c076403e203e2c0fb40778479da4c4915548e2a080084865c602203c091c0e9a4b3938ba452f83a1c0ec20eee51370f8e9c5a21d381db40f9a03be289b87e54e2c50eb01fd81d6d38ad0775a1dd0fec4371c4854e2a91cec078845cf36771364089b83fb03cfa16aedc861ffe0a0e05058f4785a707ee82171300843d89328494c38970645277a83224271d138c84c667cd070843852365c0d9c0d9606e5836e9bf4c19190afc87084385238591b2e06ce06cf8397c1c9c072e3bff2535438421c250e148e16470ba365c1b3406ce06cf81b440dc00dcb06ed837e81cae0e5f06df81bb00df80704072701b900e5c0de60310a4bc9138e84ca5c31a16c0226a090b450f965d83232e158195e8cca0667055150c888c8745ad81438143c0a3e4ad108fa848721919193e0a7a062d8933119148b5b05af818f9146e051c126a278dc55f429780a5c3bae2bb828fe0e700779702b0d6f06c7b8289c0fa2ab8155e798a0802890e44430221c704a04b408b1064645c50161116148cbb16f7090e46e581ba80930854648730b1b3fb10fff0795a33783cd423b929bc2c68b19c2c6cfdf43ffc141c1fe21ffe0a0e0ea10fff05070ffa823b0a3b85830580863bb7f9871b0397cef3c1b891b948d970368838d81cbe0e5e3bcf05904a9d04014487238d90e388e3b46cb81b380da206e206e701b401214890b4467811a498a436dd1b748d9703670365930c41005121c845e045f01dc9bf8c16a01636dcaa6fce97360c8c8c8a465d029fd0c6284680ace8b368767a12d06f86241e163605a83fb1190e2f59090e452b16b789fe9e31839706448b37864485aba54989cb1e3182263739854b229bd1e0c295c0c889dd819150b576a510abe4323214510a2086300c000509854b23ffc1df685291ff70c8b42e624ca45cbc30180c3c0c3a061d82ffcc244405d1cbe873146cb81b381bbe071c3c490c7a483506e252f82365c1c6c972e1b968dce46e7a365c0d9c06d1072581c70c7dc1001152c8b9a42a701544279a9d6a0ac401b191b1e86c843380339c19d40d160353035d847e6256a0f33826ed1374a3fe42e40de6d0834097f10b00af7820022e69102c8986421482f1857bc1790b75c309c08989a7e184e5e6a1bbe86f246cb8367c1b9606e4089a890b858f8faa858f878c838e24d78a62c377d0de286f246cb81b381b3e0e36072f839380e5c11310b2e0c3e8b6682be90ae0dcd60b020ade134622f589d7c93050d72a6491aed129f1a9b0d4f1a5842cbd165c8c5608cd0aba3a4306a646a7a19c019ce0d6f058db699858da6628507375c86338c9e8645a19090c8286292bbf374e42ac82adc1574055e080ba5bd80e628e66436701b441b360dcf09feb6b78f870dcecf25c2e6919168cdf4673233ad0ce00ce7033b036181b1e0d770f36019090c82862a0314a4c383150bae850707c389fec309c13be974c2ebb0b5e4c85040045cd22059175ca4c13f770fff079501f381f740fff0505b71687ff8dc8c0fd88b5e1b9124aa0b32c872854b44a7d0ccc2d79311c3ffc08fc36e3079501f381f7407f207f78d9f01ffe37150fec0f47826c82a5967bc8aa7029303ffc6e0607ec53098d6556be68ce70673035981af43599435b259d9ad541001166e2e851af42d4d82c6686b646b7235bd0ce00672067381a100d540d5a06af01ac80d8205911b76820590b02d52217348c8b45678231c0b328b2f45df8196862bc271d3b1a271a141c36931b6b0db646db636d347db03ef9b47c18200ff2da3e14be07cc03e8364183c501e500f30d9066d9e8788079303cb9b0bc2e6d0c8cb67c1b4badacc6d1e8bba0313031381d4e077207ff233781816052e0643a1cb10e5c8d9706cf836580de416781b5b33de858f9e31854b214980a4892fa152c8b9b4323217700c180c1a074f03b6c1fee8cde0605814b8187c8e4b47272365c0d9c0d960378859e067bc8526029201ee127721f060ce0068403631fbe9b4a0da3d3fb03d1a3fb03d2a0f200f9607ef81fd1b0bc24390c8cb641452f8299c0a680a6a03a201d880f10078a07c581f181f2c0f9a1b3e03e9d6cf68c0b6cef341a152d0c7e066f0d9d90a5c1fd81e750400454b2cf795d0a35e84553814980a480a4f094f8d4d80f688f7a479d2d95d18ee07c95acaad66519ce06b646b3035e80ce035a5057b22b3c102ca68742390165047fc3e3d163e04015b24014792b020a3e44d508ecc08dc0827447fa262c117e17640a210dfa46fda365c1b340ddf0366059e09dcc1005152c8b9b43232d85d12d404b8025c825d80f120f1703c801e441e4e0b2619ef2d7a10a44052602920293c0a5205f80785a3c390f02879a4270233781bbe86f246cb8367c1bf40e5f071701cb867ca24cc582b051e8323216b08954d7fd16cc0e9703b503c781f5c07d807ef07e590d6c8d6f43380339c19be06b906a78d2c10bf01f8d126081e810fec8cde12cf0fc78487219196aee8b6f03a603b581e3e07ca07d781f640fe035d76bd1040045cd2d5e46b2a8afb457d2339c0ae205720673035d8fcfc1001152cb3de574282a9c253e3536057da2be969608acf035ca20590ce00428035b05d0c47fc2a590bf0357b07f7233786b0007a142970d60867bcae85094f8d4d80a4c052407b723dfd2c6686b646b7235bd0ce00672067381a100d540d5a06af01ac81af435aa02c88100117348fff03f221604163e35481ac9a205915de05ec04638d5242ff42e696b4a13af45eb016053464100117348fff0577817b00ae405fe440b22efc118e08ff459d059982e622e5d0b7205ba48330d0b06b7a17482002100517368af649d7a1598159e05ea040b28ecc108e16780413a5a7c089405de430815fa854b22a9d364c2a59149e1e6750e3a2aa8bea42a590a52d4ae0d4ca6111a9f040045cd2d5c10ac0056103e201f689cec2a596a50875803b083b6867bc8aa70527814a46a68ae85094f8d4d808008b9a47ff858cd0d6c8d6e46b7a19c00ce40ce7034201aa81ab40d5e0359035e80b023548040b22b3c118e0af642f602b780bfc859105df85998200212191734857009d7a2f580b10909d42e1010980920846211ff06b946bb219c019ce06b606c7a5838673241350d144a7c15f68afa456702b3c08008b9a4b66815c0eb642a5919ae17d449830486454b2322d69148530029883a1c1e1e0f8a07cb8d44d0cd20cd7055382aa81f4cb50c03ce285b03f0885f84d710a965a852293c0a52079c47d3233781816259e1f1d0f8e5a7b2337d19d69f580338019d80f388680035301ad81aee048242e622cac15f685f8126083e9919bc967a152cb4bc0240a1209699a079c458f8d3850bf00bfb0fc223e990a040501066f03d391eb6a12446138113008a2988608008a964f3329ae10ce00502028081aa81ab408c707a723d6d0b020816461381130085004261241230a82c54d2f83ccc8670035c8d31c69623e9a69608d4f43542339c19d40d6f06c5017310b2c190a0bf034a84b3d06804683219c019d406b903540d2c149821e6707d321e7119bc9a9208008b9a457da2be9159e0ace040b22b985d742a5915741017472fa1cc51b2e06ce06ef8366c0e381678125a87890138c93ec04e3a96f41ece9e1d07a723d6d0f78850002ab2351d1a94867006738337c0d0476de688c866902ac82adc1574055e066f0405d2dec0e5f4398a39991b2e06ce03688377c1b36071c06e78d1a068c2874e07db83f29152c8b1f0f18a59e00f44a3764281014041eacb4520f630a96429485ffd4cee87e20755092d53a642a592e1817d41a27239d81e2c078c458f878c52cf0078059fba8b550a0407824613811302dde845148bf26a84f33893040fc40eaa03f423d2d163e9276152cb3e81a128d0e11cec0f1603cca14a468748bfb03c0296783c641e314b3ccfba152cb42c43a703edc1fec8cd7029485c3068228bfb03d1296787e542a5967bc85290bffa1f881d54259e0fd10a9642fc0d07868328e7603a70d06875542a591e2c0fb703f1214a59ef42a591734b40745d503fd919ae05290b8605cb50d048d064683a339c19d4067606b781aa01b168406680633fd59ff0cfa99ef42a590f32852919f721e31163ecfe62ffe33fa0b8626a899fc0a96925324b582a733f3854b21e011e0e850145ab0a964335033580aa20aaa4d5b0a9643cca1e0119ae611e152c85290fd10c7e059333dd84d585de832322e280c720c770657a16c818b6322a5d0acc3608028a9645cda9bec660c8ac702b202b2815960f1607db82068103c0bb6174289b1d09b20c0b02970cc350aa40aa702a602a780a4c0524094f83dad0f7c8faa448721919163e17ce03d42cda9155c0a7a029e0ce280930894719d3832bd1cbe873046cb836681c960e4a0310a30d908a409a64ceb0400424322e690cc013f002e621ad91adc8d6f4338019c819ce0cdf034201aa81ab4068802482160408c408ff449d2222c102c8428021302be9275e8bd6213b064646e5a1b991b9e8d9706cd01b441c96072c06fd839980c428caf4330018e40c340c8747afa286c147c846e047fa118866da8670035b01731172e85c227e10486434204368ac7419191714333e46e5a1b991b9e8d9706cd01b441bbe0e060387038a81c5e0e4b039601c501ccc06214311218380c240caf4547018e40ccc0abe52860191116f605b242c222d2d1114045402370271d11fe89770231027594cd40d2b48ef0b97832325bf4662c33310657a397d0e60a4e146cb8366815160e4b0725265e84872191917140a8e031c82af92dec0e064382238291b2e06ce06cf81b601c4e0716072d8393c0c88862142d9219980c340b4b447b01261114c918218b606120bf721889112e07265295a36681b7e11b22c8c26c9024124a7c0b9888c70595a29f9927217e01816060205ff0972d1c6c8e37438e238e91c768d9706cd01b381b3e06d106db836f80dd00dd706f5837dc1c0c0e2f03960399c0db206ee037c037ec1b9c06f40398837d80da016fd19510cb51117e32db0b160ba2108c83dbe0c8c8a5a195702af965860caf462db2d287e50bb517e541005121c8514428928fb00a128a8b02a30272c0930b2c4120e2c9d0102e98b2112c51c6121c8a8e02a4815205c7a0509024c2cad85d0a0482445f81441639c144a152c8b9a45d501e890f8087b14c34814052e5424390c8c8aae053d029dc0a780caf44e501261128e3286176a3288848721919163e1e31592ea296864e68aae053d029dc0a780caf44e501261128e328619442b8f53ae60639182aaba142dd80462047fa11b82904c1555d0a6082152c8b9a4645a2ea80c140c1603d123d59149e05020c34826e94d70a0fe04cb0790830189d6b3b4724e20803090e432322af964ca0caf51ef8316c47a024da024c214244e16a4d44bfa046c8200a24390a920548024c2225c08b0842a114d0a9645cd258b05e968baa03d123dbd08c804824340219c019be26b84555014097d5cb75c648e8522052d0c9215f76bd2e1f94ba220c8cb0a9589203f285da82e851744212050904846e045f81188643e8a7a029e0c8ac195eb05546e5a37391b2e06ce03910392c0e58071c16550bfb061f424391cbe8e6646cb81b440e440e4b06e78b2a80930862244a3aeae83232c614641a8e36438e238e91b2e06ce06cf837dc1c0c072c06e701cc41bec16fd0657a316d868c10051736864645c50c719629caeae44a38763863c88c7718f3a1cb11cb68d970367036580db00dcb03880389c0e320724072f836e80e080e4e0b7e816480b880caf455f22d2d1516146d02ef22ba8630c209e0c8cb1e251ec0c87879fa3c6cfec42e280dd00dd706fb838181c540e2f18eb2156049c2314252819de7848721919157cb1d0462d8c738b0a4321d146c144a17368b8a05e78316c16f40946444b01120264c10051736b19f18d92365c1b6e07220725818850c4485e602ef22f9c190e8c5b030a294fc131e09da12a0979b83232372c0df20724072f85bf4195e8c5b0643ac6890e4c8e4f46cd0367c0df80e0a47d90b9b4310a4270ec7c10050c8c872c472d2396d1b2e0d9a0367036580db00dcb03920397c0dd80dba0382039382dfa0caf455f241a42138146d0264a205c107498b20c8c8c9f189d8c530629c317843962396d1b2e06ce06e581c101c9cc4520802890e432322e285fd806214725a1c991c9c8e4f46cb836680d9c0d9f06cb0372c0df2071007138397c0dd206fc038c01c581c1416fd0284816483bce851245bd016c9157ca3ca464301524199e049845a5a251915d40448104f2eae446faed6831c82a3862848d9706e5837e82dfa0a3e455f2143948a438180e580abe4643a5bf50a1c24120dcd090e45cda2e281c6c8e37438e2365c1b3406ce0374038181c5e072206e702de82dfa0abe4bdb215240bcc0614424c227684a341919163e1f0e17dd8bd2d619c1e7918812c4491c6c871c46cb81b381c0c0e4b06e7018852dfa5ec608028b9b43232bf2561a0872647272332c0a920d9a0367094710dd80e5b041d06058643cc3f861ec872c49ed8e5b8323238d90e388d9703670392c0e62107a0c45040145cdac3410ab030e5031124f550bcc0e5f47332365c0da20db706eb8373c0992883a3c63040143232392d0e4c8e4f46cb836681b3e06f9072f893ad1b7e06fc039a03828195e883a11e80316c08d823ec190f24e1128493d5832322ad8155c0a7a050f0c2d0195e8e5f439821cc51ccc8d9706cd01b380da20db707150392c0e52072c06eb037ec0e28071106e781649732c2e2861588e364f0da365c1c54072c12fe85b297e4a393944c2c0aa6130872c472d2396d1b2e0d9a03670372c0df20e36072f81bf00e080e4e0b7e8c18d163e4f56121c864645c50c1191c6c8e37438e238e91c768d9706cd01b381b3e06d106db837dc1c0c0e2a072581bb81bf60dce0398837d80da016fd1831a2c7c5f762f4b4f18a18853c36862242d921848166e0caf4667033280c30061a055f2321d2dd8053c03140286c0930851e04a38b8f45c7cc1560c8c8fca176a0ba145d108482445f8118860aa0abe4288214510a128c5b3001048644872191914f4053c0657a12610cc00947024824fc00d088d0e4338019d9751424390c8cafb9464f8bfa41f942ed4180f22ab85d0a2e884240abfb00a78302a0310a30f95d5c8947046f812615dac8dcb431c8365c190e87220394ae6985c50392d1c9c8e4f46cb81b381b3e0dcb072f839a80e2c0e0a4eab2ed417442bfb01736ae850240a120908dc08bf17e3018855d5c8947046f8bb590c720a8e176f231780bbcaffd46cb81b481c0c0e0b055f215b008ac08ab04b389519108c09ae4a6f0401448722e281b2c0dcb0b8ea5bf4093089ae055f2209d1c0e844806cd01ba40e300b7a128d0b9b43232332930042e6d17140b1f17dd8bd2d5f928e4b47272393d1b2e06ce06cf8372c1cbe0e6a038b038282dfa1de742d9218e0190e8c5e02ef218604b848aae05470bf195c7a08bf174284828310a4f550c3076021c9687264727a365c1b340d9f06e581be40df80e0a0b7e978d854b2bec85cd42a591734aed3179fa2c7c3e1c2faa45d509ae50f448aaa02a9014082e1826a31ead040143232bd2d5edaae3d57cb818891c96872657812365c1b340e5f1275a36fc0e680caf420e08f4023641005121c8b9b432322e280c2423df4308032bd18ec0e5f439821cc51ccca4e14b2d019111b2e0d9a036701b440ab0054606db838a81c9606d9038a01c680e220dcf024c217100b64862142c9078c5112e05f405a5a116110ac229a17368b8a1742812050904846e045f8bc080c44862149eaa8f7d17ce05f4072fa1cc10e62a4e143222365c1b3406ce06fb838a80e28071a037d01c440a2085b242c901425169685460b890a964b160ba1409048464078503cd94d9221c7428105c304d461e9a1f942ed41744224390c8c8b8a17428bb50090284824237022fc5e042f17462f0316c195e8e5f4398a399949c28d97036701b440ab006e806fb838bc0e4406fa06e78144116f4050942a301261128c8896030a0bbf031142e6d0c8c8b8a0643a32290a28aede06fba1bf11b2e0d9a072f838ac195e85b2576b218e811be05de57570307c31142e6d0e4ca3db06cd017790df890561736864645c50bab9128e08df176b2bb7918bc0c5b02ef232bd18ec23db072fa1cc10e628644461f2365c1b3406ce02fa038a80e28071a0388816c90b88059216970b8a0643a32290a288c77037e216c91b3438ae0f0c1fd81e6f2eaf152d090e454b22ad8155c2e22472fa1cc10e628e6646cb836680d9c06d106db836f81bee0e2a03910392c0e520dd606fd81c501b3606fa03888373c0b242e65174f018895d40853c024c2251c5d5c8a4f1e7d04864cba0ba1409048462024821a111a1cae3a4338019d827cc06b60364959f8b16065d174442a591736864645c5019785cd20c874645216c90c740c7702d0016840bbc8509171e818445cfc2e88535ca1e890a043d5a5d0a0482423207b6834021a090ce00ce70363035bc279a5d220802890e429e02899093088bf02362256d0904841c020f011480d008682422d2b8a40ce00ce7034201b181ade953617368bca030a229dc318c1005090c890e45cda191917140b1f0f18a18893b008621432f01840184e061902fa02f9c17d40c874322218a00c6285b2429e0286c166e0498428f0251c5c4a0458441b8209d305a85be17148b8e80920ae3d17199820854b21490149e3cde0d088d0e4338019d80d6c06c909e68b97824321a010d028670033901a101abc06b20248216450ebc2a594d728f56428007b18487212b009542d2e0802890e45cda191917140caf453d029f8197c065e065d058b0190e8c8a56fea2c7c3e1c06224725a1c991c9c8d9706cd01b381b9606ea1275a38780e2c049842d9218e80b4005a102ef2256d479a65ba5bf0062243db211905a96120a121c8b9b45c50392d0e4c8e4e46cb836680d9c0dcb071f01c58093085b244a382cdc0c7405de42f4a15980f6c84864232012090d0086814338019c80d080d5e0359012410b2243e61736864642970967850caaa411610a2ad8155c2c6016a185da82f262da616d4032bd14fc065e065d093315b6e09c74270259e110ec05f606cb217791b2e0e0b038f02b682f4c243917368ddf4378a365c0d9c0d9606e581c901b740e4e0b3c01261187cad0c115d0646464fada0839621cb91b2e0d9f06cb01bc8baf42e6d5ade8ddf437821bc50de48d9706cd01b381b3e0d96036c0379c0e200e27037b037f80e540dba0727038b82cf0059204572b6155af423d40bbd04014487230f90c3409cb04ef829fd092208a6442d810b16ba42e6d1714110945e5016c90c7093320c8c8b8a06650199852f244c6152c8b9b432322e28138e84e04b3c221bc1b2c86cc46cf2365c1b340d9f07150392c0e520e0f038a01c482c6cab2b0575816480b6485de431c0321d17940c3e433302d2d08dc2d4b0240a14983db41a010d048670067381a100d8c0d6f07e5254d8200ab4ad1cbe87304398a365c1b3406ce06d5836dc1bbe06fe07150392c0e5806d906cd81c70594e167804572271927d8085a58cd090e45cda191959102cbb46cb836581b9606ea06ed81c901cae167816792327c0a7c0a7e032f032e80930ad0b4378a1bc90d9c0d9f06dd039380e5c08ae461f2933108a4763e173689c652de8787459f88e5a472da36680d9c06d606dd039384c760c3e45f504d88200a2e6d49988c8a42fb013610c7c885a0217016804adc1919195eacee09f62ce385cda19190de086f14379236680d9c0d9f0723039380e5cb2c2138ca5bd0f0e8b3511cb48e5b46cd01b380dac0e4606dd039384c762caa0aa28c3e85cdab321175e0bea11ea21ca91cac8d9a036701c981c8e2caa187d040145cda19190bbc84d845e78179810b424cc4457233280dbca4e7187d0b9b4323236ac1b6e0ddf071501c881c96072c1653832bd59540c3e430c033280bbc8bcf190f0b9b42f3013b030a424391736864645c50327c0a7c0a7e032f032e8187ca4cc464522f9c0b6485de42d001684131c2c8c43662366d1b3406ce06eb039281b9c16db186d04014b3c0209d4c76271a0802890e4323238d91c6e871c471da365c1b3406ce0368836dc1bbe06fe072581ca40e5806d90725037380da0167804572271910b42b2b08290b199193e0a7e032f01261187c8452186d090e453fa95c009220c3e44fb08a68323229dc14f42c4d471b21c712ed48d97036701318143c0722072581cb00e6206141266232bd199430fa1736ac39426302878131605de56202397d0e628d9703670377c1b369d320c8c8caf5616831bc2cf00c874b182ae485c505e4c585a167804e3a377d0de286f246cb81b381b3e0dcb54090b8a06cb21b311b368d9706cd01b381c0c0e2a0396039ac1b9c9d561736864645c50ae312cf0886f043b011581b2c86cc46cda36790da08d9706cd01b381b3e06d106df01ba01bae0ddf06f5837dc1c0c0e2a03910392c0e52072c037701c801c940dce037a01cc41bec0e3b055f258d90a8005b255e92afb50a900a8b0657a142418b624cc4288a18e8a3ec2e6d13962be1426f0ae44130e05de431d0aa79190e85f4062d935c85cda191909c084ee15eba2ebc0bec17824643a32dc30a42e6d0bbc84d8462f031dd26642e6d0c8c88da15e181381565605de55e4051b4300013620c8c8548027d032bd183e30fa0800890e45cd22e6d0c8c897715cb2152015160a8f0657a1261128c85b8032e032ec49988c3e431902f9c20a42b9903db2ae95096c096f03c3228bd08c816e61a770a9645cd2322d3b3a2b9b4555095650c120c170b370f5682e625c312ae42a590a4c05241ecd0b9b44e58ae440994aa580bbd0b9b4323251b40bcc17b6195f040145cda191954ae2b6842ac05bf549c20dcb4373237391b2e0d9a03670377c1c960729039601bb81c940d9b04e32271d27d825bd0ec687874565604d842ef2205c28da0bcf0abfa32bd19949332121caa821568aabd456948ddf437821bc50de48d9706cd01b381b3e06d806e581c901cbe0dbf037481c601b7407040727038b80e5c08ae455f2255c55382a9009310b9b45c50271956248d9706cb01b601bb60710071381c901cbe25bd0f0e81648564808ae436e236e90dbc8d9a036701b440e30072a072d81ca0565604d842ef2570d49242e6d0c8c8baf05f5017d847a8a81e187d0401448722e6d1714085a04532136112ae04ac0255017d817dc0abe45a581c110d9c0716072da50a8200a24390c8c8db7070301ca40e5808ae455f2255c10b404f9045321b650db48db646cd01b381b3e06cc0398037780e0408274f0e813610a94898e064fa3d4848722e6d131604c602ef2ab911b2e0db706ef83818115c89c64f1222af912ae04d6026a27168200a2e281b2c0e3f072f876343c4888274378a1bc90d9c0d9f06dd038b80e5c08ae4ef3a216c553c16ca0802890e45cda1919171409c74bb20377d0de086f143792365c1b3406ce06cf81b601b9606f9071f81c901cbe0dbf037481c180e300e3e0723036e80e080e4e071701cb8115c8abe44ab81261553808a655482205c10b4085b0ef3a2b680b64aa9e02ef2317828da05e952e40caf8f1b018e926642e6d0c8c8b8a02a4027dc195e8c3e465b8307c49988c8a54bf85de8200a2e6d0c8c8b8a04532205c11b4094645bd219701976146d12662443461f4565454e609c746efa1bc10de28d9706cd01b381bce06f606dd01c1009dc97ba115d0b9b44c3826280bbcaa6446cb2366d1b2e06ce06ef837ac0e5206f403988402d52cc4efc27d88ddf4378240c01b2e0d9a06f38397c0dec072a04e5851c51ea410051c6c8e37438e238ed2ed48d9706cd01b380da20db706ef838180db20dce0368027192dfa08ae455f2216809f298b2080288aa04558229c54208e36471ba38e91c76976a46cb836681b3e06d1041f036ac1b6e0dd706ef837dc1c0c0722072581c041c940df6036802719104e89a704d5013580a122a11055f2a86913b40c3e4bdb0c36848722269517e8491049f0131849a8054a430a17b684eba63b848722e285356a7531501a2ab809400a77044d2262c138ea7601bbf0e6a4eb129fe547b2261c1b2c95dd138f0401448722e6d171429d646cb21b311b368d9e46cb836680d9c0d9f06ef838181c54072c037081c040e280731038902719138e8abe4ef3a1648107c04c602d9222690bbc8491031d01358135604d405f7011f049722d2e0802890e4f122377d0de086f143792365c1b3406ce06cf8369c1b960de706f781be40e000e5f037e039180e6807040727038b80e5c09ca055f2a6c4104e889a4248824f809422934461b8a4f9098c90560802890e44c581078089017d10a210401448722e6d0c8c8b8a145c0a34851ec2978440b820f8089009c746efa1bc50de48d9703670367c1b960e0e03880389c0e480e5f0382039381c5c072e024c21648157c95a204ad02a3c0a920caf4a368177952fc0c3e465b893311914863a0b650b9b45c5056c523e80be705a585b28200a24390c8c882754b0a365c1b560ddf0703055fd113489c644e3a96f4157c8c3706670128409ac266f061b232bd2bfc392a121c8b9b43232369c1b960de706f781c000e480e5f04e50a421092204a1149221bc10de286f246cd01b381b3e0e46039a01c101c9c0e2e039702af952688c37149f22f28183e24cc46658caf85cda19190bbc8614426b0327c196e09fb1266231d82a542e6d0c8c8b8a061f2333822628caf42d9232fd0c5805de45f5018640be8054a447b885f85cda1919138c89c752de813580bbc8bcf02f30a424195ea912061f2333819940abe4643a8984382419191c9c8e4f43670367c1cb60e0a12662332c55f457d4a36c24390c8c889a424c21b591b5c8d9a036701bc01c0e072606ed0271d4b7a0abe42652152428da32be0802890e45cda1919089213ec444b0209d1bbe86f04378a365c1b3406ce06d38372c1bce0724072f81bd80e080e4e024c22af92b4405490547832bd13960c260a3682779187c85de49df817d042fc100517368d9643662365c1b340dd706ef838181c960e4a04e32271d157c883e145fa2768131412f9187d0b9b4323213292afe8baf0667013e861b41005121c84a01456a36591b2e0dab06ef8271d13ae083e113528a746cb836ac1bbe13ec143f889a8200a24390c8c8b8a06e581ba80e480e5f024c2a239089213ec4aca814f8104e86f14379232bd0d9c0d9f0727038b828c885b2423d115a943f822690dac8dae46d7a36680d9c0d9f037801c981bb40dff04e3a96f44cc629fe08028b9b432322e28107c083f04e3a1bc10de286f246cd01b381b3e0dfe071f039381c5c072e12ad029fd187c9111465d016c9499885e9223d0401448729ed04f7e27f0541f22ad8094028440eca04c351b2e0dcb024c2a12408b284500413a20f8089209c7437821bc51b3406ce06ff039384ab4188a0db8a4b346cd0276c1bfc956a2cf0887606cb2950411348d971b57090e432322e28503a9678443b011501b2c86cc46cda95041b2e0d9a0367036ac1c0c0e2a072581cb00e020731044d22af90c4486214b1b21244199c05b248e6a32bd18ee0cb7190f040145cda7650261a8d97036c0372c0df20dfa038001c901cbe16fd02840a0090d9c0dda037884fb0138c89c7441f01329104e85e6042d092cc22cc1005121c864646dd01c101c9c0459455f218890c42909c04ab83338239a88a6461b2216808588f0a4fc427eb0b3c04c353b0c9f321b2c8d9b46cb81b381b6e0e0606e709c2c2dfa9c82121c8ab613e6259e110de0d9643662366d4a820d9706cd01b381b6e06fe072581b640e6204584311242704ab48491114d1d94022d21b711b7486de5259a36680d9c06d1037601bc40e5013ec4ac1275313d909edd156c0a7713a5a21d83b289c8a4e5aa791443b1e22871da9974ecb41005121c864645c509da44f228d970703038a81c96072c0986a18890c429678441b811500d988d9b52a084ac511348abe46cd01b380b648491066701c040e6211cd4657a31dd1f8c1005121c864645c5036580db00dcb038001c401c4e0719072f859e02dfa05920f1221bc50de486ce06cf836e80e080e4e071701cb808b28abe43112188521381de744ab833380b6491cd44532171018ee08f7042d8b4b85c502ab814ee053c044d221d83b28130d4f122365c0de286f246e58397c1cd406ce06cf81c101c5c072e0ef3a981c2d9436ad0dac8d9706cd036581c6c06f00b3c1e2485c509cb5156c0aae029e029e84e0e8d9706db838181c540722072581cb008b486224310a59e10c2886cc46cda4ac5098c0d9a0367016c92ed40e6b06e701cc5303c24394e26849104b389c991c76a65d2d6b272046cb836582cf0045a537e1e2486db838181c96130d422c22af90c4296784437827dc0d9888a646cd06d99383a365c1b6e0e061385894dd10de1d96261b090e425902af912ae11620802890e46cb0372c1c6c08274b3c0126108a01e244457a94e0378c1005121c8a96420882218110e0444073b01d380818049213642302c0a5c26cb4293039fd0e908b1f127d81161156c26d646cd01c980c448610030909b6d1b2e0e36072f93d585c50382c0e1c0e2f056d93ee85c5036fc0df80706070f01c600e68046c128102dec482e16122c8c260b4b288a968fec0e7a8fec079e859b816b0228e254c4645218890e58861206cb819191c4e0e5f0ae20caf918107a28200279dc137689ba51c5a341919d406a8057d22bed085284d619168c9e4ac401b190ce0799a3ccc972d433808be43414302d2cf42c7c184e044c134d818894248a49c4228a47482fc0972d2e5a8e36438e21a091b2e06ce067381c381c340d6f02c1017310b705e6a15bc4b7608680432102d0486424725aa820022e69102ca25b42b902f5c9d7c377c4e342b7c84ec10010ed00f1e07d707e590d6c843402191560854b21498b3ac1cc10e648d9a06cf81be01bd456e217368dd7073381329179e32fe090c85c202e081241283406844acd09d68a3684ca820022e690ac20fae27490c360c4306d103681678854b215380aa20aa7055504f352b1006c64364a19c00cec06800687012054c2e120a1054205a19be8ce643380339c0d6c0d0b06c79fbe83670366cb33c97a04be025e0455b25f3826c2263817d497f20802890e440b82168115c84a0113504014323292e44c5884d602170217816948ccb18f7040144872209d107c08ae44ab88a689b0057a02bdc4fb24be0978216bc96de48e8188a163e7d92157c8e0643822365c0d9c0d9606e58371d2e4c1001090c9d8e0eba0490834021a090ce00ce70342217e82dc0cbf82d5059180b988b9742dc84fe89f342e6d0c8c8ab6053d09709195e8638030c0321d18bc177a0c70321e187c865e0c2906390a3d072c472da365c0d9c0dcb0382167982ac044d52cfe50f20dc48dca46cb81b441c6c0e5f072f118292eda5e08b33a36591b3686d046cb81b380da20e4b2c89140b0485211e022d81180230525d0108c859951b2c8d9b49588365c0d9c0c3e439601cc4b2e438ed0da206d02ccb0c77023c8a3e89b48b9b84cb89ba8b3295c285cda1919193e0a8e030a21424acf424390c8c8abe429e029e8b7041005173689c644e3a1350134e4f3e173684b4043d0502c2bd009c644e3a53141914864442fb13f185df02b7c5d741001090c880f0204021f8123c0e8b074d096711816967e279a960e1d1e8b1f125324f3839e216a04b2486c646c7a19c019ce06a606bb0799d2c2c4f344b189e67435ca19c00d6c960e4b0686b646b7a19c019ce06b906a782bed159c7eea191685cc45cba16e492cc2df815bc0b974841058983632363d0ce00ce706bb231683d2221ac3bf41e7110d63bba10d61dd208fc55de17368ddf0391158a825a0599420e6100608008b9a4f338597813769ad513750401448722218110e22be1736967804e3a4cbcabcc1ad949cc35be261c191a152c854e02a884f352b1006c64364a19c00cec0680068716cf85071e64858d1fbe8310a451c0fac760e1636871e1aec06c44a8505580b7ea14812bbc1b9a3cd8190a1b3696522d2b055e02ac02ad80ab816fd527085ea86e741b386dd410052278243a08028b9b45638159057f42198bdc45bf422d42e69191686b9036324c38725a1c991c9c8e4f46cb836680d9c0d9f037c81bf01cb60e0a11f624cc848321468289424391c96872846cb81b441b9606de09e90498822d25b4470f4100117348ce606bb0205909802eba112e159d0b0905b20c890e4b4727a365c1b3e0dcb070524db863b85b283090935416148b0b4bf8811b0424014521b6e86de46cb81b441c6c0e5f0394092d49eac78a82cf024eb46cb836dc1c961e314af993d586e58397c3c6297ae27ab06d10e510670067381a100d045b3e107413261cbe8e6646cb81b441c0c0dcf0b7e8abe848722ab80a8c0cbf42de0498830923ff853d0316c289452140968241a121c8abe451f214f0841c33781816321e0e588e5b46cb81b381b2c0dcb06dd249d864f231985d742e6917ee05f9175d0f8749dc8f76822ca2af92bf036ee121c86464667825682a542e6d0c00929e1b6e86de46cb81b440e500e36072f8405c173686204311217c4180e177a1c6c871c471da365c0d9c06d106db837380da016783c63240d4228247485cda191909f00451123a0920c0c44a48f04efa51c40bc857f61bd686f646f72365c1b3406d106cb0372c0e1806dc070f85e90f18c2adcbcb4919108a22474031021564156e0aba02af0405d2dec0e5f4c87011691b2e5bbe08028e4b439321ca11b2e0d9a0368836581b96070c070f01b78104e9e3142c1020ec5854917c0c409d87480523ee0c8d089708b10559055b82ae80abc16f608b1040045cd222d80e6c075803b081d900ed40771486f040045cd225a80e740eaf03c483c5c0f200f270797a43783e203eb8947c1001173484b6078783c782c069623251f0b9a4645a1824182e24111ead047612b7104d251f128f43422342d0d0c86700673833a81a3c06a60673035d83cce09bb44dd28fe0175ca3a930c10c5b0a230b9b47ff817701d3c0edb03fc23fdd19bc0a0e477b0c8743011d6784d70520824329050645c848015b68c5e0a290b7f02e013508aef0a3e87b7a5690424c99041377090e4725a1c991b2e0d9a06e58379c0dec049844e5829ec2784309c089817af0c410a7a2ef70b9a4eb888fd847f00bae51d489868200268f85cd410012cda84be30c10d760f339d71862d8c87853705568c870caf866d819b0657c2af90a248a360a13044c053b81320278c399d47301cd2090c894a02530253c47422e5a17368646430801848afec19191c96973c46cb8316cbe94339c1aec799e0c8c8caf4318831bc643c184818b605bc197f0401456b820dc2c342e6d1c96872646cb836681c6c06fc0c0685de863b0a3f82dd093a86cb0372d163c1128413c2e6d0c8c860c060d032ac0cac0efa4310212d014bc863a17368d9643682365c0da20e4b071d817790c0406100c45040045cd21a440d5009ba44dda17c0083415f2090c8a964645a2e2c0b7405b90ad3049086f5a1bd91b2e0d9a06cb0372c0db88b1e173486a64354219c019d406b906c50612c5d7479f820042a5917348c8b5196a19a419bc0ab7055d02aec0abc237645d581758188e0c97076f82e7c0ba407fe429422b2854b22e691916a35042ea02ea80c100c9b03a703b5c1db40f9a03f801fe4173c0ff6480ba14a017f60e5f46cb837ac1f948400458f864380ef8970c0f3b85cb5137689ba4683225dc19d41707035408468c13c10011734a332119ca15800ac20746076301d901f160fae07d783ed81f7c07d4457b2405d163e06a84c87033a80ef08d062e55233543b403c7842847e5a45aa1fd851688ee6854b214a00fc20ee603cc9fd8820021219152ca302420481028116c08b7048d839b80ec00769076b81db01dbe0770118983aad43940a964765a89b845a43b9a1a3c06a642cb069213770a9645cd2293c090486804683219c019d406b9034881aa03cce09bb44dd22bed15f48bc642c1040045cd28bd50ac0056107d701f680fbc4e760ce00ce7034201b181ade7efa152ca2d0473b01d600f100f1e078f81e481e4c0796079708b5545cc8a4f45af226e0f19160f468f21a410d2286700673833a80d0806c606b783418279a05cc45cba4dfc0f18a26e0ee90a9643cca335c0a500bfb3ac922c6462301fe4fec42978643c365c0d9c0d9606e5836e82cca78c6152c8b9a4645a8731188e0c4a064b819301d4c077103e883fa80ff40b9f02e90323c44d8229e452785c31158c89f114cc89940800a2ac040b22b3d128c1001080404864b2301731172e939c1150a19c00d08197043c306800ba305d2c57b42a590efca29a4294227e913fa28e820022fec0c84987906c3236290ce00cea066f81aa040f8205a08008fce513982059141c226e058f87c380ffc9f6345fd861e40a5809bb425f07ba913e01ff944dc3f3a08008bfb0321261e413748d8a4214833a80d502bea19be867006c3089b82e841ffa141c0b1f43350a96466b815380aa20aa703ff228391304875d08c406b24a3d048283670e5b87e722c7d12ec2b78b4dc7c3843aa895608008cdf06b38205908e40572167d0b261126a2b3c439a88c702412166523901a0608008486448723ffc4334077e4b23087850ce00cf60340034581a3c0d2a0358835ec0902848250eb83078117e0464022301ee914b42217040b219c519cc867206738356c1a160d57024821604128e04a404a5817290b700b164615018851c96872646cb836681b9606e90b7e81261112e053c128d04004200a1219121c88470213010a0109e0472023882378104e8af64b0523f691f0c849042250159809d48c77068521a190ce40cea069781a5009c884f204f7230a80c428e4b4393239390e508d9706cd01b380da206d806e581c301c3c0718072d81b782dfa05820643a11610b0888a6424897f182002121919be0684040b258f10d0286720359058bd0b7404620b3106a64354219c019d40cdf0342034182c78219a0efd1fff109a1fd88553a1ae86452786432242a59149e214210b6086b80b988b9749ce086e542be8670068f085952fce5c0e08009fe8040b25c0d26fe8670068321ae419d41e6703489ffb854b215380aa213cd4eb501b191b1e8670067381a981aec8596159c2eba19be8ce643380339c0d6c0d8f02e627ff45cbc7c39016c2e69431a1e500ff4085e43cce0bae45670afb874f03b6c2d34a1712d2d218543422342d0ce00ce70353035d83cce85f242f21e6710be21a991a9e8670067381b181ade85ce17349e500fd70afb835ca35d90ce00ce7035b0363c0b98a170172f18cd1c9704864645a2dfc0b804dda19be8ceb4338019d81a3c06a606bb82e693cce1e7104dd22be90be02eba08008486454b2322d0d0806b903630799c279a05cc45cba853809208b76024e03279198e851a08008486454b2322d121e094f0b44232d80aac9d6a06a527e484ddc10010d6c8d6f43380339c19be06b903480353c3cce0afb508f026ed0834205a17348c8b4304018240c140c16060b8326c0e9c0eda07cd01fc0173c0648424b04bc2cdd21121f950c27022605f202f5e188a173685e815b7040043480353c1374842915f50e4b47272365c0d9c0e5f072d82d788c148278421a0ff6450707c39079c1001152c8cd7029402fec41fc0816466fa19c00d4c06b606c302bed0b988b2a0c851f9d0801040043422342d0ce00ce7068f01a9819cc09ba4d1d8afa820022a5918fc20df4342234291a16867003390339c0d000d5b0673020590ae0058a4213080b40ef88a4f09030400424322a59405a077c45278591841860816466fa19c52e1886700339015440d000d2a06ad812090902a0c70248217080948501a090c849a0230813a903f41001090c8a9642b8082890d0086814683219c00ce40cea06ad0357819ee0688035901b040d22058a495904fa8089c084e0248213690b74046202e6216610aa20c57449d212f04474121909048481446f1e3882002100841268d6e46b7a19c819ce0d2b034101a401a9e823240ec8684433801a001a3c0d2a0353081f01fec8a0e0f8701001152ca02d03be2293c0904841804170231809d20f6f4f3d0f56820022a590a500bfb057da10684ddc818d0ce00680068f028383e1c206603be27d8d405a0522029603fd91ede8bfb025f09bb854b2293c118e120a090c8a96433e033f81a5c0d5a06af028383e1c203f4487817080b108b97456f0335c0aa20aa709f503fd9405a077c456787e3d118e06814339033dc1a5606b2036087c9c0b32888f062ba12f8c24c12190920a01c02c52501915bc13ea101603fd90b740acf046502cbd0d648672034085d6c0ef88a5e3ec70a96466b814a017f605cc4c96016e01eac8c27022601889300c072642c1036681c3c2c2e113ea00045bf02c3c402805ba0b990a9642a09d84820022a5919ae054e02a882a9c0b8c0ff64ec201f0114ae1f6303be211802eb096c60340a2bd90ce4082f28cb05ba0b9519743fb10ce72b65048649498c8b820021219152c8b9a4645a2bed15f48ae60214826e9136e8aa705e302e5d0b988bae46bb2339c1b1e4a4e08008b9a43422342d0ce00ce7068f01a9819cc0d76040b2799c15f68afa4573010a4fc3410013f5a1f960fe307f403f7c86844fe68d0b820021b191b1e8670067381a9819cc0d76040b2799ccbac7ee03f7c86c646c7a19c019ce06a606bb1fbd89e693818f3387ee90ad02bee17349e673cd10b9a43422342d0ce00ce70353035d83cce0afb4b66815a05d741001173486b646b7a19c019ce0cdf035c8353c3cce0afb457d25b340ae00bae42b4081682b802be93c9e86a64427019c01ab4162a090c8c8b45b3816d02e54106819ce0d4f15f717510bac140682432322d16ce05b407ef017293094799e175c8bc6136f0486454b2322d123e0a5f0298014c40a640a66074383afc0ec20f0f03e201f281f2e07cc07cf81f4009140649064b03e393e9c852202940293c1f4c8eee466f02c7c141c1f0e025a05994321c169609eaa38d90e388d970367036dc1b9c78c617348cdf4675a19c00cec06a606bb8799c15f68ace3cd11f104f8a83e9919bc0a0e07ff8799d17f406b946bba19c00cec0cf60340034581a3c0d2a06bd833ac183c0b1f0200a7c380b501dcf0f8e83bb93e4c84140413a7c9c1e9c8c2703112392d1b2e0dcb089a85994865425e827441001102c88470e7383d39184e0622425a05994862410010902848242320231c102c884f0e73960a854b2335c3cd885564ab886b982d407c2cf8641b41209c78aa15dc7c02152c8cd702ab2351d1a948670067381ae40d2006c40f359616820022e691f4c8cde0ee787a983d8c0eee4f6682c6c141c1eea468f21a490ce00676035c81aa4175c8afa457da2b98f6741001173489bb44dd27b490d4c8670035c82eb93ad2099a04cf013381e9c8f5b440b21ef1097c0a8b07b3a29dc163e04b4022618d6820022be915f684290567881685cd2337d19d68670033b01a981aee79a21ffe1eaa04dda26e93d6c8670067b01a001a2c0d2a06bd81209183c08c702320739c4c34100117348cdf035c82eb9133c05f0040b2231c159e04824b98057c868f219c019be0b1b3cef0b9a42e702b3832be040045cd23ffc137689ba4b2f025ec12fe05e207b3a3d3914ee0a0a0613879fc3d0e8670066f81aa81ab40d7e040b21604109c04290266030bc84ec2a5919f60d470358879c508cc055645c7059a823f1e788240a1209109e0418102d0a77061385f20bf341a450d248cea033b034180d525cb217348d1e0353026ed178c2bee28de2e6a1734985942f106428b668bae8f268b9a834001a98b96478213c304ff6121c8c77023c82d780c88872c472da39791b2e06ce03688372c0e080dca089a8241d157c88cf2f6f0bf62d0709ba4b648afa85fd02fd85d74640c3c628db7436f2365c0da20e36072f81ca09eac121919be8ce643380339c0d000d0b02412120508e004620921093b08d90646462d83218195e861817df0401448725bf427a4045a422ca65bc24c436591b368d9703670392c0e624f5625e49d8d138f0d97261b040142b5026383c122bfa0802949117371e060c8d061222251e0c17370b9b46cb21b4131788d9703688392c0e580e3b0310a32293c1419120c42862245f39634842f08278323277e91c6c871c46cb81b381c96072c0398818850c448c8a4322232dc88942e6d3bc68d97072f877bd1cb6872e43670367c1c9c0e1625e10c8a4322244c43bd495780c430b9b42c02777057fc2e6d0c8c8c8a4eed064485cda1c200e580580457fa32290c888bce05f585de862f0316c8a442e6d0c8c8639063b115087ff829780a5c0efb4a3a0f4785cd2297814ae0a5a077721ef11ece9db30edba1a010d028d064338019c819d40d3b035c81a700d2216200ed122eb917ae0bda145f0400424121205118c5b9e17348cdf4338a33ad0ce00672033b034781a6e069e06bb85880175c84ce04dd22f5c517c265c3d8c1001137489bb44cd812f840b434a91a56867003390337c0d0806812d9f071c4ec496b586cb21b411b2e06d1071d930d85f38c36823804818200a2e6d131604c6277706ce06e716fd8725a365c1b965bf6132e27ae224e1442495c972485cda397d0e628d9703670392c0e38111d0c4504004243221fc088213aa08c04f5e0c34045209fd0ce60348035d81376897b3ad3186c175d061a13f51539152d0b9a4c368bae86eb837dc0992145208008a9645cd2322d1ffe1b9f4c3886e943a7e896b04b701ce40808160f468f2347d0d2086914338019c819ce0cea0363033dc1a5606be06a5036280c828642431483279198c0556429c83078088c13a60800848645cd2738d0814048c040381220122c1ce60e87874810ce00d46035c81b180d940bae4cd3826e917be04ce02f7026680c8286c4467383528379e85c10cc9190e202f0a9645cd2322d1a3c0d4706c3026e90aac8641429d02f7c175c8d7646738363c193c866231830a9645cd2322d152e1cfd4338034781b0c09ba4320a190917be0cc6031482eb9193c8d7646738d8f85cd2322d1ffe0d2606a301ae4175c99a704dd22f7c099c099a0320a139015148d874647019c819ee0d2b035f03078088c13aa173486b64c298d6f820022e6919169c0342b001584158c0e8a040502038174c1c2b43148315838de1ca00e5d27320172c86b646b7a19c019ce06c6036203279198c190619168cc7064f21b191b1c86700339034781b0c06c204dd2190514560b7e18dd0a964645a72a4172c9cb00320a1988193c941a0ab906c6854b236190d888670067385a211a945052090c8a96435b21ae10ce0067603420352c28281242090c8a964645a243c38ea1c7b4338034681a5c06c60b4403279172c8d6e46b7a1ae10ce40ce7033b019f80d640682034801b101a960b2f44dda26e90c8285564233219840c6809ce0240a1349094813da19f606b1035b02cbd172c93fa08cd0486454b2322d129e05440aa18b968645a16e80b2c1c69064f271283634121919169c370320a1988198c0c670330818d038ba04904e2506848e2c026e90d2486760354857c8e25826ed1a3c86914338033a819fc0689068d034b80d940d060e1e04d28e24219c00d4c15f2152c8cfe0344834681a5c06ca0269270e00aac8d4a467381a08090404740e1a2279825442738e184362919d406a80af90c8b4269270bd0cc2089e09ed18140332211d009e812a2090c8a964645a19091b0c8d874362236291b16867003390339c19d406760342034681a5c06c6033f01ac81a940691068382cb9137689ba42dd016e409780490464f261f10a88048142ab2237c094809ce0269230b827b41001090c8a9645cd2322d1ffe1bc24cd385b8c137689ba4cd1225e80be00bdf0267017b81334099e043f81104091209170320a36191b0e86c446c52362d0ce006720673833a80cec0cfe06a301b180d940d2b035f035281ade06a8068386f20379e8c8e0de8a307836e613aa172c8b7f37950a964645a32791514053a0aad08ea024097fd8645a18a4193c9bc302e08b968595057c82002121917348c8b4c3c82eb9137486b9435d235d90ce006720673836181a360d2f06c7819050c848629064f233180cc206340c5a211000882080b027b04d285cd22eac0bac0751076f81748c5a46b4437368751076f9abc820021219152c8b9a4645a6dc1081408b7045d022ec100e1b1b46c32361d1b1486700339033a80d7206c603650345c0d3806b2034881aa0137689ba4d8e016650b308bc602dc82eb9130c8c9e42f802f7c0bdc050c457d22a5c171619920800848645cd2322d36328408022001108100c080b02448245c36368d8646c3a1b111b148d8b4338019c819ce0cea033b034681a8c0d5a06af01ae40d8c067e068b81a840d640d4a06b781a440d500d0704dda26e936381b3842dc83279368085f002f7068582c642a5917348bae44bf029d80aac8a8702a104d285cd22e59365a0bae44bf02f180b348b2e4233216450b381206152c8b9a4645a1738099c099a04c326c81198e0b7f02ab24fa8142c1662152c8c8b464f22a28aaf418a8b1ac19090c5469ca17349a930d88219c01a3c0d8604dd2190517be67d619168cdf0342035780d7206c60d7706c180c849ad32d71040046c3a1b111b1486720673833a80d640d6f034882e59137689ba4d7b02059133c67ee08008c8b420c01068165e859a42c8a18a487f41001090c8a9645cd2322d0b7405b90248232790a881ad346c3a1b111b1486720673833a80d420d4a034881559137689ba453b225f8097c1860175d0641463319f5854b2322d0f2c160f468f2347d0d2086914338019c819ce0cea036301a841a940d6f06c5019050c848629062b1a53820022e6935261a4d42e90669c137689ba45ef826780bdc064146c32361d0d88867003390339c19be068406af01b180d640d6f040b2106008341a9b05cb22cbd0b3485914314980e824322a590b7405b90b9f0124127508544303f0400424322a5917348c8b42b002b180fbc080a02e8069c91b0c8d874362236290ce006720673833a80d0806c6068b81ac81a94069104dda261918ac05994597224d8142c05b933c50a964645a19050c848629062b0697c130c09bb468f2347d0d20867003390339c0d8c06a106a5035bcd29c2a5919168d16468ba1a310ce00672067381b180d480d6e035103279198c066202ab22e590b7429da08008b9a4d1d067d51b0c8d8a4338033a819be06b9034881aa0175c89bb44dd22f1812fe057c4214881682002121917348c8b46238312818960b9f0ba1261e41b0c8d87436223629137689ba4338019c819ce0cea066f81a100d120d17034e01ac81a940d6f03540681d0b7404904d0a820593424842905c58afa8200210600834166608008a9644c322059109c04290427815f109508b2b054b850c820021219152c8b9642cc22cb9083209864465828580920894f0aad19f546c5233a80d2209bb4cf009ba824322a5917348c8b4321266e90c540629062b016e8175c86b946bb219c019ce06a006a38342c1b1e589e09209624193d040045cd2322d1ffe0d8646c3a362d0ce00672033b0337c0d0806aa06ad035781ace06b906bf019f80d640d070b1e01604175c897e031502f1812fe187c440b21645109c04cc02148213c16fc058c4b448b3f85cd2322d0c8286424315018a4175c86b946bb219c019ce06b606c784ca05cb42e69332a85d102e9066890d22999e4675018a41b14190a173489ba4c36a2f7cb414322d1a3c86914338033a80d8c0d8a064f23198320c2e6919168fff0c5a22e9c0c100609030503058182e074e076d03c9c1f340fb703f803fbd0ff2077c47b7a14b031f48670066f81a101a5c0699069d83568141e0a0e0cba197382b80afa858f8fca825a06438202e65b6129e124208940450104f0fca4ca5a150032b6996442660266c0f628a8b0f810400440b225e8159e09bb4349219d80d520b1b15f70486454b226e913d6069043d8a339c15160d4a06b781f010aac8a2e429c812411296630608028486448722a59323a853c0c94a365c1b6e193202482251c09308dce43670366c2cca045a422ca112811360827422881ec5150c13da080085ba0c9602059325419201375097a044599068c2d8400820021219121c8dcb024c2251c092085ba0c2fa1a4119ce0d6f31b504014487263592dec0abe444b811281c0c8d9706cb0372c2cca0827424c2114022cc397d0e628d97036701b881b361665086a90b384dda13a52826347e1b9692de06e72373d0d9c06d1038e03998c5f439989eac10011a3c0d2a06a381a980d6c0d8604dda26e90c82897a0c60020590ce28ce643390339c0d140d1b06978342c090c8a964c6601ec531a604f6454b82a1809d48490449b82c6c2e6424391b9610832e3b16f6055f2633822d41219152c89e702ab214e486d438192bf25996090c8a964279013490a2c0a2b02ab214e40920947744a702c6c5cbc1001085262d620d84f5608d2209e1b2c86d046cb81b441c960e3b08360622858d8afa820021219152c8b9a4645a61e4137689ba44bd062350ce00d47035b036182e840641432122eb90c5206ba46bb235dd0ce40ce7033b01a281a160d8f067583279102c8cc603310213c109c055645cb212a00938124208008b9a4645a3ffc19be06aa06ad01ae41afc081645d7210a4109c04cc0325030bc0b024276165c859942dd046685cd234790d228670067501ae41b141742175d062a04bd819092f6026ee30c610021aee8816433b0ceb868f21a450ce00cea066f81a10b78426ed1374897a04cf081684dda26e912f4081642148213884ec2e691f2e0f9f0a082351d1a948670067381ae40d2006c405d72612c4dd45f406b7c2f7c320c5b4035b4231cacc45cb85cdc10011734896b025b03c3c1e3c079203cb01dd10f3284dc468f21a410d2286700673833a81ade0d0606c5012090c8484620314816582d102e5a0802890e422c21165112e08562c430400440b225e808300f5603d605de47ad411882414322d0d8c06ca03320c9e848722e28160e8b0a42508b7b85e784c986738ce6820022e690ac20ac603e203eb888142dfc9d4431782894337d0ce28670033901a0019fe5b020e188e1b46cb8367c1c960732291f0a8e195f16130b660f4b86c32361d0ce0067206af019f80d641754023305988200a1078107c289e0c8c8b8a032e0b7b8200a2e6d159407e00bd4257e92b581c3a209a35da0802844c058f818890e4c8e4e4394236680d9c06d1037b036a80dbc1707422c21169131e042a087d06b94b850d76872f8caf8bdb8509867381b103214100517368ac7056503ea9184e5df6121c8646422602c7c0c448e4b43932365c1b340dcb070f05bf516d60b6f16170abe44f789cb8435081682a3049883232381c0e4c0abe46670c3e86670abe88fd8691822c21ca10da21b7a20c29696036701c70834c100517368ac705650b0a8200a24390c8c96650b7d220ec0b0c8b0a45b585828bcc0827858f81130585c11610854116a09e0901748ae8deb872fa1cc51b2e06ce06ef8366cbaf41441157c8a8e0a130e4b47272365c0d9c0d9606e58371c2cce4fca173686f003930138117d430fa163e044c2bf50b77282b15e8138f0b9a424121a011a0c8d074338033a80cec06b903540362c175c85f9057d22f78320c38d91c768d9703688377c0da05d7a1bee86fc46cb836681b2c06f00b3c09c78613816383114121911fe894b271b048645bf017082dee4e3617348c8b46250591824321209090284600252049089f68726820025c302e1a12060b98973e172f0680035b012091656173217348c8b462381890320416e80b725a221c96872647272365c1b3406ce037c81bf01cb605124643a31d8284c1aa119d4341a2e48177a2e540afa4b888afb83532353d0ce00ce70342035bcb80c38d90e388d9703670392c0e6210170c4106f906fd014810a42852a0a11047009210b9a47db83efc5d742e69188c07f9175d040042412120508320428102d0cdf4673219c019ce0d0b2e07044c061384f182260309cb6a41a000d6c16bc0b990de706f78272827f4243909640967093104014413a4e3c21f41180248436dd1b768d9706cf8397c1c145b721a0c58f2080286d40b7216d98b63840185cda303d0bbc95ad0e430471102d067003400482841b843e854b21408097856de09308caf431c02e1c3344405c55f4126108a4256e080286d406f5810f9107413c609e28458437b2366836e419c035cc12092c38120616365a32152c852902940eeb8349219d8354c215c4d7c1a990d5086700675033f81a0c08ea090306701a3d053c046b851489bf8b978320a190918cc0629193d090a4a3010838200a38d91c768d970368836dc1bbe06d0022d21165138c93d3138f06e206e701cc4120c90170657a11d8151c0498429e167f871b238ed1b2e06d128f30b7e16770b9b432321830183430fe219443121b2c8d9b43682365c0d9c06d1072581cc41c7641a615be2bea19168fff03308c2f82432322d0d0806c625230d9a0d99057115f50641466fa19c06c3438d90e388d970367038181b9c1135157d040144379670833806aa854b23ddd0a521dda16ae0b561dff0876104f16301bf51628152d0b9a43632598c6c7c1cc50d9c0d9b2ccb0401421e15f78200a21b88a3419c019ce0d1e06bb02eb917f4588a14bc322a0c8c8a5e22190b9b472fa1cc51b2e06ce072581c7020de18862b32405e0a9c0551055504f352b1006c64364a19c00cec06800687163c835b259046b7c1cb00e620e3b2c6d067006738337c0d0806820200212190904848142310231cb0c414b89da431584c342f282ef41731172e85c227cd0d970e590490422702378ac742a592c240eeb42930f36853704e882482327914ec05440aad15da1a3d097e1377095b09310b9a44bf0285d177e26ee08008486446301184102c88de09210b9a4aec89bb8afa0caf8b060a96854b2292c149e1dda08008b9a425b160382940293c77fc2e69137484da42f0898682ab21ae10cec352e08008b9a44b5813683c04405c9eac3668398432bd0bbc948e0e6315ab16150d971b2d0d9f1c150439104f05810b1114120e4d0498473321b446e7c242d1214846824a10d9646cda365c0d9c06e206e713f386efa1bc927928d9706cf825981b2c0dcb037215c2831a0c9e86cd0dfb86cb8ddf86efa365c6fd419c0342456dc0bf82eba0c8c8c8a43222316c88fc1c211c2c8d9706cf836581b9606e4089a95c286cb2366d1b2e06ce037103738226a242a2b68191a28da2dea0802890e44852242d11dc0478024c22338413c1cb1228a502e139413f2173489bb45ed04da8665019982d14363c9e6c14b8138e91314a1486f286cb8e3688ae90178311238791b341c9a0ce006c6279b04a842a20c9e83d1212f07b7c243909520956157d13cd0b9905e60a23090e424f0128855f419c069541b38398c20d90904947a19dd072c43972365c1b3e0d96071b01bc89f6412190d0806890a3b8490830a217984e3c2a5919be8ce643380339c1a8e0d8f2a6709ab063b051e85cda375c1bbe0e4b04e3a30f90bcc132a27ac393a09681574475394828ab823a78a6e415590ce0351e0802890e4a5322218110e081b04930551c2aac1335048525568229c8e5b4367036e8aaec20590ce0337e0a70155a2ab68506115d15321cf50e5f4a2da365c0e5845620c8c8e36471ba1c711b2e0d9a036701b880e5806e103988242919148644489408fb851502838a61418680c301362193c92180d6d0a96450d234dd0d388670033901b180d4854ce1a3c869043380339c0d8c0d4a09e685568200a19191ffe151c07fd01d401f3c07f8025a052990cd80cdb0657a397d0e628e6646cb81b380da206e206cd8373ca0141005121c8cde0a8585371110c0887074f03a9c09680a0e0457236dd1b748d970367038d8a1f41005121c8a9645cda191914ce05340535029ac1f3607d204938329c285004b4050702af91c0c870446cb81b380dc00def071b0395c1b8e0e5b0a34045601214864447bd218f90f92846e047da18c80bec0b4f0216013f016fc0ade03d722cfd132e054121f914820a278191109680b9b4323252990c180c1a02ed01948141c14b3461f228a81c968e4e46cb81b381b960e5706e384fc831f438d926148d9725f10401448722218110e0e9e075381d05096808ae46dba36e91b2e06ce071b0396ca3442e6d0c8c94820a53a1830183407c1461f212d01c9c94a243670dc7825a04c8ca00c3ffc1d6c8c0b1dbd090e44852242d11de0476023404d6c24c41005173686e243722365c1b3e0d96037904bc9138e89aa04d593cf880b86228367071c8787231dc3c74297814b63d2e10f43bde10f41e7a10f41e0610f439ea10f43ada1e96887a1dff0b9b4323218981dfc944f191504c60bbd0a4702a085568339068186ef81b409dcc17082544105040b4211c40b4100108620867102d0c26029f04f082fe141b8367070485cda2ebc0c8c8c9f060f942e85cda191128a2322a0d1024ea0c8c9131061f230989d8410051216890a4467023bc413c2e6d1cbe873046cb836680e5806e103222322911f6862e063b05de8200a1cb11cbc8d970368836581b960dca089a94028200a243908bc08be09090e4b47272365c0d9c0e5f072d914e86e5a373d1b2e06d10396039988c142e6d0b008aff42ba02b9c25d405de45e58622861b0c3e86e5a4d6d1b2e047822710d9f0e5d0a964527814a014960eef47d3a1ed118be08d60645214491cb48d9a0df905fa175d0486454b2322d0a72053a26a10630197f05390aad06721a570d9a039a0cbf824322a591916853002988556872f245708bac16a80b523bfe0b84124217348c8b43050305858b44c9c9aa44d98266a0401499e93548200a21dc0870209e090c8c8b44a582e1809028c9e490c0680889a84c9c8a1c2f3c2ef4121927ba322e16f616121b341bda25e493bf138f040045cd22b182c8c2df87e3416e4090c8c8b42dd012411a1c85c1033b01b2464f416e40b744d421b2e06ce072f839389eac11c840b41b383854188921b21886107c4f4212ce089708b5085a104f05de44c70827854b2322d0cd40cd6193d090e46efa1bc91b2e0d9f06e581b90226a04984477090a8200a2e6d131404c402ef21358413c100525e489c744d50262c413c1919191492b108858c3e88848caf85cd23ffc1a9e0d7a057d22bd90bc017fa17348c8b42e88174864f4100117348560074503b180fb407de26e51374271306a64354219c019d406840683137f8200a41b11c7686d1043b810e00da0209e1b2c8d970da90a96447fa12090a4823aa15ec86a646a7a19c019ce06840363035bc0b98937a172f0486424121205126c094b092104864645a17080b82049045bb0c9e854b24dbc645c2a5919169367433503358193c86c6433801a9857b4180817fc177a253e2bda1b2c8d9b46cb81b380e580731229d071c4991a1b381b9c44d60c2830fa08028dcb46e72365c0d9c06e206cd8242d08d4209e1b2e372e0a0c3cee09208c9e4687219d8364c1219121c864643420356824ba909d42c4219601136094e0657a124122b4049909311335048524c9d11d60dcb488e0365c0e58453a0dc48dca46cb81b441cbe0e5e229d0b9b428304bc9138e862144c712f9832d0198864f424391214890b447591158200a24391c6c871c471da365c0d9c06d10371037380da0090a4485a11a008d4049844758827894f82bd9086012f125ff065e14ff0b9b46ef8392c97f410051c6c8e3b46cb81b440dc40ddf03680242d138e8420104f04b425e706224310a4bc9138e85e605f505de8200a1b881bbe090a421712f2850710f7828309c6858f87d4857fa16010c42862242fa02f2c2ef410051c968e4e46cb81b381b2c0dcb06e381c280b008827489a92ba86cb8e4b85bf04ac921042e5e152c8c8b43350335819ae0c9e43f0a1b191b1c8670033901a980d6206b40960239790da20dca0963210c057b424291216846e045f816790b8c2cbe191486444314018c8165c85c61677042112170e4b47272365c0d9c0e36072f8396c898c2df82c4436591b3686d046cb81b380da2072c0398838ec898c36591b3686d046cb81b380da2072c0398838ec8c141219191686a646a7a19c019ce06840363035bc251e05cc45cba16e80b72049045c30c9e824322a5912bc095f09210a9645cda191924b08478048521b891b8e86e446e52365c0d9c0d9f036881c401c4e0e36072f839380de40e5e02c9046080fc28cd7093304661141c11c90657a1980243e0f3b44e3a27190bcc04d60bbd0646461504858195e8658092ea19c00cf006a623130c8b46ad01b180b1085c1193d0a9648b6045d42300118203f0a335c249e493a11dc1262141c44de08028b9b4323246550dc48dc646e3a1b911b2e0d9a03670367c1b2c0dcb037c837e80e000e0e03880389c0e320724072b81ba40df80718072301cd00e080e4e03790209d0b2411f2090b84728195e866005070487c1e7689c744e3226380bbc863c05f705a48645a2fec2402857a431481a99193c86700d8d12134323233280ccc2d1e0c8c8caf450702e6d23f48aae053d047d01ed4850802d22315817ce0c7b4900830d9147689a61e770a96429402fec0af486424354233a86c54243917140abe48fa02d1912b41712173685f415d7090e454b2191908dc0479047703ded0a120498452501264119c11c70657a29f8239491cd08eea19700890251a0ce435ba090c8a964289032fd1ed485b8062b02cb90d6286b24338019c80d080d6e0248225782e64187020f2054a157d1198430907d4833906b283232327c173691be08cf846a80bbc861805070621854b22e6d0c8c8632031e033280bbc9197061f2281c0a0c0f5e479da1504132e0bfb028ca15e91a7686700d4d0b9b45c50467c0bbc861808cc22c7c08900b7a030a229ec4a342e6d0c8c8baf08cb846610ccc0aeb0b450a0e187d06100fa90ce71adf090a4485a23b8117e118607b5231580b3286b24339019e41a9c0af642bd22fec21b41005121c84690467913c85cda455032341005121c8e5f4398a39991b2e06ce036881b881b360dcf22c30401448721cb11cbc8d970368836581b960dca22c304014487238d90e388e3b46cb81b380da206e206e701b401214890b4413a23b88994365c72fc1b4408f042020a920b8712b70b9b4645219110c5c447a19148644431c018e8195e862c0bbd0b9b4323232290c888c5a031704414657c44c0323410e8413c365c1b9644d60802890e44852242d11dc0468023501261104e8dce43670d9b8371090a825a0164087bc243909620966093108ce093111140c8d0e4b47272365c0d9c0e5f072d832290c888c5a223f06464725a39391b2e06ce071b0397c1cb644320c7032be0c74177a0c20177a121c8e5f47332365c0da206e206e7910482340498832224444199432be17368c8a4322218b017ce177a19149109065b8caf85cda32290c888bca063785de824c211a0485c322d1ace06c6059da2dfc64f429e8657c35ad0a3286761a7f05ba165f06700d6d040144872439d1c6c871c471da365c0d9c06d106db81b881b9c06d0022ca11692116429621c410b308620188921b61886219406224310a422d0d9c0dc7086a843643ea4227824842e6d0c8c8610030910638200a24391cbe8e6646cb81b441b6e0dcf022ca11690858428208028728484d21b44085806de08b3040144872392d1c9c872846cb81b380da20d9606e58371c0dbc429e121c86da06dd011650954229a0802890e472fa1cc51ccc8d97036701b441b6e06e206cd8373c08b2845a4413a10780890090642550498822802419127c12621636162a0c4490790c43090e4725a39390e508d97036701b441b960dc7036f0241908b2845a449f0114024c424391b740dce022ca116908a00498444b87d4823b0498835b219c06ad437284854243911de045004832233c24c41848657c2e6d0c8c8619030d01779183e32be08b2845a422881124413c18642ef42a590a02415617368c0605ff85de85cda19190c4486214308830980bbc8618195f090e46dd037380e080e4e022ca11690c44889604ed8126112ae2afa152c854104cb89ea8200a2e6d0988098a200706d11c770ce71a17040145cda26a81356103b04e3a301c0bbc8e36438e238ed1b2e06ce0368837ac0de806d02067040146efa1bc11b2e0d9a06cb0379c0dec082744e581124277424390c8c8ddf437821bc51b2e0d9a03670372c1bde0e5f037b036e80e081014080b82af9151e0548024c232bd112c0c260457227bc2784191919b4066e195f090e4323229ec0a7c0aae024c232bd08a4061a13fd040145cda271d138c84c404c50269c09a805de4413a38ed0da21b42

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17118 21213 == pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17118 21213 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b48 : f 48 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 76, 79, 85, 97, 145, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b38 b39 b42 b48 b72 b96 b103

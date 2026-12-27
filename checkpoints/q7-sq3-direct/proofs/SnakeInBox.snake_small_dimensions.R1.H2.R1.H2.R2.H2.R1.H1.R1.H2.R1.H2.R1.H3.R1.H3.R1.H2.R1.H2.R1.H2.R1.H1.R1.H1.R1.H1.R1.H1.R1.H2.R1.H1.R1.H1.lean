import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 31337759301653))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236565) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 54428308889603) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884133)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926090784102505085681668))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 51132727140421) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 61028197556295) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))))) (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327672078421))) (.fork (leaf 64327135043605) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 47834326425623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 141302345441489) (leaf 145080544100153216701431968))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 10939990040) (leaf 92369177608216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c580ecc0f3a31fea2d5c1e2e0740076703d181e7c0f4a07a583ffc1e8e879e073f83cecc806646e456798ff90b700b76077fa1e90c8e287a6053b635883d121e85b46d81d2c8d0637043f521e250b78626f1ffd09df0278013c409e40a7a053d829ac0a700a76079fa16f00b740b6f08d121e900f4c0f4e43cd23cd96a960eff43d121e8509823594080699084c81440f90bcb21b890dc88da606d701bb01c2e64374df8a1ae92a96e10c067703cdd0d2806a105250152514bc64040f39049a449b2fa812f1c06c846cba33ac19ee0d36035001a2868a0e073079ba27a8149405494bc902978128c879c44a3e4068200390487d40978e26ee86d550d928d974677033dc1a4c068a1a282f3c4104c265a37e286ba4aa5b843019dc18ad434a01a87202421782a9a34504df8be5f849fa31dacd4431dae0d42dec16f463fe07e78473b03a54f347a7439fc1e940f46078b83b381ffe0f4771f901d000f4c11a2c6e108be026081d001e76079e03d318dc113be04f00278829e814d60538053b03cf81e9663dd079fb7de9c34663d379e553cd31eb23d39151c0540051b18f28f7f54f341e9c8674b301079e31c7214480a8a05460547015001e2e0ece03a018f041e94255c71e1b8dd509e41d7a0f4c11a2c6d908be07a3095711e940f3b079f18ed9159e07a631b7a13c2f0643cfda79a07a407a7214680f4c636f4278013c414f40a7b0535814e01e6e879a479b34dd916bc50df43d138e400b14639b4376236980e425ae9a7c7093671cc211709f641005126cdae9294c22268089c081f6deb89468c00a1622d74d8ded09e004f1078b83d281e8c0fff07a3a3b380e80637d69e683d390ce80f3b08d121e9adfb43cfd0f4d789e1e2e0f4a03d303b384ab88740c6e10fff03a601dd81fdc87f807a303c581e960e7f03d203cecc5788acf03b318d680f3c62b469e687bf81e9c867402c503bfd09800b7b288d222fad40424680f3c62b469e6817f8298c860105ff81ae50d748d7646bba1af119d60cee033c019e819ee067c06870346c0d240d3a03520353c0d620d8b067d0347c0d2806a1035a0345c1b36069c067b047ec28e211ef079f03d390ce862fa2c8118bf516ae0ada02d898ca1117d44661954d18a03d138bb51d54d0df42a0014600a345a7303ce23cddb340d8ed06d58392c1cce630d053f37cd50a540cba079b219719b9a8b9e12fa0738824d2195119548534029001484127e8658447f0332c123e865c427c018c00a1486360ca33b5b2e0c0d627176c144814d40a2a051398bb516bc62ec03d0a2dd8beb28588288d222fad40d8afc3d1416280800849a716e8d2edc5a404740473013500814893f42b102b79109c8b2a2a1f0400448d81204c59414b942052265c154c082f456f22cfdd71c10010934b4bb423a023980814893f422c9c2682002246c090214b9420522a9808900ade62aa02cfc0c5c16620b70599331285f5983b303cf81e7e879e2ffb1840560c6619f1e9d0740313618aa511ae0e7a076583a9dc55662820ee30acf2df56101878b02eb919548fff314821788196c0cb703a701de41fec8760714d98a083f442b3cc1f2629642de189b47fdd775cc52661a91ff70674058b120cddd749571c5028e97077583ee80ff0075e7141a2d5cc0e88acf305fa19c3113d7cc916354eca0ecc6271073f989ed1d548b1a98ff6238305cb82e10ec4e27530d48ffe832416fa8c1e48a360f130b57073fe26e8338619fb073219c30f8422f8c456866e0338029b80a74053c029f051c52bea06cc46cda1b391b3c8ceb033c019e819ee0cff0687034bc1a740d4f0677835d81a5c0d1a0767624f82c45143b122a3c5882668b5712ae23d391cfe0766079d83d1adfe4957109820f16073f82eb9c47685e203bc81fa1bf483feec46c6238705060b8afd121f8b05cc3b681dbc0eeb03be01df90ee085bc058f1868cc3345f6685790766076703d281e8d888e0fcce1a16ffb1867f05fd8844c4048512078b095711cfe6215305c34f34c1988b57079f03cec0f4d78a6159e621230798f4e832461a482c4039fc1e2c255c458f01638c40ad3cd306622d5c0f4087a6c01f07e469e58d8eb000d88001e2d87ce08008fff040701d141d1e0e9a43a7187ad0c9053cd30cf959e5c34639ee0ecc61f007a561ef832461a9b0ea81d981e2e0f3b12ae23cf80f4c0e7f03cf1876c1e2c6074702d9875d2a7861de300787a0b0ee2246af17c2e2e86fc2b3cc3ae879842de5f56b05ca2d5f073410011ffe0588073f9872d08100eca076d03bb9163d86c61e2e0fff30df21e400f9407d147d598399163c058e05ab83e5dc01e3e6a4ab884c1058f03c58c370079ec1cd0b5703cf03d390ce80f3e03d3169cc79fc100108120ede03be01df9c050867405abda8783cf14f341e940f3f47671867f080c2de810ef7dea0ff0610f0fcd051607a301e901e2c61984ab90b6f27015f7a873f81e98c1728b57308da35d90cf00d1708fd98634a315860e16ae60f4708db47e00d7286bc4c0d833ac19ee611237dd0654465523cec1e7e8f3e07552d52cbe628b5702dd02dbcc1e8e11b43d0a1e8917fc06002e8a81ae50d748d7646bba55350f388ceb0677019e00cf4085e067f834380d240d2f069d01a900d6206c806cf81a500d340d17034b0366c0d38612e08fd984b4315a0f3770a283cd92ace04d9052f0d650201a1d3d451f029280a4c079a69b0065c832a384c009b00c2e032c231380c9ce1381ab6223980b84049142d00b2f829a0291c09d2906e422c823fc2b2c847409235aeb308d0a7ea8b20400b08aa6d850800849a432a37458b874853402950295c14ac1bd4426c81961127e8826062786efaaffc6fc707a419516ad88a5a032c2313a17e423a80c5434e3c21906810687033da910c3a5c1dd60f9fc1ef06b946bb235dd19d60678033d01a481a7406c806cd81a72677c1d001d9c07a607a501e784ab88f3e28badf32857b81633030c3ffc0eec5fe31fdd0516c16307a6c1cf0bae47a7219d00b7860e745e38fb410f12df7a4733240a1a36c3cfaffb43ffcc18e8acf30659837511ae0eef69381266c753c100109348fff3066211b011b40eda077583bb90ef2077c28b9349c0c032536e23c3a1300763d81d12ae410011ffe080e302f8e9a873f81d981e2e60b843d303b381e7c0f4ac1790fff07f737fd83fcc3ffc1e9cdff61e8f0f3ebe650fff07e721f600fd007e603b881fab031419c0a79a255c703a21e981e7c5f3145b7816e81e7607a243d0b48a8a3ae517907552130704fc16f07a7419c00a2c43931f4c01e85a37a11fb28e12217874340654465521e897d4086c84675834d80d985b9603ce381e0201a6075303ca30bc1e6c8a5e0e9ea28f81494052603cd21971199606585ee403138183745c637903cde7e704765221787a09e7898adb02f8f3f8475018a80ca086c84364a365d19d60cee067b834d81a76068a027e227ed09229b61424041fdb02ddf31a9e58d8eafffd49c01d548b1a073fd3b282002126916ae602a43a201db00fa4093a07cb349c0a79a075843eb213c8163405b805bb02dec895487ce47cda1e0515ee16cc0b73812f0086814cb46a7a1aa10d5286aa4675833b80cf0067a067501ac81adc06c1068301a24a078d7d0429e0115808148474104e6024b012a13cb013d45c83b84468982663cfec03c3cfe080085d6461fa231d1056233aa47f53cd091c949c0c0320e7fc0290400424d211b011b456fc7d4b0f4e45bd83bfd1d5484bcb6970f3b07a7370540ce8600368c516d210a240518028d01e71b82e3cde1dfe8a36b6930f3e03b317f0c799c0ece2ff8a3d280e805ff543fc01f990b797ccabfe45f7e03d35f3085abdfa0aff481d240fd007ea03f303f59be64dfc4a67f0f4e6fe417f48bfc28fef03fc03c3916f57ccabfbe8b57bf315f7e2fec21e21bf06885e043b91b743b057cc1bef48789442f021dc8dba1d8a126c84a2074f01d440e7c8b7a2fbca217810ee46dd0e795fc403a001e981e957cca16af7e660ce0053a029e014f828e286cc46cd233ac19dc0d0e068f81ad01b1e0f4e4767010010934dfa403a497e8916ae05b80a40a2dd81f96cd3e07e52f36183c03e2c1f19040a82de01d00befc5f80bbaf5f98691917e3d82665f9907a7216f079fc145afc457e58bf283d3a0b7839fb290353cd299fb24dd16f440bd78db52322fc4a16e80b780eba6fc20ec69cfd8eb7a4ae8327d303623a937dd051692bb0f4a2f9937de83f543fbc0ff17cca1ffe07d147d383eaefaa41e98be9c0f3a07a581e901ffe5f64453d97db50e8a074603b717d503e8c95711d9c0f16073f81e780ecc0740bbaf4de4245d0ec787ff97d6914ec0f4743a003cec1d9c079e078b039feed0c1d02fac41922f14439fc4ab88ece2fa8a3b680f2007cabe650f1603cf01d9af4ac3b381ffe5f4942790d52c7a3c3ce80bac865447ff97cfd0bb80bba032b01d40be703fde1e2c0740073f81e780f4807662f99255c83b303d2c1cff7cca0ca88658462d9ba187a303cecbbae5e9542c403cfd163c0b1b2f8321448be1e0f4e428b028ac0a285f1f5aa5a1e81185f78ba817a84c02b44240351cd68e6e4737a36981b5606d80374036a81bbc346d1d8209b903de419200ce85f07448d01300b322b54b6dd5bbaeaf490effaf7da19200ce85f01448d5ef7877fa1300146c5991475536eac3d043d39bdec84c0077fa30bef06d7b38bd800eff432a23aa90f40d650442f1377937e286b9435d235d91aee8ceb0677019e00cf40d3a03520367c0d420d1706cd81a7027e40c2f2f1703cd9ac7e8a2f028c81e711e6ebcf824b3155300cb0bbbe431c451785470339c0ce4100d4735a39b91cde8da606d581b600dd00daa06ef17afdac803aaabd7a517b1dff1bf1475521ae50d748d7646bba1af10f408eff4675833b80cf0067a067b95941938045471d82012650930c7900349034e80d4806c806cf81a841a2e0d9b034e033d80f42a694079ba1e890c544cef43ce228fc92cd4a7ebd22891a079fa30bef13ceeb4bd160f3f6b0923bfda3321e82bc5e8648079fa10051dfede4a428901514151c0a2f028c81e711e6ede6807552f3c820729c4e26ef236ac0bfc0daa03730373c0dd40e1e0388815e50af0c95c04972aba510761e3a214c88fa824d219510b180c2f2f181377937e286b9435d235d90d788ceb0677019e019ee068103520367c0d2806a1068b8366c19ec13f224b30e99d204e0a7e432c21482677578e10b185e46442f5676a2c2978c90bfc0c2f079b378b8ac7a900d4735a36980dd00e1f024cb325c24c43aa979e451ed1d0d040e522871cc6a2f68a6f9c3f085eaca11efebc53454643070223cb1604ca79a4d0f4e433a5b8eaf06a144814ec0a77029e028a8144e0516079f03d2c1e8c07a4079d83d390ce85b8e42c402c6cbc1c58f04ab3b15190f40cd472cfed232a933906b879f03d2c1e765d9d03d203d18bb425dd72ef6212e00a9005460260841ad1bb68dde46d581b601c960e6f0755377c41e9cdb606ccf9128547d6b43fbaa506482b16158190f408588a4115dd666ef222f809785de24324158b0ac0c87a042c4521b87a7219d08a64148b03d03351cb3fa45462c45214600a3568c60ce170562ace0eaa479b2d52c47d89bdd2706036ac201a0daa070f01c44b3228b7f23e801e85bb7286480338138410b641ca94df8a2a780d728ceb03589745422fc62b6b82a0f4e645c13779688c0518028d137b00af2879c479ba1e89153c048204751718123f68d16468ba33ac0cf006b106bb0df1c2cd413c814f6518a061dcdde842f175d1117c04c1058f0eb4d2ace07a4079b23d181b54bb110c008d6501b5607a043d1240348916bcfd45ad82dfcaf5e47874aa686fc41e9cdd7e4278829e80a71098a0a30051a03ce23cdd090408ea2e302d2ed23f694a31a1d5d6c44ef82a3c0a8a1567425e03d180f4975920f4811a2075523d1809785d5c42a401518baba86480338158b00f408b1b2b31d219acf58f4eae8f83d39b82a06742cc5214600a34079c479bb753d0b100b1b2d1887a0aea6a1632d18c1e8177acb46506d58d1180e220b8b03d0a23a8162c04004200a2eb9b32e59a95a7122d6c11f60480047f01e8976628410020d010292c0e10a44575a33a919de85200563833ac0cf00bca434081a481a7406a4068b82f2c118e88c6453f33748140f4d920ce0562c03d022c6ca3a29bf1435ca33ac162d598a92cd70ea0934dca945ab83d3937e28bfe030002d7c192e0c96035ca1ae91aec8d77435e233ac19dc0678033d033dc19fe06810687034bc1a7406a406cf81a500d420d17034b0366c0d380cf608fd972a809b25cbe2e6e2120011fc15f7049fb73788a400f4a0755213040f4c0f3e03d1247390f40b54b270147dd829a01480b1bc1001b9a8853402852285d6a8e09aa4211091f8200212690ca8c520053f2295c14ac0658449fb731908e41bbe048fadfea35ec1001093489ea11c8a26a90844091f42535c62824d358b0239a5cae1a71372bc14fcd67c052b16670127e89ea04a508e459ba011820a6972ae08008480047f46de9e7cb4e282732ae98200212691e9c9bf1430001ae50d748d7646bba1af119d60cee033c019e819ee0d0e068d81a900d620d8b03640367c0d420d1706cd81a700d600cf608fd971d509000482047f010290b24093f42388f701104e5c7c053f370e8148e04a805975c26832a214d014ae0a0e0c78219610cbc193a0800849a432a2249909228412020521088b8c28534052b829580cb0893f42390129813d423914324830dc330d70e8ab341001093486544475012451a1c8d0f4344233ac19dc0678068b034781a4e06a0036601a381a760d4e035901b401a94453a2e1e214d014ae0a562e1101961127ec27902e1018b08aa8859a44158556824d3708432a412690ca89bf1435ca1ae91aec8ceb0677019e01a1c06a4036401a841a2e0d9b053f2409c0a4006584df3893f832a2196118bc06380c9d08ea99350a7e4813870950a40065866e81154c49fd145c2bee7096144f4f1ea7963e1eb4b1066e0537014e80a78053e0a38a57d40d988d9b43672367919d60678033d033dc19fe0d0e0697834e81a9e0cef06bb034b81a340f4e47a501e98b76e5bd5448d16fa6dfa413042af76632b7d688be026090aed6a960f3f479f137909bd7229e1d548b16906711ef2deb12670a31447876da4a14681e6ed0df42c506309080085d6430e030a8a5628bbb42f55a5b85cf913482d8bd44ade52eeb43dfc598c6da4a2c682142119f1bb0a231d7703151ab77c5a7e0f7f03aa9b788354bb68f040145d722a681536040c2a280f068f7f03bfd1e7c0f3f426011aed744563b2187c14c6079f0ed31b7541efe077fb6e390980354b635db63b1185f67cab740354b075536d2509824de426f581e850f448b5b7bcb0400424d348689a7c11cd0463a23199b8c894a0832bb128200212088922847404750102913d4042284795b49445f01d00b6c0598c473f83ce81e2c5b7f03b316e08b3563cfe163407a403cf53b2825e16de90ecc07a403cf5b4b83cf03cfd2c26076603d216dbd86f4bce846d59483910bd6d92b6ce885e08e6b14c80f40cd471b1d217fa6d656d911b564dc0b3633b416cf6a28a8144f4996097004c00835af3491bbc8dab036c039bc1e740f16073f81e780ecc07a4077fb6d2c1e7ed8e71aa4b669c687167ae163404349b9d518a1d0d5aecad3f16bb1150e16341a8101d001e2c079e077fb6cf0b3243cfe159e058a075521d001dfed69b2d8216c9d1b560daa03750399cb63c358c024c33445194e85fe23c3b31f9aa58fb461c8c0e6e24b082ead98fc470942ff05618b5d450420802893646d501ba86b180499424c36c24b620046844b382158103e88ef28dd09364655237190da80e3b03310255c2e5410053e00083624a031bd8453c100522e4beab2098a4f8c76223ecf02320226c1b56081f437501261791849444242931f81bbcc0832384a1b60175685fe0737941083a0598c852312b89ac6494783a001e781cfe5ae407675980851b014600a341efe48d123cfd1d9c07a4079b21d981e6e879c42c714dd90f408b5e02d89437d0f448c3b2d63a47bd0862048e033b233b80d2806a106c7d3b182eb36aa0b5828cea46758cb2ed5e4175965965abc467581b329c7c17591ffe067c067f8353c1aae06b6056fadfdd157e08e705dda305c099427c54417a1610a720044902e20aff8200212690d728d76435e233ac0cf00cf706870346c1a9e0d17067b16a4415be856002052239c123e88fe049fa112416fe12a60800893642a8810290900091f42390171820dcb7c175b10f3a078b039fcb4f8851203a0146281d9c3a1ab32304c00260875487a581e780f48076628c503cfd0e800ece0755210010bac858e03d0368dd0a30051a0f7f21e711e6eda3529bb216c4b4ae363a29e594ef0423a11ef2d2c230a80c380bbb42a802b7d0ac0514e08155380a7410400432a22b6c298c8ad7030081ae50d748d76435e233ac19dc0678067b834380d480d5706c58367c1a3e0d1706cd833d828e253ab42908409d18344520452b01978a75c41ba74355ebaa6d6531a23f6be1e468ba4751da6412691e6e8eff43ce21e900ecc04bc2419b34f8ac1a5a144675833a81a3c11cd26c1b37c8b32e535f4683a19e81a965a16053f3498c0a40125469c50534052b5257824d219510d020d1b03520367c9b0691cd4677a19e01b3659ff429a0295814ae4520449fa19610cbc088e023904a9832a2409cb9b41759111e4d2f26cf2473518540cef45dda19e0993a8522514b45466c580223c99b2cce98c1d59ac0755212f0b36c079e058b1674d20d6bcd246ef236ac0db00e4b073388fad89428e6f1a23166986b0457b303d0a1e891e6e8b5b047559a9acc8a584cb39ed9af8dbb07a066e02d1941b563446070f0399c47d6c4a145c595a48893607a143d121e7116b604820ab90d0bd86da86884675819e01a0c3b529ab10588058d81750b322879e2379a1e819a8e0c2f26cf4546858f59aaacc90eff8260b454858b5996847f295b8725d98e82a3041ad8942a3eb46ef24f39abccf349a45414688942d7b347d70400424d211c811ce521c127f59941a1d436d4493a33aebdec151a6fe428d9d4dd5a210c900f4bb31944a15a1fa3eb878b01e78b1e084f00278813c814f40a6b029c029d81e7c0f3a049b3658423448f17079b21e901cfe076603cd3657d0f40889f02c7104c582328dab1f55817201dfe97aa48b9829fc14940469479ba1170a6ec894645af1437d824a1e8a15ee595d08d123c5e0e5c2b3c162e07a408d1239fc1e2e0f3643b301e69b2960eff6a26ad6311b54c1b946d59450c95fcdec6123459386c8182eb989168dab071b0392c1cce5939286f91e1da6ec05fe079ba3299194e8bfa2a7f592e195511a26c819122d1b560716071b0399c19548f172c91b64a48f0e8b5e03d133f529dfc17f8ad408ca745af0319ca6ec3cde164c59032245a36ac1c6c0e67078b83cd90f34d90623c3b4dd80bfc14c6479ba3299194e86b946330292818ce06310675852603bc687a1468701e7110bd4da616bc50df69e087a2ac7cd90185af56fb878b9450c0f448b5e23c3a5319add0154b0f4311ef467b233dc0d7814c623c3a2d781e2e51410f450f3a079f03c5ec7642e3a71f55eb8b1cc8b160a9e2e85c75542179aa4d072c1e7e8e7f03b3162f914ee053c2c64a2bdc0f480c2f0755362a9144e0a2a065523cd90f388f375ddba29781b560e1607371122d0a928526032e219066dfc3aa9778a8a27051501e90a2f485fe03d021e711e6e8b1b9b8f0c2f03d2162b9b17284bc1d5558a05dd722bdcb1600f36477fb57f168daba160f35060e0447d163ac4596281775c8af72c51221788dba8f36477fad1b5742c4ce90f350f366a8e8eff849b21d510eacd5fc5d4daeb9c68da8aea0369236a91b5ea42746d3036ac0db00e66073701c98194eb5792bd8c91d8755360f110bc11cd42190217c8a640cea433b233bd0cf28cf64af6833ac19dc0678033d033dc0d0206920697834e80d480d7f06cf81a841a2e069606cd81a700d78147126ef361817680cdbf4321160200bac8bae472582f291796580e175c8f3643d021e899ab6079a6c238dec50f428dab07259128547d68c4b031b160f40f389b611ddb832181e6e8bca447502f2c099827eaafec8dab2250a8fad189606300319018d82930079c63809c25a419a17f8afcc8af726a3934f89b3c05d645d73360dac1a3ace26f901a050d048d064683a33ac19dc0678033d033a81a3c06a0036801a201a960f3643cd36015b012569803ce2dec51b560e4b2250a8fad189606360321114811794853405e58319817768f3745f501480a1b8285e6ae68dab073701cea890c1e89afa007a16bfb236ac8942a3eb46258319c0c600632079ba5260a6bed7b70f39093642eb219511bb60e162b420dddc128c853102fa018580a92d12f432c22dfc147c580aaf9e86814683233ac0cf00cea068b01a200f40d7c9058d8d194124c89276245a584c6f3a0dab03d12399c8942d69247d70b5b9c0108c64457811588dc28ceb21b6a1e81163634652245a584c1b560e672250a8fadad2407a245adc00e8344219e01a0c08c644578115a370c12088a40b4e2429a526385d730c3c655412802ebf513a0a78f512159e058a2b9e01e901cfe07662bca22178af3847876bd03437d81cad14398fd50df448d15db098fea55a298c86bc467b833d823de0eff4617957ec79b55d75aedad78c68a186004af14b58c02ff4c76abc4131fa3c3d122d6b3303960bfc14c643d0a1e8998fc06b946758353caedc448b4ac3036ac6b1806ea07258399c09308499691807630389c0ca64653a78e82d38343f604d058eae8753b21d55093668a195a6498eca9da1e5c217f80912090e165b8251968588a7f0b312139aafbd5d6cae5e3bfea1be478742ff053190f428eff435ca35d90d788ceb033c033dc1a1c0d4f068b833d823f6535f29b483cdd0f38d73f03d135d000f408a9f055f0ade82c74dc7a8a18321c7627122ead36570a03d2039fc1dfed71903b315cb0ae36d1432245a36acae5a0eaa425e4dcea485d6a182ff053190d728d76435e233ac0cf00cf706870345c19ec11fb2b63236ac8916d11a42c756e8a3c3a2d783d1410010862086703b30102919d48cef467b233ac0cf00cf703610366c0d7814c68c55085e2b7895c181cff5c16a2875a6aadf48eff6b7a81e900800849a688d211b011b4536e1d4d3d177b8147876b7a83c3c1d8e53670ea90b5e075da1fd01dd54eca117c0e7f2b60216380f4856e823c3a3bfd16bd5b320bfc0bff0a6323bfd0ecc07a0435ca1ae91aec8d77435e233ac19dc0678033d033dc1a1c0d4f035a0363c1a2e06b0067b047ecad8c8dab073715b2ca2861e8a19548b5e055f075ad19965c3e1cce56a04653a2d7818ce535f1e6f049a42eb3122d1b560e672b5311e1d0bfc0bff030095a81194e8ca643d203bfd0ecc0bbb4318018c818ce149829b883cdd7b80b5504252537683d203bfd16bc56a005c595a783d0417f86ae61e8a6c740766108eceb8848d53729d8ac48ba8a1ce8086438297847d68dab070b08e9e48ec2eb96b0486420735a2f291b4c05f2039082bad16962eaeac92885e078b83ceab41424d909412b3a1e9c8670078b03d2c0f485674aceb049a432a3492053f41001101e53cd0e9104f2acbb079eac890acf2b3823cf8ac98468a1e7c564c073f81d98acbc0eaa6b3081e78acc084bc03d022c6ca3c4d1f8801d0681ac870516077faeb9c3d043aa90b18079e236ea6fc50d728d76435e233ac0cf00cf703408345c19ed11268dba9bf146bb354ce37d42c7875a6925089170f17078b159080f3c0f4e69e68f3fa64908c68567958fd574d58b03d0413981e7407660200a2eb9ac50854a054d02a6c1d1e0fbe03f09343d1f8e86702b14b58b01d6cb55e28ad04f202c6012f26abd57f078341e90abfc0f4b073f83bfdac22079e07a7219c00a2c4e1042ff0d52c1d54c48b60dc938303a5c8dab05af81c4479601e8aa4361e8209e404bc058b01e7ab03434591a2e8ceb033c01a0419de11cd9b07560166a3934f81e9c9bf1a46507a0458dd21b823946bd848d03d2eafdc1e90a9e807a6078b83cf8aa62360142ff03c58abe2c538a933079e2a4ca2b3c766e076608d103aa91cfe55ae44a3812691e9c87a0433806fc50d7286ba46bb235dd0d788ceb0677019e00cf40cf7034081a481a7406c8034a01a841a2e0d9b034e033d827e4093f5d33b34a00f348a4e05c701e85ab7a07a25bd8a36ac0dd44544024cb33bc08f03cde0ca88caa54ed0a9c40a928529052f014c80f38b064032e2d44019740658431c4ceb87a721d980f408670030006fc50d7286ba46bb235dd0d788ceb0677019e00cf40cf7067d81a040d240d3a035201b201b3e0d1f034a01a840d680d1706cd81a700d600cf609f90e99d9a50079a6aaf01005923a87a146d5836a80dd44544024ca126108e008fb2ab981e8999de0f3744f5011e8204a081f43ce220fc18ed4dbe08008401424d219510910090e12d12207da2b00410079ba1330086cc2792aa11259808440420032c224fd2bf0285e0800849a449b216500b2255470b4703cddaa9804364210154f808c487a2444712579127e97400dd1040042228209808245542514b0936447b829280932adbe2ab30520053f227d992cc6d860800849a442301080084204624447024fd0b9805a4464b05a2833c0345c9f9554741e2c552203cf154aaa93c1bb1169c97d20b10459f1e7533de879fa46881cfe076626440eaa965baac710b100e7f03b3511b9a8a15400566e09366a7f2d2b1aa140499424c35421090a094646eda37791b5606d80725912851cded5e60dd0d23397390401447b0207d0da4ba1606d301ba05faa126252f8344698ed491d46d5836a80dd40e4b246ba12650930b44626fda469845f03c580f4c079e2a6fa16208916c1b90a2988609280e9e3a06d581ba80e2254e0078b91cc43b1833f60a93058a85c50f172a5c95360a9b43adba9330fc769e6cd0f8200a2eb91954d4ba454d81538103607da42c702e3c75c09c4e0a299251c43049407487c84418a76a865c46d58235908d48dcf071b0227c08b837a50e8da5054246504643d042bdc1e7c3adb2a4cb52bd596ed46a423c817f897381266a94485941c25148f469f4b84420e512e0ca7f08499424c2be2599234fc6923a8dab06d501ba80dec0732073381265a9301262239cd806a928cc7668a1817fa072d520914fe54905814a6e4aa468c099149524621954845c024289dd95e1e8da6037e039ac3e32065c46634a848200ac0cca8f28531022e012148204081f441b08cf849b232a9128cb0264376237791b4c06d80384839bc0a928532032e32a1118bed48e126c84a0165ba17f8239cab1c663b05d7ca89cd45e46d58a9b881bc32a9a89c8dab06e781ba81cbe0499424c2b1c811de048c545f8a4bd0cb25a860fb0b55e85734d5ca4870f3e03b301e6975b60f3f69e683d39a7f607a1454f9508914fe0a4a05270293c68588f37648ea36ac1b5406e6037501bd00dec0716071b0392c1cbe0e67281285a850932cc7e05e5811c011f4c1334208017f8298c8ca7435ca312e35f54ff469fe491d4ee3a1e711b560daa037501bd00dec0716071b0392c1cbe0e672812812610f44cc7e047d82af8826685fe05ff85319194c86b9435d218d819d60cee06a781a500d420ade450bb145c4d5424d90940a53ea47a53d905c7024d95b7c09464376236980e122fd60a9353ee42c401e7a9f0d122d2ebe21824eb81010c1b56046a46e7811700918d27605d5a2e7a9e043c5ca7ba53cc1d6d8f3f856794f34a7b20f3ea6e50caa427881e691e7c0f4e45270293ca47a065c608a9044d1b5724c2159f4d7a6abc6eda1a34c84f467b83678a38c10010934d03a4493223f80900de6a6f4a0caa42e302e389c7c19720d728d764675819e00d840d9b0a38bdcf86552713828a6441e09e531fe1854061604d5159782c1211c8089257f60800849a432a2196118b60a57229021480127e88fe05cdd3799ee7a1b091b0c86c44675833b80cf406b903680352c0bac8c2a13e022eed0a420c578a410568a2b305d6432a230a80c2c0c3a05dda196118ae514f436821b4519dc0678035401a7a958c1b311b368ceb033c01b081aec14c68a490966422d0d53048fd04cd298c86bc5aa73b5b85bbcc738513828a83de457dd1c8c2468471c950ea4d9503a44733550851394d05ee052669298c8adb9a63049a453f227d909628f36837f04261454df3a0c900670030103c581e9607a429aa03ffc1e8e8f46a67f091a028b02d98a6885348427902c6809780434073f8d2e437c1375a1d4c0e7703ac14d0dfacc22fa6ebc13c89bae468a124c84742af30f3f699b2130409800e7b076381e040ea884f293370f3b294da277c09e004f1027903d280f4c0f3e295083b381cfe0f1703a0032a98f0e85b0077fb26a90f428eaa479b21e69a4de4b56208c94a896c028540054314b14a5a241eb2987236980dd8093642e302e382e8c8f320802893645d7232a90db206e2037401be40e5405c605c701971a5ca4ace44a3236ac1bb48e36072581b501bf407392976a22dc1194081f542e223d813ac0cdb432202f29157524c608028caa4467a2268103e848804972167296ac10051954845c048714b19119e892e4378a1bc91134059c06d5836b8103e8e36037f016a50b50866a021704ee86d3a36a90da80dab037814b2075aacace422e10a6865522e7a59954ad0200c1005126c8e6b439b239b91cde8da6036a036ac0db006e20378036a81bbc0b8e02e90251908b8096f68ad88cf82002175918540bbb42a802b7d0ac0058402052132813f685ec420a01af927f2430aa52e5ffe16ae527023450c7602003145c6ff6102a1dfe8740076752908234a32a90dc486e446d3036b81cd60e4783d907a6073f83ce80ecc0f3e02c514a1116ae5286478bce37878b931ce93ed49c01e94478745bb88ac545d6c70a1d55527823c3b45510b60526f1d7507f242d849de8390a39191b4c0dab037601baa4cf422fa07a440359244b5991cdd0400424d211b011b444921d4d0ddb46d583cdd776e1e720800849a47ff823a808e408e71be282d9d127e840a42e6011684b3412690bac8cea068b01ae4239a093f4239017d01776cc9a469da33b80d040d0f405f0a57052b01961127e844668ab0ddb070b039b8995703f2183c85e82a190e6b4737239bd1b4c0dab036c01ba01b540dde1ac6359c91ceb44682c6012f26a4c12610932847a023c125483b7b250223f68b5f068b233ac0d900650464fa31bc0c725fe616be11cd1a17af70186f054dea2f0102a1e774862187d35560ce1479ea420866e02a4019d0223cd1e747a3017f9dead48390a8d4822a3fc8f461deaa19200ce005fea3cf3cd268fda36ac0c90067028f3a36a80e220e4b02ff3af6888f03d188a5c3d3a79a48dab1da08f4e82d906fc50d7286bc4675833dc1a1c0cf608e68249d08e90f0e0da4a38f024c2126592928a8f92a50f4603cf03c581e740f3e28eca144814ec0a770537814581e2e0f3b03b34e3587a583cee8e8c100116be43931f4c0d0bd239b45d2a38a89df027903b38a3143b111deb236ac0e220f1708d1346568d543c5ca3500ecea3670400424d2f70c124ebd1c124d0d16468ba33ac0cf006c806bb0327d0ca086280c609b92873f93841097004c103d203aa90ecc518368c4400e9f9c040360b3421781cfe07a4020021269a32888d7023602368a32a0ea6458b1465c69c40ec742600ec45a36c3439400e1a220982f366171651890767146288f0ebb1128bd8eb4c0ea885b21d7504c11d550b168de705b228c2afa608e6c16c87d311dca0e800b16079f11bcd10bc0eff426003c5e7084d1b670842c5a41941621e6441269126e08aa9c1b0b7a1dff048121f7040aa0998ea6836421b2519d60cee069581a000d3006d0026c819857a9a09be42e10896821109ab829c84fc91a2c868c4675819e81a5e0d2e376f089a0245081f82c23a038200a24d908f4047824a7060223c3a2d980b6049971d750c1a2e390fff066f851c50d988ceb06ab81ad80b08104142c0211242e2419200ecc503946d58376c0de20def06fb01c781cdc073a286ba39991cd48da6036c01b480e340dd72895d11282eb22eed180cbacf0d730f3b07a583ce81e7e87a403cf053191aec867806cd8195119548c270617818586eae3cda23440f3f42eb2180417fe0eaa43d201e7893722eee1cfe0f3b2881143b909e011a242c70fb440f480f3f47a581e8174128f36686fadecdd6ac1005126c846e046f0237c1db60edf03bd03be80ee2d03b049783a9d0ec8c0f442d881dd10ba43ad5432005a987a581e788f0ed0e443d203cfd1e744bb05f688846c77fc1e909344bed1079fb43740f4285b11dff50db75ab08fe20dd064005cf12b3914cc7d721cfe0ece079d03cfd1e765083282101e900f3c0f4b03d0b1e1d0b620eff68612277c09e004f1079b21e69a0f2d4be175ccbb042c701e814228211d28392217852f84c766855a2f6c6afa504642fc142b01954865c42e522e7819b68541596f0662195504004200a24d9175c8caa547101949a0ac8640085602f780cb885c9065d02519173e090e024c22dfc199406e846d30386c1c56071a0593016a1990e056644db03cd9107e042c1d6e8102912dec1bd42a081838138e1e6a75aa8bae432002e78194c8652656722f6c14cc113ba08d0bae43200d6e5194c865242fc02f6e8234100112344c7303d0a2a7c15be8abf02b001029a0a414711c432f73d17960c1706c3233b81af650564625941500bd885ca426485d7c185e164e080c0f368653aa38a8234312c0c633a460bac86cc46cda33ac0cf00d5706bd035d8177685841bb722cac820c2eb9186c0bca4db586068655217f8194c8ca743200198832e413c88c0c13ca4cd53cd035e436a80dd406f4037b037fc0e080716071b0392c1cbe0e6727aaa277c09e004f1053d014e014ec079e0767010051cfe11a2479fa3d2c1e740f3b03cd21638a00c0eff5ac6012650930cc7659cd8122048d285fe05930207d99f606ec565b8fd4011340da6268393a1d0dc407099d190bae48d121e901e760f3643cd216380f40cfdf442f047bd10ce0cea467b233ac19ee0d3a06c581af0298c478742d8824780f42b5736483124101e6ecfd427f213f4d131c0bde248289fb865d018c021a28bcb062dc6bda7b091e1d0b6207a15ab9b241892084f8f27d1817189fa6864096450401449b22eb91954865c4735a1cd91cde8da6036a01b600dc406f9038a01ca80de00dfa072d03778926c4fb305e5242b09f4ca9d5044d02328128c881f45cf814c42e6225be126c8bae461b017780bf40bf6030893e9953aa08ca04a3213b90968dee6126c89cb5e9788cf849b22eb919548bde0868a13456aae089a27c8019711cd68e6f46d301b600dc40dde0467a11706ac8251a166efd4208028bae4465811989f10841905ef04d185d733dd50bbc28e245fb017e06aae4f7c5faaa14c81cec96ef09dd0caa461b019711cd6cf6d46d301ca8308c2eb919548bca51d1a42b00c804f630b87a39ad0e6c8da6036a01be41bf40e5a04e5b24d814fe13ba08028429135f0bae42ff053196ae60ca64653a1e850c8405b105e52ed6c18cc3cde175ccf1242ff0d5cc194c8ca7432101900190e0bca462f831980f3c0f4b03d201005126ccf324237023781cf40edb03b8a1dd11dae876a601f05319144c0764435e216c411d40cf71aa6bdc0859303cfd298c86b946bb21af119d60678067b81a041a2e0cf6079d13c891cfe11ef9e410e7f278c03cec1dfecc7667280d6301d54ce8524ef87a0848d047ec0f42b438079ba16c5dadc39fc9db2885e079fa1e780f480f4b076713c218c6647be08008401479d12d7d1e760eff42c713a0498e60499424c21e810f3887a1447d8122048d2b441040fa1bb10820047a0477820e8106c0da6020523cdd0df20422051309ebd175c8636032102f295e1e10ac274401e69147e4edb1ada8abf914af145e14dc296728e30ece03cf01e901e960f3f479d12d7d1e764ecf675fc2bf82002100596be8eff42c70d63098e6049843d021e850910211d1a2082a7c103eb52a15bf05b125d8216380f4087a1508e8d104080085d66751a51c50d988d9b4675819e01aae0d7a06bb13a3c08148551056fa2afc17768bcb0868a312c0b08ddba0800bdcf43612361919d60cee035c835ec9d1e040a42a882b7d710c8bcb060b8434518960c6702f62132879bc17590ac032cb15bf0a4f0b422152550ac233e09e8272e1954a9da0cb90936465521971801039be091304c292c2cb42273b212241b560dff038201c581c6c0e6782610caa64b0a60041b5606e60375037fc0e040716071b0392c1cbe0e6704f702c987ea04e50272d25d7c9cc2a8c30e43093645d5a172412ae092f65a502d39575424d91954ce3e04a32d6090cb886ec46d301c841995392a08028b9f0487100f90b508418824d040145d7232a9175686620868a194917bc0b4e0280100f9083023ea126c8e6b4737a36980db0072106ef13d7858d131cd4de42b3c1cfe079e077fa100509804e22442f021dc0870087603a003ce80f480eaa47a583b38103ece0f8c0f0f4b03a003b388b0a07a4270a222f81e74168e5e4c2f3951b560a8f21bd45958755304fd2d1c8a8f79cb48a58f0f346d443bce03844b846087252392d0e4c8da606d581b600dc40ddb06d7972b8928437a826086005d69c10010978342f5ab689278835a1bb11bb68dde46d3036ac0db00e660725839bdac1435a91ad68ceb033c033a81a0d13069bd12586300249615d69836ac0e220e4b1a233cb09a45236ac1b54071107258eb4da4d523fe3c3c33a919ec8ceb067b81b200d78d1160c05258a0ce00602227c8f8fa3b14100110541332080084242bef0f4b9b5b0bae45cf0190019b68618082e0651a2344dc0820021269127e889744af81051a714f349deb536bd93d64d4726a4a17f8194c8e664733a36981b5606ec06f701bf00e580738070b4da1a277a10d09a6520ca16fe0f3f42bca2a78185e454643070223c9b3c85825af111cda6bf936789ab1364e0bac888f0463a17d00d028bbb467582f3c1a5614c3461784d9879d83d281e8c079a48359360d0d028ceb068b030bc1e6ccd8644a3cd85a6b40936849b335808374231d118c888e0222bbb9849b2473519d48cef4675819e00d020d2f06bf8345c0d2c4d5b26ac03cec1e940f4603cd241ac185e0f3666b20a295128e09465bd7814c43eb8d4be093489364447024fd095c09464527015250a64d3720bac888f265fccdd8617c546a6a386fc66a4c29b80a74053c0a38a57d41b368d9e433c033dc19de0d1a08e6bb7a9b1d0473627741ae51aec86bc4675819e019ee0681068b833da699c29b80a74053c0a38a57d41b368d9e433c033dc19de0d1a08e6ba678a6321af1208931f61a5e86984675833b819d4068208e6bb5283070223c9a384d13467581ae40d981bf10a5513365995e4cbd99270a6f2689a33ac1a5606b90df88b49554d689cf09b3068126644cd9833a1251c32941005175c8a9a054d83ee81f7e07da638107d886f7237bd0df08da606d5836b80dd00709071d036a80ddc37cc917f0401437ca1be91bee8da6036a036b80da406ec037481c281c7cd77216b532b6127e86381a881145c2bee285e0bac888f266ca1a050d048d064675833b80cf00d2b034c01b0009b2463b42fa02f3c6034100108c488c742100eef9104c08272667a33ac1aaf33261a5604d9231da1a6519ee0d5b02c33ad1820021a041a5e15fb4231222ac139e3bbe4413463b84478ef0c231412690ca88534029602968127e86584223132cc09d0118a0d048cee034c02739a2ac1951148c42fa0ca8862a9951093644bd825f84a34705dda5c34591a2e8d1a4675819e019ee06c206bb0367837e2eefe0bac85e605e789bf82eb22f3c179c27ee0802857942bc220ed1cc516d453f422be4d6424d969fe848604878293c128ccc0906eda36ad3bb43d2e63fc24d9128ca70f45cf814c42d9c064202b305a8a4dd499a8b1387a1835ca35d919d6067803408345c27e526ba53b4297c1a9bb58282ca039fc1e760f4a25ad91e3c976ccc4042ff018080c020bff056d82b583dfc4c4a65ce03d2c1e2c076603d212578093084995da621e8911f60479047b01ae91aeec9404677019e81b4c06b40358039980b220ca6431b0b4682eb21ff81ff4077e03cc12d7417768ec6435e24110850d30ec0f480f4b078b12d765d841920146c34fa5c2501e901e2c478742b5015b01e964bb0445f016380ecc05d6479d01e81970c07a26601214f014de355f43612361919d60cee035c81b300da04c141a53a8e5c17ce0f3745dda305c4f808c572e390bae432a230d80c2c0658465d130240f388a26079ba23de5dfc1904190c14985da40a25911ec0aba923f040065e181261093288fb0238011e411ec494046d30399897a88a6e029d014f828e286cc46cd2366d1b3c8ceb0677019e019ee0cfb068d81a840d680d5f068d016444f5e863602d22173020dc8b7f02e302cec0952a8e202088a25910d48641228b879c9aafa1b091b0c8ceb0677035781ace06ac02c889f01183427af431b0169152c08b8602c28aff8374a1b500e303a1a97250c67024cad3691baccb9c42f7036b80bf207290c0d0f1625b221920146c34fa65d44bae83d203cea5afc1e901e740f4b03b303aa993d6630a0b1c4b9542ff12e7009308499423c823d892808da6073302cec653c1ba11bae8da6036c039281cd60e6a6b014787491c83d2e5c8cb2de5c1c3ce8970c05d643d121e81157c211d056fa15407012147170ff0fff059f0abd05b5424d90dd086e946eba36980da806d80376038ac1c940e6b039c036ec1cd40946459385c5c5b7ccb6c447b125007cc2177f92190bae4655327d85aa80bca432e231fc0ba452820f484b5d08d403ce81e96076624cd0eaa88d403d2e4cbd2c8196844b5608d402e2e5a84d631966c8da746d526005173d2caa1e2c07a403d023d2c1e740766968704014375024bd085004892519a1064806524cc755419d0146c0b8b065532cc4966c4b390b87a30da558424d919548b9f946b0caa5ac6236a91b56eb5292f819720c800b9e2592ad6311b4e8daa4c00a1b501b5608cb03780429a56752a741c6c0e671fa822cdc32943c58962a8a8e051b02e2c95c84b0408d411e1d932e49a4945b4b0943e901f50961e07d664d24a2a849b232a9186c067405c59288a56c41e9095c4cb04433a02e2e58141ff9934d28aa126c8caa461b12b616b188439043701b491b4e8daa436b236bd1b4c06d406d5836b80db006e80717839980de0073906ed839b869148e2e03930232c119c0b27940d0ffa64d2ca2aa56f219d00ce40ce793bb09364655230d817164a222516b2a0c957a4a37432c92b391b564acc423c8251995221bb2126c8ddb27d9040146e781ba80e2c07190733824bd164e0428252eb27d89466949802980106a52d41005126c8caa461b12a8109280428025a128cd08344aaf02e301971952239ae186c4a9105d7238ac1c940e6b039c02c9c94b68dab038c8399c69bcc9f61abc94a1a54e100f90dd48dab94b70401461b023d811ee4a3342148213c951a8a6604b7a377d1b4c07140390816405d5ceb551b560dff038201cc81cce04f622a482cec51c47c42080289366537a25b812d44a5b46d581ba81bfe070403990399c125e88f6047b928cd09ec0429028702cecfaac2eb91954ca53466d0335894b68dab06e781ba81cce23a346532194917ec0c670be192974167624be0802842809190c366f330bae46e78399c69bca3a342462d61c653410051954ca3f2521100f908504a336518a18c00cb887364737a1b500db00dce06ef1278024641ba91b5605d269150936423c823d811ee09464376236981b94d516126c8caa45c70d5044a3410057a6410f20802841a1a6f236add6ad28a40fd8c9c21fbf06028f0f4a2443010e7ed935049eb9357077e24f58ec69ac6210e410dc06d246d3a36a90dac8daf46d301b501b560dae036c01ba01c5e0e66037801ce41bb60e6e1a45238b80e4c08cb046702c9c940c11a8932f093645d7232a993e6849424fb02f2951c4c9e002e30d5e4519c865c42e903299096844ee175c86321579059e849b300f908f2094642e3017484e808a7f12df49334a6321ae51aec86bc4675819e019ee0681068b833da4efd25e849b44286224d03d03b0527488f1e8a37076d03e981f540f9e47d7218080b5c499a93a1085e079dc9cfa07a07598655219711cdc8dab06d50d630239c478764d2126ad935049a624d2c6f38301016ba3c3c32a98f1e865c4737236ac1b55151e298c86b946bb21af119d60678067b81a041a2e0cf609f904284118cab4f022b3b698b500ec683d1216b87a743ba90b5c1dfa673e1ffa673a3fea0fac85ae0f9d499f07cb11bcc75bc3cea4cec8ef449b43aa90ecc0b1a1e2a84fc88e1524d2126c8caa445f104cd92f28f4a07a723bfd1e2e05ae02d80d6310f4487a146d3a36a9300286d406d58232c0de00ddb0737125f00cb88b9e085313ec865521965d6ac12189f643c5c1e940f4e477fa3ce80ce005ae02c501e8992dc41d175b3054524b501e810b1d242e7b9e8d86467701b4249e419510a6c0a571e7c065885b3410a86ed839181cdcf4d64788ce6e0b6510be08028936442d8207d083808d64372236b81c8e4135175709364369236a91b4c0dab03710376c08d4c76a11ad06d2485a3c58849b239a94e647d6208028936442b0121603e41005126c86d20376349c828c83cdd4f808c1a0290c89e89fa1c2885d7230da393d183a378d1b756c744286133c20fa08028daa03750dfb90930849946ed2377911ec06d4036c0207d1bf40e6f923d067423c811e3d5714d36824ccbf58b98c24d91bb60e16038f0b7dc4a3436a81b9e06ea024c2c11d2e36153e06d3012311b7406e2045b8229c467c32a9389c3eb205d5a2e3ca1c4297a08bc312c868c2eb918ce0a4a0868a2f79a96c2b3c914a0f4b03d203ce81ffe48d8445f013c8223c0f4e629901d9879d007a05b1d1213c8da693f208e687bf81dfec8241ee7aabd0185e06c242db22dad1e6c8ceb02ca02cf81a5648d7426c836ac8c8437b10f35111e9171040145d7236a80dd40e1a070f01c441c9644a151f5a12650930b44624628207d10b60aef42f90abb8200a2eb9102c083b0577a2fe8567437280dd03b04024ca912447d43ba916b63b9e6a960f4e5dbd83bfd915a8dab06ed839181cdc3cfd5e9ac8a686d501c441c9634461a4d0f2c00f428b5b0f4506482445a277c09e004f102790a74644ec313cb8e424d9195491a2479b21e693a683594207c840342f2c8bab4371260081b4c07a1437602d68361c1e8a905e488742c482c5a41ad20fd15ee0f3a07a581d980f483cce2427921e9909c0eff48fd920c9d0d5218d16be05b208fd81e890f4298012435240351cd68e6f46d301b600dc40dde241947269e7ea36ac1c3c0711241903aa98fa0aba61dfec8521acd228bc0a32079c479bb21690b291f6e0f42b4e1431c018e8612885c002908cea9ee7d1e408f1e3cca0f4346d00ca909364547815148b0a417e03d0af32953b447ce5e5c2387d0910090e06d305d5483443ce81e96076603d2120d81dfec83546178f155e26520cc0f40c7dd1d5504bc230708450239b1bc60b100b1e058d91ff090348f3a03d021e901e9607661d0d2f73d185e06c246c3233ac19dc0d16069581a6027e519020ca88f4b03d032051195e077890250766079d481183d211e58799c480c47552473636ecd52d7b9e86c246758345827e44802477fa28bc0a331ffe8de691cd1acd0eff879ba1e7178b31f6e151c0a8f0806a39ad1cdc8e6f46d3036ac0db006e806d5037780f480f3a07a581e818f2c3cce03b30f73d6a96c6f348e683bfd79ca3b051bf70a7687994310263ed8f7f9fa502e2e3e6419511ffe2af41ee7a16d10d848c7606758326d0d980c4f2e6d09e71aca42998200af31c49b41005175cbbd65deaaec4468ca0dab06db01b980e220716071b10599164c0a8702a28279c82f6343563d602f292d0e85f902fd015640b54881f442b02e3c0b900b06088304688200a2eb919548bdb02f702f780aec8564040fa226c107c8b8f02e40441808f884685a96a51b9173e418e45d5a19149ecc33a919ec8ceb067b81b080d791492151cd4c2151c100d4735a39b91cde8da606d581b61cfed1c250cdc0a8e0547840350ce80e6b4737239bd1b4c0dab036c01b880dd00e1f0727836a81bbc476442c402c5a3b7410017b86040a61e1c38ba3b5a3ad9826715461e2f1da6095479968ecc8eaa6099bcfa87552fce1e7343d2c0ecd1d620a2c04bc1d74b1d5c8bea929e061fa33ac70c206b9416d07a48eab051608e6c4bca3a5213c009e40f3e23a703cfd8214468a159e0f172392aeb4c8d151c881e744744475b304cc6abd15461e2e473d63a02eb4c75551cf982143aaa79f43ade8e60891a14ed0ec106fdc4735609991cc638ac3b191d5c8eba4515bcca858f3cdc877fa3d390a2c3e982393247bc6960226d51c0a3aa82fc061986178d52c1d54972b1e6d0f3a2379a21781e7c4518078b83bfd53b426e41bf703d390f42b06479950f270783a3f5953b426e41d820dfb81f1487be47e522899e6548450850d0afc8a7e891a07a58c42c1e7c0f178e010b1b779905348a41461943d2046888c7407662364c6f5835ca579519d604562f2f0da61b750f3a07553183889a4040042eb2231908ac08af1db491b8519d606c20fb6230a81b3c8bbb467b8dac01a351b7a08008cea068b10fc42054d8e88da6853e0a38a1b311b3c8ceb067b81a041a34e99e0ca8c4ee49f9234591a34b5270675833dc0d840d9e3e2b085e079d11b018c529efe479fa19c016363cce0f410eaa635d44ef867581a481a745b86775c3d3a6c7441d5020021269126cbdcf5ada81b091b0c8d8743622362919d60cee033c019e819ee0d16068f034ac0d720d8e036601a600d5806d006a581a1027e40c2f23200d805596e0648079fa3cd98cde8a6f233d024fd095c08af04a3211890dd88dda46eda377908220da6036a036ac0db03bbe4374037381c9644a151f5a39bc107e04985abe8d0fc2464100109348654449b8223808c484201ddf2104867b68b862e6d0c2a02002175917768bcb060b9195814fcc66144470118908403bbe4413ba19824d2195169d4093f432c22958197438fb03ce21e852930d2b209348a3e029a0d3fc0f38c649049fa22bc0c2c351004b32d4310b9831ee0800849a4447012a008c4c1bd02103bbe824d318f5692c12698a8cba1e5535a1488a46c183826f43aa90800c6234218021980ecc040a4675233bd19ec8ceb033c033dc0d840d9b035e03ce8fb6415140a321efe479d03cdd0ce0abc20ecc0f3a22f4214f828e286cc46cda33ac0cf00cef8beb11a222e5a217824720eaa62f9a144814ee053c03b31181a304c1a050d088ceb067b83629e0cc3ce88a8ec4ee8b9905d6627c917d519d606b9036603ce86b4c45ea22eea1aa50cf00d87061fa3d3945ba225a1777068106a7c5dd83b303ce88bb645ee451b45eda2f51156c8a8ebb1189513a9a079fad69889f245e409f945de868b2345d19d6067806a7835da28ac84740ae4c5420ae3053e0a38a1b311b368d9e4675819e019ee068106a7833bc1a3444541d339151d76221e828b6e851202a2828d80a3207a40755317090ce07bfa0ecc0f4e479ba3ce88ab43aec13eba4fc81e7e96ae1e673c4aa2c283cea2d7c1a911a968ceb033d01ae40d88d6168b1807a403b3116a41d6eb59b8273459922cea2bdc75843cce22cb03cfd82fc0f4e5e3687a19a16229fcbd541e811e7ebcac1acdb59a829e029bc8b2ab4821e7f3601479fb16340f408c2f22a32b4953948f73e15eef2962472457f43b3115f41d54b78f20e6c544849b21b492b1e92f346d3025a94eb41d988abab4fa07552de3c0f40c5714850a219819de8cf64b81019e019eef7a277ac8dab038b038d81cce0b2603d0a10011954bd1a1eed884740f4485725fa80a768154c065c4205232e94514d8058ab28f4e4338208f8ab3a3b192d5c067020823ea7852391a7852d82e684b341005175c8c36054d02a6c177c05e01ee207d882430297c2874d1b479fc1e6913cc3cda1e9cc0ac2d1d04004463b1138463514ad0a240f4b08d10c42e29b4195147a914de766e522e0c78196224720f3a03b3114c07554ecdd163714b61dfe84bc8a593b375a32b446a28c44b6a251a16208a2c8766091c83ce81e97148e3880175a1d5484f2228c0eff824d2195114fc8a56052b824fd0cb08b8660052114239b32b4080111a28a293ec00bad0400424d3141108d808da024f01de01dee0ec75a5e0d2fc0ee0b4bb458d81a216b5c1dca24720f4b2270a29dc0a7844fa03aa21e044228211d89a30f3a89e50cea467b233ac19ee0d4f036101af141543aa988d844ee1db50f3f832a2d8e889c68ceb034081b0874ce8c3f468d2d49c1834485e1a2c06cc86e105d6626b81d600ea8a11d226ca33d96d60da926a96b68b81f744c303c088450423a44d15e2a93f2832a313281e0e8b1b03c22eb3886dd13060bacb7561b45815c5118e8abf08c48681825e03cea25b41001118e88c64222811582054361d1b148678067b81a200d0912b20934c36d46758345878328d8a498f033dc127e868429450926624f892787cb2e8203e643d390f408f3a03380fa62226c3c5c1e75124e1c960e67691704004463a231908284e6e08028bae46430321c179485f20575a10a856741d9a247c2c69c29c14588726124688ae8a76053b9120c77fc38581c8c0bab449b232a9758c9115466d1769828b0289c1454446607a583cf81d548f4e43d2024d988d80f37479fa1e71776e8dab1deb10de8858642cf079b2445512b70ca6163435a60a8024195f5d436ac1ccf117210bc0eaa48e6a10d024720f4b079f03d3988b0858c83a10ca74653231980c6252626c7507421e9607a422240eff820022c686ec288c742b9215c51056de160b1837f31d76052a827e4e99e885a885e0755213c8086811cd4677a19e01b3614711f4c110d985c4871146d58ef5886f4363a0fb50f4e479faed051b563bd621bd0d8e83d0419c0799cf1b623440401432a30dec8790841021f983ad81d8c867006178fa607b86439303ab23ae969148dab06d501c10103ec416620711fb832a2f454124e89264757211c411f64402468b2345d1a348ceb033c033dc0d900d7606cf01941193e98c12459049a449b2de74127e8ebb4257023f81d5e8a5e026b014450c8a15670a218d5704a3412f087dc3d3a0934893f458b10658200212690ce00c2f21c98f454124e8926420b0105008e243c94675834581a5606b9049fa136412be04604341234191a0e8cee033c019e80d300d46036301b281a960650464fa6d75318205244d8a1265858b436d8755212f087863063217343b5820021ae51aec86bc5ee0233ac0cf00cf70340834381a2e0cf6049330ec0205410018728040a61d6b0e4c7a74126908fc4378127f09274493211f809000f4e5e8a90e2c87428ceb034081a1486f023ba09348654468b0351c127e894b21bc234191a0e8678033d01b281a965e127d303d3a1a1c868a4dad833ac19ee0d97032826d58d8641759870c868a4dad833ddf1c412690bac892744932239808fc093f468b233ac0d9012bf371143791d553bd6291704bc86e70400424d2252808e2139b08c1430d079f10b9a1b0c195174ceb5ac29550400424d21a041a1c08c744632249d124c894a020a0211c12be42921e6c8b1621a9a51c50d98c2c8067583cdd0d0243294463a231914943b810f35433f5dad90b20868807a05b1d10d28124e88e776950d0e4344233ac0cf00d1606833a67a007223a8124e8688433c2003879bb0ca514940a4b03cd2445585d60dab061fa392c1cce060e03d030cb01e7ea01910382d2e40b28f6d647d6b446217d8ca78200a2eb9862007a05d0483cfd2b98161302a4a14c8758c8dab070d0392c1cce354951f5ad118194e8c66063382f2917f40aeb420d0abb82e417aa8633018c5abad0b8d85cc42cf5a328ef591b5606dc073383cf81e6cbaef44f30d11847d6879a4653a2c5a17dc306d394c2eb985d642ee079baeedc18cc0c6705e521e8517ce06421ea20d6d8aac4ed6c85901471777f06c246c5233ac19ee068476a50b16022c0464046350b1e16ec1005175c8a9a054d815d83ec50b3d77ac8dab038883cf868ce0f36479fa27981634150043cd211186b4c231e1e6cbce803d0227980f34860e0447b9ff9e8686cc88cf83cf86ac23bd61e7401e81215e1190744308be209983c5c0ecc0f4b079f42a2849b221dc0aec9456470fa1c410e22871242a2813d01b4c06d406d5836b80dd80e6b06dd8371c1c8c0dd605d5a126512ae51e683be851202a282a181e7e8b1e20f501e901e750a3608028caa4e9a0f71c1756881f42e302ad827cc865c4b4382e78567509dc79e423ec46d5836a80e2241660f7f30a081dfe8a2f0f390eff428c81e811e6ec2474cfb014e016fe061670970c1a0290a72fa12a2217875a68daa4c008ec441b5607a243d02f3f57b9c0b7f1ee7a13c414f405380aa5909881e9cbd150b1618ad828d0f7951e6e8d0f4475033b81a4c0d3b03590df1c13f6859a42aa02aa826648fb11b560daa070d01c441c960e6720b3108c00f40c23a07a7309017b9e85890e2381b093ede86504675c1068c56af3984fb03cce0ca116ac463b3436828c0d1186934079c5e5801e850f44bdcf5f0f0f87dee7413c009e20a7a210683d391e6c8518028d0f715688c349a0e9a01e711e6e855e02bcaf2c00f428bab454f01e897bca88ea05bf82e5809040d0e4687a33ac19dc0d67035902d1d0b34863668ad04014daaa263883f6081f441f907f47a2a18ad4b1602eb91e6c87a25ee38f2c10ac8aaba080088262b2d0bae4655230d81e6c879a4bcb222681b8c86d4037d0395813968cc70b46217c0308c2ead0b8c50e20f480f3a20f108fb11b560daa03889059a0ea4f3e9762307520904f826827e41d644ef813c01e7e8b1e079b274b98372eb4e83a506fa15ef074e0f408589758541cb44f3aae9879fa584c68ce8dab1deb07a09d0b8f3f849b28f10673686e846d301bb01bbe0946429881170173f040e18368e2a83743cfe0800882702088582858f41b486d5236ac758c91154299176da0c7aeb4d0da48da746d52ec4425e6980106d301b501b56070903900d228247241a007a721e850f4086707cf1049a432a214700a3c07d643e621f390ce005890e2381941193e86390eac01ea92c6637ae222b0f3a82ed0bae45d5a16a5169e872143912245c122c05fa0573836980da8140505e5238981c4e461269148dab06d534e09d888ef591b5606ea0388bcdb87a721e900ce0416d032821b290cf00d871ee7c16ca0af81e8176223bd646d581c44743404015f5f21720160c089b08b98f1c42bb505141dfe858910048f73d7c3c0c9f436121b1119d6067a06a58e8680bacb42d20a6829f92f6081ee147c17b302a4ab55d0c70079c452f030b879b4f9e04fb007a15e7ea3cdd11eee0ae82700f3f47a7214581dfebcf21d0d359a879fa2c787434d65e12d405a609190acf07a5c10a82c73bd685d72321c69d686524653217e8521285aa427b2319c593410a840fc32a90dd88dda46ef236980da806d8038481ce41cde05495faa977482c70ec44da9c321c7eaed3ae0c30066a694f093646e38376c1c2c353e44a3211700a623343119f07a4820f09bb5ea6899aa07a255c831d018e0d864f1b50e9c24384b7c1b890dc88da606d7039ac1c2e3b1e0a93058a108ec0ee849b236a92c9a8dab0250174982609039d0b10058e073f8e7ec3d0410010bac857142b92fae9157e082e7b8340d9073fbdf3849b2246816f62cb710c12501d2072b42c46d5812d01b543458128d0af72020a144814ec0e7f076703cec1e9407a6205d22a3c0ce80672067383cf808028936465523d180cb88e6e46d5836a8817e844102213dd2a05db02f105c4145877fc3c5dac643c5df9c43d188138891a03a01028d0c900a2b079f102ac1e2e40a91deb236ac1e6e902560c90f171f55a16e4808c058a03b303ce874348dca1e2e0f4e45bd8ec441e7c358c1d0d34ad877fa17590a2c0a270515101ed09e8164e4ab3a1d981e2e0f3a079f01e711e9c87402026a16280b703b44508e854b01b5636b1164bb4eb849b21c851c8e8da606d701bb00dc83dba128d406103a00ef591b560716071b0399c1e7c0f4e478b824d9175c879c479bb014d190e34eb43292329918ce05fa0593079397ea009161a8e106c83a0101500fac077e02c50847442363d1a1f5d215c90fec8aa605b70fe782dc03ce80f44c04d5e8d226dc10bcfeba0ecc0f3a03d121e690b143d1a5f7c11ef842f03ce87a341e8a0802885622570e7f03a003b3a01ec28d8497cfd6913be04f00278829e814f60f3e078b83d181e943fb31ffa23cec08028766079b23ce80f4c079a444f90034800c0f4e60090fff91b4c06d20376039ac6b18081f477fa22dc08d286e446d70391c7a6a07a242c502af80ae2bde1801d0410021c83bfd7b3e0b8b0f4309364806af7491cde845c036c037788365000908720eff42c536ad9fff236980da4058a7ffb06e27ff7358c1b568eff8200a11a5109e081f46d5236ac1bb6d7521e7607a61f350f548201a3fe4432407bfd0ecc0f3a03cd22468113e3ebe45bb0f62c3d0c1005126c8bae465521d981e9c8f36479d01e69372c889f06d5823597d7c8db6037b0392c0dc48dc646d301b500dd80ddf037e038980e700e27072b02bd8171e05c805c58d2bc0cb8894643d0a14c87f32845c040b0104012debd5d077fa12181254092b17f52fd94ef0421787f388648033a01e981e761eff43b301e6923de889f06752faf919d60b7602dc0353c0f4287a242c502af80adc85526df707a61fae0fe6079b4f985faf41005126c8bae465521d981e76079a5f3506f74372c889f06d5823597d7c8db6037b0392c0dc48dc646d301b500dd80ddf037e038980e700e27072b02bd8171e05c805c58d2bc0cb8894643d0a14c8095c045c04b7a23ec7ebc881602080fd901dfe84860495024ac5fd49d3d430c3dd988f7a10c419d4901c467582399a23cf9d82d5416fa1e6c8f3b39210f467eb13f2e7d510f3a7e91065244d7358685d72d5cd0c8035b942fc23a385d722e780c800b4f4653217e91d1c2a3c7e7040367dfc866e054702a3c0ce8067206738fcb510bc3f3d5f970fae878b8fce91e7cfce27e60bf2e1ff709364735a39bd27c48da6036c01b881bbcf6e2201a8ffe42c53efa86552fc551d940eda076f01de40ef8077e432e239ad1cdc8e6f46d3036ac0db006e20374036a81bbc3f185ac63f1689f12e0147c803b1e7e26bea81f5d0f3e078b8fc257e1c3ead1e9d0caa5ac6236a90f4c0f4a28ff3f075f540ffb82c5084747a2c0571455f830bc46fc0f7747ff1c909f77221787dde0f3b7df33ef343a70f3e7ded28a2460da29087a503c5c0f4cfbca0ce0f46e76223a1a0da9aae99f423ea39f5981d987d968f3b1f6983cf81e2e3d1a06178559c1e943eab0e27040c97d640dab05d5a36a81cce0b8f1f6ba3ff9146cfb4219549b53032e22e783dc42dec0b72f90e6b1894423eb43ffa1ccc8da603690d631dc6c17597d7a947143662366d19d6067806a7833bc1aec058a02b8ada2d13ac4f8c46b41628423a36ce1dff040042eb21628423a3ddb1b588d7a42b8c19c1f5641c851c8e8da606d701b91f32cf90077fc2e2df54cd6310f4cec467c9e058a1e8b0fa091bf41df916f63b1e2afe3e8f1831be9b832a21941193eb445462732d487a72f46c0b14874e19d48cf64675833dc0d9006bc064fa1941318248d20f02b85743eb22ddc0b720ceb033803e6d0f9c86b90db8b445848d03ce9f3f41759175e0abf1c308571878b048e41cfe0f4b1f1b8f97479fc1624388ef1b608028936465521b480dd80ddf07358f984103e8946432e21228852c38dd0e388da606d58371c08d488d6444d8227808029d6d126d068a4b1434459f26210c410ce3e561f1e810017bde102a0800840903bf2d2f07c9c0eea45b70f46c773c16287a2cc86a0800be47420481df96978f9027c7a3e411f2122db87a341fda7c743f9e0ce0058a1e8b35aa857bbdb987e3219c00b14eb5e7a883d2e1e9d0d9723590b7602dc01d980f3c3df17baf041102090124511fe093f42e094608200212690842042004230124511cc093f42e602599168e8a5b0615063e82413e1b829f047ed2932f73e0800849a5f04851c47b9e86c246c3a33ac0cf00d1603440124508e808e6047505659127e842247ad0400424d21b311b348d9b46cf233ac19dc0678067b834380d420d37068d0124508e808e6047505659127e89ea0211160983d022c5dcfdc3cfd23de8cea4677a33d919d60678067b81b081b3606bc02c51f6c828d014601e6eb4390f390d4f4355233ac0cf40d160344bcd882c508475ea7c467027f82f2a1e7ebdd343d121629e984f4683f842a3c201ab7ed08d305896abf06c246c3a33ac0cf00d1603443cd882c4b297845b86008235416f1a2bc1814575c11d02564f1b6177686b946bb233ac0cf00d0e068b92a4844f0468858bba04823522359116c483a175c89274493223a811cc08fb0abc854ec6b12079c43d12321c0b703bd646d581c581c6c0e6711d1a2c983c9c85fa194d3d930493a249911d408e60abc83cdd2a763589052501e890b70d63a08008d0e4344a33ac0cf40cea03550f53c20541001080285d645d723c5c0f4c079a479b2227c372c88d646d5837191b540db603730392c0da81b53437d016e00f44954b1ea50f5780814883f024081588103e89264344a19e80d540570454f0154817768be705e522678183e083e44e5a17208cec1628a91416286d3c3d544675833a81a2c387b1bd9247142b8c34381a9eda8a1cd69bdd06d31ba382c5015802b8c1001137c882a13770cea4677a33ac0cf00d0e068bbcd88200212690a7c147143662366d1b3c8ceb033c033dc1a1c0cef068d0249d7a3a249a126c8caa42dc1b0f840fa40a06dbc8474a8341171d63c10010934bc6c032821b211b2e92b24675833dc08e808e60675034580d14040a449fa47eca46411d011cc491a7a2cf1b60b140abe108e85719bce892682c52009832a2f41476b606504bf30313c0cb09b7946cda367919d60678067b8343819de0d1a6f9d06c846cba5e7519d60cf7025c833a80d146ebe0f428f3f42dd348a9d698f3f9aa3850a824d2313c0a420c1a0330a2e1932544fd477fc100123f608ea0daaa6ebd092288262b310b1a02c607e483d021630755416243d0414646b34900d4735a39bd1b4c06d8037403779d824f35dd6dc2a3c150ef25a7622eb4e23f6d142151c100d4a03a12613b7a39ae126c8caa46ed82df8835c17590ca886c85b1306ca83d122d684012f1b653b43cb8424402438103e975504a321bb11bb48da6036a01ba01b9c070e187a849986552126127de86e845cf036980cb886ec69a7040145d7215e568ea15e20a8a079e07a503d2c1cfe076603d203d1876223bd65deaad1941b56344606e781ba81c3c071105c5830bde47c5a390a2cf2160802849848b92226c103e885b0583057687a7219c02a5af2220802849848b9212209ed4f1d87906968e58322409477fcf15478b60401475d255f90ea88498424caf1e462843aee62000b5a0ea90c3f828b0f15423f60eaa5e3787a18235210b040fc16c878d406504627018a0dc941b210d94bc5f4675819e008e808e60675034182c3611cd118d06c84959233ac19d447361dfe87a67899062a77f9093645d5a25a8ac7c34591a2e8d1a4675819e019ee06c206bb03678fb644fc81e9407a04200a2eb91e6c8f461deb2ef557622200906d58373c0dd40e1e038881c581c6c0e4b1e0ba1514151c054005178146477180b8b03ce23cdd6a268b2603d0a18a80c6c0c7603d12eff0184e3c194675834e80d4823d414e822f2c179496874563815640b549731103f06b903661f6c8200a12610932a39c03d0af01c0f34bbfb08068c3d4103e9037024401e710f448b5a2d590bae461b0279877d6b59a42fc019c8201a8619439b21b5072d4ec0dd86419511cdea9da036c01e891bbc0b5a1d820ec1475a48f3743ce2306c0c1819f60dc386588200ad6690930854202a2040351cd6873646d301b500df20dfa0b988207d0ab2045005d725a1c2d180bca45ef09cb87373bc69d9baec44201a8e6b4737236981b560e1f0725baf682bb2387d0e228da606d5839ac201aeb820ce83bb0775d05d6484c2273c179e6c52777630fe0800840a4ac98436832a2ee109da422bc08ac4292175c8e4b073388fad688c0c860a9f8ca7849b22df86554eeb109803bfe773a8401449b21038103c046e046f012841dec0efb077321d9116360a360b12892f83a003cf8175c8caa5dc2a17900cb40fde43c4a2c6c146c1f5a4733236980da4346d02e41f58837e237e91b4c06d40390837680e6cd6361e94ede20bac8c3f430a153886cda36790cf00cf7067783469db8428d9d4d4231d76e0231a1e2e3b7103c101e11163634651a233b5f851b3b6c820021269088c04442c2f0f3b1d4d22c6c3d04100109348d76435e219e019ee0d17067b024fd20ca102a0f040788077f0ed383c241ae51aec86bc4675819e019ee0d0e068b833d9be74231d118c84460222161b9d9baeb9c77fc531879fc5e00327410017636102a175c8caa4319018c0a4a424d91bb60e4668d9071168cf09364b098d19d1b560ddb072302ead173c0b9f6b070b1b1a328eb8176220dab0388baf68200a2eb975c0bb111a32836ac103e8711038b038d808540aeb4557815600f428b2605e522d6c51841e8a19548ce60338865c82002249d124cb7c5442385e6068b436ac0db8ebbe3dd4329a2736247e1b5492f346d58376c1cdcd2be0ca886c246c3a33ac0cf006cc0365308d8517a6e4828cb5118361236191b0e86c44675833b80cf0067a068b034ec0d940d4b11ea0c9b8200a2eb90af2857842ac0156469222f2a0802887b440b087a868b25eed19d65ed20a2c0b66252b346d458d836a91b56eb820934894f04a50b2e86ed839181cdcd6360ca893f61aaf0b1e1aa332319acd35d0825713ec828b018099cc432a91cdc5c3e68a410062e1c30fe0c1c088f0b010ceb1aff049a43662367919d60cf7034083469d62c29384a34d52888ac2319118e88af217b066e066f0337c0ce00a6e029d014f014f6053e0a38a1b311b348d9b43672367919d60cee033c019e819ee0cfb0340834381a360d2f069d0355c1b160d1f034a01a841b1e0cef069b835d81a5c0d1a079fa1e79d4cc13002b7ad20a1e7607a607a503cf81e9c8766076701d001e8c0f1702de0e88c74de354b0755213046b2e851a028c028d81e6e879c477fadf390800849a442f040c91b560daa03888392c693407a1447501245084208fe0205224fd082205c109533a6748e683bfd09800a3606178136474c23cda0800849a44632231d088a088e2c2f0400442f047341dfeacb71d130e95808c4ba4142100209821b41001093489364208822fc111c040a449fa1084095c096642e6030a8128c8c7b03d12d4300dd8879c46d30321d3d7c1001093485d64231226e8084008af03cd210d9127e88270209012a5743205c105dda1e8518b60be71a53a27ec0c6c09ea079ba1424149434ff0f3904004211030a84d54e869185ee87a09349067085e88c7826c83cd913cc16160f350c2f2acf0c1705bf8582858f35978369236a91b5e8da606d581b601ccc0e6e03930d118484e8ca75abcb7b18567ba0487ff83c7c0f9239fb0fa1079e74010654460d0197857fc3c59cff452a8463ce7ed2ae41ba01bbcdfba714c89df0278013c409e40a7a053d829ac0a700a7608d121d981d9c0f3a03a003cec1e8c07a607a503c5c1e7c079a479b21304727a885e1cdcae0e41dfe8a360517814641e9c879c479bad84833ec39c01ce7815b90c2c384b42be02bedb41c10010bac8654455f821181776b7f1435ca1048104c0ceb069d01b2036bc1760193f0400460b815400c52056e4965a2119cb8ce0e40bac8654477fae60073340f4e5b090e1540f428a9f02b722afc177686b946bb233ac0cf006c806cd81941193e8c4e0315019611e6e8c6f031c01e890f3885b970b505d64324019d016f61eff4b01a1ae51aec8ceb033c0353c1b3639820200215b9153e055103d0adfc50842382a03d12de8d4788dfb2161c05846ea505d645d782f2c182e05501cbca19d1cb8410011e9cb6121c2a815b90f4288461bfca2099bf8c10010c900b7b165b8e56c6fe2884602b72353d0d508ceb0677034581a3c0d5e06b381b300d0006ac03680309dc7bc1001175c84100209020987292056e455f01e8952f8298305e52a3890c840c4b13e283cdd18ced4e21a9e86a84675833b81a2c0d5e06b3836380d9806ac03680309dc8ac10010bac86545c54a2ebc17960c1702a8015c91a9e86a843552dff419d60cee033d03d3919d40d16068f035781ace0d8e036601a000d5806d00344819d0184e38b6077fa2dec146c38f7020521040722ab58c5bd338d28200a1951596e0616032c232e871a4081f445b8e3e80f448abe1c7d81e850b22384a0467a22182184858242c282e180b4485a148372241c31f41701c6cc12204798a38f0931040045d7219511954883f02010ddcd0b080585030b016180cb08cba1c690d63071c007a251f40a5f00cb88bca432002e79a67c126971b0096602d1224fd0b228b86062b0661847d812100f38b501452f05261683424d9175c8caa43692369d1b548daf46d301b501b5606d80384837e80e400e5a039c8376c1bde0e6e039301971179485321adc831fc19b6b7ae0fc4094684932249d6fae379d1be281e850f448f3745bb0146818ce10d146d5b7a382eb2d9014202353e0ecc387e5c4a8e241182e055002b723ce86f1e363a08f78e25928e286cc46758355dba141611c28c353d19d606cc079d051c5b1543ce86c7438804a38a1b311b368ceb033c0355c1aece1320bac8abf05dda1ae519d606c26abf05d65081355f9c3b83ce86c54d902080085d6467501ae5bc8c337819be3866079d010010bac8654432c2d8e80d988d9b4675819e01a9e0d7602b92de482b8c15400ae48d4f467581b31615417591a9e86aa4675819e80d720d96371135d04812a5220806c1a400d486da216ee37ea6ba104f2021a34bf8200215b94fce8411042337f1910705d6999f865483712371d1b4c0dab037601ba9ace438bd0e30871946d301b501b5606d2037601ba40e14071e6f9905d648f7a219c19d48cf65b1d233ac19ee04f1067f8353c1aae06bc1965b7f888a18499824d224d90bac865446a78e02418540bbb435d235d91aee8cee033c019e80d680d17035801644209a8b4645cb02e5c0b980636032c224fd1974094713d7a309c1b4c18194376352882eb2366d0cf00d762c070401449b2235908d488b6042b025190954125a6c548a766c250412041309fb860bb7f282b721759157e0bbb42c23773860bb291831412cb8200221a92b26102a16eed672279a1b8a1b5606ea673709364806a39ad1cdc8e6f46d3036ac0db006e203740377809328f17023c8d419128c8f6b422e02e9c23542a7c0ae48d4f4355233ac0cf40cea068b01a25bd9424996f8a249e08028936424c212654892d5fa0bac8c5a2c070400424d211c811ce491a19548dda46ef21b500db0073907378decc32e414c408b80b9f04b7a2d590c80d3ca184ed6e66f2e249a1c2c071e6f5705313f1109364250029399c1c32a96a5e865902990d5802e5432e8b9b41900173c2d3e0ca88caa473701ce8184e06166eaf0400424d2120491bc48d4205438a80b20d22a0800849a4493a23982a44491a0aa20bbb4563040a8200213c86c7410a11bc20d8a86ed4857242b8a15441094102a0a7c147143662367919d60cf703408353c1a3408c742b8a2238088a432e0ca88c1a032c2332da97c1269182e104148612253c22541001182e10c2441505ec9bac24fc91a2c8d174675819e01a9e06c206bb282a829f051c50d988d9b4675819e00d020cef085088c69ad308c69adca44f8200215c90ae2882b28c905d6445f016386e80947143662366d19d6067806a78355c19de0d76061502eed0ecc368b510687a09b67a22180ecc36fa1b43233ac19fe0d4f03610367c6df607a04200212690bac865447ff8d9016abe885e0208847bc09e2044a4205224dc128e05600210815b90afc0a9f061501858177686ba46bb235dd19dc0678033d01ab80d6806b806cd81ac0161e865842c881739218a8b464625818d81d9c0eff43d0a2ddc6dfc34004329239a9516686d8047b0375c24cc28d80a322fd71e9d36a50bad0400424d219510f408c1702a80db5909e236e346a7a1aa119d60cee036601a000d580d7b057fa253c0c2c044a432c220a90ef410010934b64042b7210440ac0040a4675233ac19fe0d5702252253c57fc1001423a12c55b58815b908220560471336880f41049a42eb219516d6236864675834380d4806a60361030fd1854061605dda35d90d788678067b8345c1b360cf608fd8196123de092744932198036ba1202127f36ae545123059148447bdb45c17596d3c36864675834381a9e36a248f7a33d919ee06bc2c0704004493a15c9105c5eb20bac865445d78da4519d60d4f0364019410c4c05ea02b921858361a47be19d411ef1b45a1aa90cf40d966987040042b9289842b8cda141d9cd9f64200175a0a2407661b19ad9ec0a700eff451b0d73c7a741d986cf0b61e453d029d9b00417596c668a76077fad91c6cda8d4f467581ae41854103a6bb73640442f0d9941e9cb5d05b05a2ddc153e1e8616f6365c061d017592c0686b946758355c16fe160608008bae45e58305c0aa010c242b7235690ac00abe033c010290f4486be02080209852f805ec54c182f291896a38a0bac8cea467b233ac19ee0d57035e362b8200217590ae4857142a801545b01c8a41183406544677aa5950cf0061446ff05d65aafa1b091b0c8ceb067701ae40d580c2a6ab305d6432a2353d0d528ceb033c01ae40d980d87061fa305c1834668a0bacb55f5afc81b091b0e8ceb033c01ae40d520c2a02b9215405ddc353d0d548ceb033d03658193ea3af6987056e5b0122afc1aae86ac4675833b80d92d30e0ac0d7a618741602596ed0026bf235f046a7a33ac37488c1a061535db82eb247bd19d48cf64675833dc1a9e06bc1965b5e88200217590ae4857142a80154424da0abf208f05725af2ad7888f7c15c90adc8abf6bc3102919d505d648f7a15a419eca9640b012449103f05d646a7a1aa119d60cee035c81ab163fc24d9113e0469422e106c965bb3d4861d01759185406161ade2d70919d606b90d8602eed0ca090c2496006c9832a2355c0d9010c2032821978dc944d590b02902936190b9e02990190066dc183061fc1a810d428ceb067701b080d740d9a3ed9067806c3b55f860d0d40c32c4d2c0193ea3aa5216b59f8340a341929548ceb033c01ae40d5282da0baca2dd02fb13e89a830499851b3481965bb24186d5836a9ac64d1502c26346820650401473726f751b56043a0437926f82e410f89a578bab8200a21b80872207e0a30051a0f790bf6063397c3861fa183084c4d5284a3432996afa329e194cb579194f047969390bae4655219000c84d0ee175c8caa4319018c017948c7f0cb90bae47258399c194c8ca74321105c8240b430824d21ae51aec8ceb033c01a901a2e11fb2641099e04cd82e38b50c36adaa4c29382a4c842061fc3ad9163c1f62474e8caa5461870985dda305c861418c40c600f3743d0a23a80b620a9f28d106bc4a9ba33dc19ec47be11ce102a50cc3aaa2edc32aa0e2234671e7f04f813d51e3a280f093646552251911f48dde436c039bcb87c24d91bb60dfb04a3214c408b8276e4e3e9c3e1ccc8e6a46d301b600da406ec06eba51094ed100d9a6e214c4be3c37fc0e0409ee0a0105600208040a82988946868b2d3d919d60c172edf0caa46eda37791b5606d80868a39bd589c32a90dd88dde46d301b601ccc0e6f15898652858db48183d0ac2687a74d41c24cc10010934890604afaca982002285d514e88aa021108c693510936849b27d3808f2251a0c28570a13ce3aaa596e0f36452f0c0cc0a92849848a18e169a45236ac0dd40e67691b05d6468ba19e01aec5f9e19548ddf4378236980da80709039b110b8643a3a38200212690a6c0a5b049fa10f810fc118a147e13f20978247e0c54326e0dd40711691d0716038cb4d4849b258f865541ba10dd28da6036a038ac0e300b270b3d093649f7a2e7c0b92251a0c3005320c0ca336d1b4c0739437401b500932849846d383769234c1951193e865043331b0c8763ad2ed6972853c68e30490453b8492868721a210d128ceb033c019e80d720d870355282a828b3490849b2d16c6554b2dd94b41005126ca44e11f5a909da51492340802893651d1a92501b560498424ca376c08f208f604a32121440fc2eb9688c349614e905798200a5a1d688c0ab602bc22b2840fc4a7844b44b0e68dac53e093284793ecd3446194f093646552376c1c8c0e6e05d5a1718171cd16668da09364b128584c68ce8499424c236ac1bb60e4605d5a255c12d4251a158e056405e522adc40fc14f828e286cc49331be09a35040185d5a17209eb410e010ec207e1b560e4b0733b44f849b232a91c948e4b46d3036ac0e420ddb073702ead0b900b8f086f09468ede86ec9a23057886258651860d89be8200a56f410de043a103f14692a770bae5a2308fad194e857842bca2fe80be42f2a1a1c12462a822eba0bac8c9f4328218e49fdca28918348a42175c8caa46430190417948c5f0cb908ea377f0eff4513879c88bb23919a1901e1516be1fc216b405b20f0d0474081504bc08e68926858f1453849b27d60222a8dab06d501b980dd40732024ca12613ecc33ec4200a24d91954a78e5a06224382e36048604b5023e917568836039121b500e0c340d432c8331851c4323e3e7a14a2126c8caa44a321bb11bb48da6036a01c840e400bab45a7033582e8cc90467b88588088aa36ac1b5406ea024ca126167dc8936453f812d067ce8946458d0163022541f92126cb3ea02a4a5a70bde476300b140b161d6f0936453f812d0128c86ec4895036980dc41725075ba2c5c3ae4cf507a7412690d848d864675833b81a2c068e28170670199bacf3c1e2c33a167350401449b232a952f829da11e20ce6d0dd086ea46d3036ac0dd80ddf038d01ce01c54111544a322438173e171704b7a17180cb8b3b10fb8a22d81194081f447b33ad85d72191019b68bf716ad0bae45e522ae9079419510d848d864675833b80d9806d0032c230694fbc1e890b5c3cfe0fd285ae1fd50fcf42d707f4882a840187a58ccf19c3410010bac8654454b02a5c0f9207de07d7a15b91a9e86a94355233ac0cf0067a03660361c1b2c5da21e7e879e079d3382974e8549849b2cdd911ee04994374236980dd8094645c58b6f914942af16671333859b9aca588d141e9009e011a2479bacd853e9cadbe4fb9836ac1b8e0dfb07070bc511e6c845c0467a1380184e276e0802893644a321bb11bb48ddb46ef236980da80dab036c036e80dc406e80384837e81b540e6f024ca126111ec081f42440215810b408cf4453acd095fac09d74270054987b721ee165b4cb660cb08c1a06279356853b03ce81e7e879e03b3259a8200217590ca8876619892177017740620031081888195c0e9f03f4a3f9953840c9a436421b251b2c8ceb0677019e819d406b203550cc500ec2b29603f722a7c0b30856e42b9221180824102a09e427302e13326f078b0cac909e204f2029c01e781e740f3f596fa2cf80f4285b00200a24d965ec327346d301ba009328498448701220128c8ddb46d5836a84a26207e13de062a032821b210d928ceb0677035781a4c0d3b03590164864e68da606e501ba009328470047d2166113f6841002a904cc957101e9065b6b2961d5532ca0f430abe65a7065443282327d37ec8c4f063792b582eb21b211b2c8ceb033d01ae40d54056e42a8160383d1239fc657e0650464fa1e8118de0639055f02a7c51806c3208008d96433d033f80d541506595a821a9104e0abe0add05625827042102110a178200217590ca88f3a19480ab8865328a96054b81f781f5e8fb643ee215b92e1c0d4f4355230fd19d6067a0366036580ca08c9f465d97809577a48e447529f220b1c111550c12501d22e695da18346e4a08008401449b2175964e68da603740126509308470048701220128c8ddb46d5836a8103e847a193ba2a580a980faf47db23ded0b609f36538a259a03df23f3d57fc24d90dd80ddf19300946853b028ac0a280f16079d01e78126cb24d46d58376c0de2094659300ab8847063cfe08028bae448702e7c0930a70f4374236981c360e2b038d01cc0164c05a845fd0c93d0858159a12de90a65bf9040146d501ba80932849859212ab8909100489040fa11e83de48e0d3d9c100109348acf18aaa10200812049e03bc03bdc0efc867018b98c8c41d4c8b1618f4b225849b22c7847d8940750c1236ac1b5406ea0b92a76300dc4969c222d08be0279080246438b14c458d81dc9642a32191dad0eea554888ea464fc24d952f829da0244b210849b2c7ad52f829da18f9012610dd086e94375237591b4c06d406d5836b80da40dbf03760377c1bd40dee037e037f81c56071a039801ce01b7606fa038081c181c760e4e070b01c485c80251a126c890e04a321bb11b4c0e3a13e085ca87752aa44b5641005126cb14d18aa23a99163604f203b92711c63948dab06d501ba83e9c0499424c2251911ec0dda46ef2207d0da806d8042d021581bf40e6f061781da15fac0c2709dd0936432a232a90dbc06e106ed81bc41bde0df606fd838381c2c071e072d839b80e74094656df228f814fe318d076b230bc0ed09f880b67033280cb88ccb18d181265093088f7048701da51dd48c76064da313d6ab41ba10dd28dd646d301b501b5c06d206f5037f81c360e2b038d039280e6006da038081c601c9c0e5e03890b900164eb60a19548486024c21ba10dd28dd646d301b501b5c06d206f5037f81c0c0e2b038d039280e600701038c039380e242e4005938b54c5aa82e420cb909364655229d814ee23ae4515814501b560769476b2376c0de20e1607370445547d8094642c402c6c1d4c8486052f81dc90a928a4a029303b3d0cb8aa6b42e8267387a5b141888aa36ac1b5406ea03888126561fe1262163c8776080291154c00836ac1b9e06ea070f01c4409328498587aa3a68200a24d9175c8caa5875844551b560daa03730373c0dd40e1a070f01c441c960499424c223ec61fe30fa48b985c9461ea1037040fa23e9090a0488042d82158128c857842bb237690ddc8dde4895217b80da80dae036c029fc0a4c0bca46fd01be01cde11b9032e22f9c23440f1606658c429162c3aaa1e9c8670182b0c1902956123911c02c0a03d0c1f191f1c8b5a2e1d0401447b0207d10b60b3a0aed30f50200a2eb9103e885b555f0401440b020ec2d0e0576456722438091224694cb3966c8200a24d90b100b1b058f0ba40093284984238023ec61168b3e0487012200912094643762376d1b4c0dab037c838e81b54081f447b020d81074047a0b47046880b948cba07a7210010bac865443380c2ac61468a9602a603a380fbc07d947db21d691ef6862a0b9b212690d988d9e4675833dc0d0206b10361034680b328c3f49f90170415fc275a127f0f9b57532a735149e0d3b44e5a33b80c144fe21e2c07a402eb2c255175e1b92584c21e710c74309643150f3787ff8abd02da4802464dc1e710ca887a143d023cdd3f4020090315019610c70326e126c8bae46552be3d5faab001181807c2c60663046423d04688608e8da606e501c000e120549425a014c8128c8ddb46ef236ac0db00dff0725839bc0cb88cba033102dfc227084ce05e522f9c60c6306247a7214503ce419c07a743d3924723056182ba3c7c0f9c87cc47cda3e1d388e0b5a2d570f1660ab30121f6d305313e00fd7982626e74605023aa464fa18a0253c45e60ca8a380432c22d683f401fb24e4424da0802893646552c0990968048513a5a1525198e07094385236980da806d206dd8372c103e9f0f041d09cb849b2121814bc498a14fe0a4a0527824d9604e848604a32bc4037642d683d14c06c0802893644a321bb11bb48da6036a037281b9c08fa440b048c849b232a912d4048504b38bc3d1b4c0e6b1804065c820021759152e054c03ee21f1116b40c760b5624f905a34b5f51c748da606f501bf00e70bfae18341986080289364655223d85fcc896a025a01218090a096716df27d392ddc081f4527836ac1b4e865c46fd81ce80da80deb061382eb909dc8cdb45fd89af8200a24d9128c8dda46eda37790da80dab036c037e81b540e6f040fabf58184e5cc6189e3cde5f9032aa126c8caa57e3abe245b7c09464376237791b4c06d80384839bc0a9285322e1f093657dca12d012ce2f1305d7232a9186c054953a5a1c250cb20da606f71d378200a24d9175c8caa461b025190dd88dda46eda1bb91bbc8da6036a036ac1b5c06d806e5037980e000709071d037381bf40708072d037fc0df00e6f026d0b5f40a928a5e0299012310cb88816042b09e750cc41138430ca177826844684546a0f161784229fc5efabc8a195488f717c127d391b560cca07070528849b225190dd88da60382af1a85250293c5e8488f60200a24d9195485d2059d0bd70128c86ec46ed2376d1bbc8da6036a036ac0db00e1f072d01cc40e720daa081b839bc103e865c442d8bd1c15de8cdb489d8c8e8200a2eb9090c04850fa72207d1b5606d246d3a396c0e7417c746d301b501c3e073117a38336d191c8bfa089d8aef85d7230d80c34913b05fb8aef8200a24d9175c8c3616bea38e91c76871e471f236980da80dab06d701bb01bdc0e1b038801b981b7c0df7072b82519136c08fa4f87812141074083b0272218450bbc0bda5acf0936578c825190dd88da60382838e85afa88f75e292f134fa7223dc1b560e0e02e30528978725c6d0da48da6071d2d7d8655233285afa8528471fa1b60707c24d919549f0b177281525269807094385238591b4c06d406d581b480dd80dee06ff036ec1b960de7072b025194dc809b613a5ab6f82e3609ee065d0198816fe2cd015878b7605d4c168e59a309364655214a4096809464376237691bb686ee46ef236980da80dab06d701b601b740dca06f301c001c74072a038401be01cde09b605bf8b3405bb02ea61753a171811ee065c49ea8332c5cb02a8743380ac415d6eaeb916ab83df9147e3d6a0a420a460f512d4a56aba3068187e86c246c3233ac19dc0d36035001b400cc2864c06278192836261ef2561eba7209348654428e014780fac875843e621ea90ce0b49648b832aa19548b7f02e52198859a00659065d0b76014ce9025050d05a39669424d9195486e84374a1ba91bac8da6036a036ac1b5c06d206df81bb01bbe0dea06f701bf01bfc0e06070d838ac0e340e4a039601cc01cd60738036d036ec1b960de7037d01c040e0c0718071d839381cac0e5e070b01c48128c84ae172002c9c5b522e5613a5a15250a620b7f0663826d859c60f1616fda1d490ce0a442147c0a7f16beab6bc546a0f160200212695bf6887f049f03a6c0ea48e7743a5219c05a4a2d5303a0a5f1d19960b7f5acb0401465522438173e2e0556df217182e2e065c51e62b8692d9c081f447b02ad85c5020f244532292809c02e2917132b871382c1915376c44ec158e2bbe175c8caa45e5283c9133c04e0027102f990ae80b5644d7819a827641005175c89b6045da20584b3885640229019100c8a05a845e5227b8166e059c059b02bbd17bc0bda028101390294432a9164c270f56be817290b508549432c82b1c14be191a164e2da916e78b7d50a622d7d0a93049a432a232a9136c2a3516be89d2d0a928a5f05bf8331c59c62dd816cea29dc0a780a6f16efa14780eb087cc569287aa9543a14500f528f674757a3e2d08b0a9ae0bac8654460783fe91d7e8fdb47afa19c0111ea1b60934865456d78a8d45b7c8a3e053f8b6f50a3c07d203eb21d610f98ad3b4338028ac5a4ab3fe0b8c9d2e147c0a7f02eb21951181c2d9d429e09d451954ad5316aa0197119960b7f5acd0caa429887e202d9c054946652d828655213c409e411a14755a14c43f1016ce0be3a15250cb22d825afb040145d7232a959fa8a3e053f8b4ec5afe0cca02e90b5f50cb8ad82424285b3812de89b61543a10b014942d0c0577a13d822762d4905e522f6c2cf41005103e88f65ae3067016be09100655410051954ad5316aa01971199605d005bf8b5992d9c081f455b016795ad40c6a4525013f8114c20fa175c85de05ed82b38577cb529175cad57460d030fd0d848d864675833b80da00661462586c310b3c8be753a50654432c230a8fd04332865541005195488f7047b013d8103e848516a483328294430bc7b741005186c0a4f0be3a5dfd0ba008ba02160215c16740aef4287044ec191c991a0802849a432a214780fac87ce43ac21f310ce01c47168283e6d5a4a07aa4be3ab4910ba008f6040fa121412de88ba2957088f50e1040145250293c2f8e85d0168d22ad85a18881f4b6709b68200a2eb90b3c8c4b06352326d0bbc0bdb031b031d815de8f8745672216d376c30d8156c055a02290184409a2139214949bb616b40c9f4328218e40c541d5807bd229283d5432a94e968549465d014a414be1717029881988198e09ee04db0b38c59d08f9b43eb21f390f988f87433802d69669cb348550eaa8e0280819c166fc100550b889c7441b8452824d21759372497bb05d789f1d127ea38053eba1480373a27d459791c472d592cd016672a87942e25a10229419c059869684023d0aa3855069b924ea3a4a784f8e860c27d70452047d2a1700a00aa8e026822f2cdc943aed1d74875c45ad0711d3acc24d9094009471588a337819be0670029d014f014f6053e158a09571594e3d3a118ca20608c52b1c559b8ad380f482c72163f0b26859382c98474f8b1283f4c39f858943c9a1d1c2c4a1f5f2c961e7f0be717770400424d219515894843e043f01100127c065843662366d19d6067803408355c1aec0462073ba16380e9485d646150187021842eee08008408020483bdc20b4876943662366d19d60678069d035d962f411e0093286e84374a1ba958a08da6036a036ac1b7e0dee06ff039ac1bce0701072b039781b8e0e1607152be1849b21759175c9a904dbb2312c17ac0bbb45f382f2958a0049944778255945fc1ba11bae8da6036c039ac1cd4af4e56cc2bcf024ca1ba10dd286ea46eba36980da80dab036c036fc1bdc0dfe07358379c0e020e56072f0371c1c2c0e2a07350af4d18962be107a582e385812ac11079bab0a41e7451c6080085d643662366d19d6067806a7833bc583a8a96054b8a5502b7410010f4487a142d6011d82dda040a4755215880b1c056e454f87a08200217590ca884c204c303c7c1e36ab4413ef040042eb21951580284c2078f83c6d568827ee1e6e840042eb2195157f08a96054b81f2452a885be1e740400432a219610d988d9b4675819e01a740d4f0677827ed0f4487a142d6054192dda08260755210290b1c05620f7e07a08200a32a9186c0a4b0318831980a92865c42e40a1885234861104db020593d4c32a951c4175f14b9900e824d224d90bac8bae432a211c011de0478023c82558095428bf05e522f9c56f22ba0451d83c7c0f920f7a47cda1f3952b02bb146258316851c48bbb545985b303ac4175909f88d3a469da1a7956868ceb0677019e00b1c0cea035c81aa01ab407cc45dda8834a834195156f2065843662366d19d60678069d033bc1a6e0d7615c8aae251896273451c505d6478d83dec0f808f7f54b102eed0aa45cf2080085d644fda13f109841b6145030ad30177684ca05eb810290f4487a142d601589465c17590ca88fff031001888188c07c147f32a56809f8869e469fa19e019ee0d6f06b302cbd0b308a9f1715093654ed0a9c412ae0caa424ca1ba10dd48dd746d3036ac0db00dbf038d0371c1c540e6a0baf815250b92065c54b72122148d44284a51424d9530a392a080085d6454b02a5c0f92295403ee2a32c3e245e8032c434e91a768ceb0677033a80d9806a80a38a3e6d0f9c875854ac16c69594a39291c96872646d3036ac0db006e80384838e81bb60daf024ca919424c49e4d0dd086ea46eba91391b4c0dab036c039ac1c2c0e6a0baf8ac6c2a4c5d7d45b42eb919548cd7032e2a2181794866251c52b124ab906310cb9175f5579175f55d12b0e560d0c2f0e85077e477523b3d0ed087695004854b014566fda550eab0007b323df91d5caa7f0f510a2b1004a7d7832a21838187e86c246c3233ac19dc06cc036809cbc32c435a9400e35ae0bdc329e09e21e6a14569f5e1e560fcb43e703fa81dd4966a3e382eba185e3cda52a2a950153e8957155b40b8e156f01fd91f9685b00fe12adb07eb216b07f3c16b8b41c2e38559caaac079581f700f9c0fea15688aaf1562c13c009e204f2557507d603ff01e601f8c2abc1562a13c009e204f2556f093644ab812650dd086ea46d3036ac1cd60e1655770588516d2ab10a9307b8475daaad03d743ddd0f648ec6458f0778d2b1e71f6126caaab3e03057842bb217b855dc2d683d0c24d9195486e84374a9e651b4c06d4058d82c781bdc06fa072b017240cb8853205bf82568171c09b6142e0a44055222a8e47fd21fd116b41fc60efc8ee745ad0eea9541aaa1d16b407ec43dc23aed54fe1eba1d8c8fdf47bbaa9fc3d943d6d1fae8eba47b7a1160215ea9b252f829da14f9a122054e2054952ae232a9546885c9032e2335d534c3859536c8dab047781ba824cc4fc80c1c088f54051755458f02c6c0b10290a491c824d9175c8caa461b019640a6429b848d0823bc093286e84374a36980da80dee071581c680db406fa072b026d812b4285c0a4823098158e0ae605e5220f91796098e151a8a9041e96a8f209348654428e0147850481f321e2c0f36495c2a8d918340c1b4e7713c7187f0c2f1ed5093654fb214c8537084100477812650dd086e94375236980da80dab06df837b80df40e5606e3826d85402a79942c402dfc12b40b8e02e40a170537e29bb14e10a78509e0291014890470d538829c70200242bc2d3c07e4475ba1dc00f58888f0a6a24fc8262a860e0210052a823143ffc0ff40ff7074d03bb81e5c07d007dd83f3953bc1ee6189e19861954865c42e4a55c824c21ba10dd48da606d5838ac0e340e1602a4a957153c6290a4655233680b528b8e164d0caa466b900e87b7a1ed90b603dde09e0119f075f21131489439ad47d08da6024401ba024c430d808a2044e0b21055a17950b1e1d550654431c090b432c412690ca8851c051d83de90c5413f21f6c85b01f5f29bc1e7f079442d80f2683ff23f990b601fa60fac8f9b42d80f9682d807a187fd23f3d0b601fc619548cd7536704014384a410070b410051954a98a024c21ba10dd48da606d581b481c56071a06e3838581c54081f42a4a14c819b405a945ab22c990858056405c703ffc186c07fa07fb83a681ddc0f2e03e803eec0f728fce42780467c1d7c88cf42352227858fc1005126c8488040fa1b491b4c06e83e0304014733239a91b4c06d803690375c81e439291c96872646d3036ac0db006e806ed836bd288432a90dd4a49446d58335c884c2eb919548cd7066d09251194c85fa16ad0a174adb0d9a8aeb05d6867b8305ca9841f010b583dfe09348d1606b3824fd0b98169214ac142a1fcc85ac1fd50f9b42d607ce875d216b075dc3ebd1f6c85ac0fb928845495a55c945b2a514517e0caa549ba196451768c7f138185d5879b41005102c08ef024ca1ba10dd48da606d5836fc1b8e0e160715015255234a4ba525c28c64200a3cd9525e081f46d5236ac80c4243d472432a911de28c4093304015482a205811de0499437421ba91b4c0dab06df839ac1b8e0e160715015254f32a90a449b2a2ed18fe05321227025680b902911422f08cf861b0590820021269087c044003a52a1b43a0c403865542eb9190c0ca645fb0510849b232a9517e28e8432c8a2ed18fe270313c02152508f005300299012650dd086e946d301b501bdc0dfe06f381be80e020e5604db027b812b405c8142e159086552a391206e8dab2edd28db02e4a8e188668bae86552a2810cb884790735a8e3c24cc32a908f00499437421ba51b4c06d406ff039ac0e0209ee032e218c4280c1005103e92710919065442b7278291a9e866825bf0caa424c21ba11b4c9e520c840acb0b5513e90add0bae42ef0a2ec0b92a25a126c8caa539b2335c4f2215264f24054953cca7938200a39991cce8e6a46d3036ac0db006d206e38375c103e9171119f0d2a03511fa1824d234181a2e9d720ca8a23919df0bae465521971512c8e6b4737217781b4c0dab039716a18200a32a90cb88e6b439b239b91b4c06d406d581ba00e620daa081b88e8d0930a3a6191f0c5f03020ca787ff878e8093286e84374a1ba91b4c06d406d5837b81cd606fa072b038580a92a86554392a1c47a3c1e614064145143541838187e93b2137d060e061fa9f942c0c32a90b92065c4298079c858f0f3f878b0a03150aa957219548532052f0197113dc06620a030bae4655230d8139489c64663966e827509b693cca1620509084f0027889f7515ee0caa42e4819710a6409b613fe8f4f942221f240fbc07e04fe705d6432a2a0ad0c400cae074f83bdc3aa08650430501b291b2c8678033d034180d54282c430701fb91636058e03f4a1d8547725c264fc81ec25052a052416c30fe09348654428e014780fa4a08e2f481eaa195485c902e4019710f98853002990711c1f0e89b603282327d0c7427fd0eac07aa891c81759195485c9032e2332c47008baf4f950fff03bf01f580ffc0ffa03fe21d481f8c279942c409fd84e7a8af713b4a9efc126c8bae461b0172412b427e44b3709c68655213c04f683dde195485c803eca1724171c065c47db2332c3a92860a030709f907ab430fd0b0092c01b0d093646552172412b4065c44e5214c84db432a90b9205c8032e214c87b74313cdd141941193e86294e3b06c84365233ac0cf00d1606a504fc853f418a80ca091780b310766138e8802464fc3dfd0c5086d60bd889fb46bf219e869f432e8420c195219548499437421ba91b4c0dab06f7039ac1c2c09b642a4a14c88074145014562627481287be865521ba01c740e66024ca9e08329424d91954895b04ab82e380b9205495397031ad0cb884d0029816268200a243c10b409da14cf0caa43742418d1b4c0cda0735900e8f808936849b238591b5606ea3e0304014baf844553eb00dab037301ba84eec84995394020583ecc23ea0cc40b3b0b95093644ab82e38093286e946eba1b500db00e5e07351c828200a2eb919548daa03750397c1cce23a3440fa12650ca485de066324e2824d298a14e7a87b2458f018381d8c94aa061fa223c0d848ceb068b024fd27e408af08c5275046d5838580a928531052f89d453ede1e72185e3dde1b5406ea0b8d85a38193e3d3a126ca74046d581ba83e9c0498425a015250e1486d4071d85ca8655238581cdc5efa4c508b1b1fbf093644ab817200932a72e1eb50936524a1f01849b239a90db00dd73e0310a12a47062c36fb09364374a1b500df4095a139505c20cc30936424ca27f80ca48e6646d301b480dd8171b128d0401538c8936831b08ecc485a0f4a4dd1090e0244025190dd88ddb46d3036ac0dd00daa0a9f081f849b212610dd08da60376038ac0e340946459302e7c2d4c2e7c166e16a6080289364384a1c291c2c8da6036a036ac0da406ec072f01ba81cce0499424c2194949c4081f42428251908f0047918d704984374236981bfc0e0625ef265442a1015100f4c9b8a0932a69409310f460200a2eb91ffe26d24262013181e5e86740806a1e650e6ca5a8036a03c791c0e287a126c85d6432a29a444ab886740806a39ad1cdc8e6f46d3036ac0db006e8037c836a81bbc0499424c211c048d22694134b81fd90f9087521208091c418f4065847efa2eed0d728d764675819e01a7406a403610345c187e860a065d81980183607b2535003e192e360478128d0a2604fda13f1131c050404e5a29f9113e13f21d8d25a81349a18e47c749a4849b4975d1d5491c881bc3ffc4cf20f4742eb219510ce80b7a02dc82ddc0ea407f647eb23f9d475e0bbb524321ae52d982410067583b190cb086c210eb0c3f8324096a018540fff11d5299c87a3c11504b7c403516f40baa0735a1cd91cdc8da6036a036ac0dc40e0706d501e712d1c8e7f132e814452e8aa659426b058d879b41005121e04860b40881f8200a14452e8a885702350eaa83d3099311e8c0fff07a3a2de816f6259a1e7f0f46078ba648849fa2958813c96644c8a95720c3460660bac865451d782eed0d728ceb0361030fd184e06661313098a14b502627432a232a94b34065851d5232e818360a2b03d621ef91494102546d5838581cdc4ffa4b343f5a47083e2a0ca88caa5303812610dd086ea46d3036ac0dd80dfe0703039ac0e700e1612d4819611974065c43ce224d94c1c053004a32174122a432a90b92065c42980287d0a928a4b09ed0936432a296f94bc68a0612d408f610cb08b3e1238832e81fbe8b1b12f9878e8128c84b404b50606521682eae126c8dda46ef244a90da806d8053f837381bf407390737830bc48a88f7744b505cc424641951490c865851d5232e818340c1b0515897204baa8ddb46d581e71204a5a3a0802893652e821218121e919a126c87bc47c5a1ea508f00b1b052505a704a3424d91b548dab06ed8969c0f788f8b423c02c6c2284251a093286e846d301b480dd825a9124321005126c8654432c28ea91836079c4b4721e69090c090f0525025192cae207e1e9c8514478b0caa46ed838581cdc25a10cb904890f3909364243014c0128c89560a930b9e02b20b568567a3848324091ec0ca8a47f124d2281848200658465d094d41ffe255b12c10126549288be711ec291c41e8ea568075ba1f910b1c501e4ab8a56f075ba95d047b0a47103f2216382064a1824f1d044181b560daa2e4b0be7063d092344928250f1f97256845f3831e8491a2494024c291a43d1417591776a3d8435ca91c419d606c2061fa306c1d5487a042c71eff87ff8f478200a1759175c8fff03762376d1b4c0dab037101ba00e5c0e6606d508e8d09328498432922f9c0bbc0bbb51ec21ae548e20ceb0361030fd183624e2040fa21584a700ebe47ed23d79113e233e1d5487a042c717258200210050baca5114376237691bb68dde46d301b501b5606d8037401ce41b5423a347378126517ce0bbb435ca35d919d6067806a78345c1cfe13f2128901029107e240e440fa289808f43cde49643cfe1cfe943a0932a469093105d647ff894081f9c8beb02eb22eed47b086b946758353c157c9262080085d65263093cc0932a494526002f9c08148bbb51ec21ae519d60f3f46a796c58200a2eb949c00498437421ba51baea49446d301b500db005de0369039781cd4081f4329223d808f431ae475e093645d728f61167c0c271266a12d012d4181946d301c240e5c0e6602a4a32990ca489fe059d9f1a8200a24d9128c848c4477837393a64207e0800883f0205293000932a4b1093105d64374292511b4c0be7073581ce01776a436435ca29dc19d60f3f46a784285050c1269126c85d6424282519128e0478023c88ebc1776a3d8435ca35d919d6067803520345c27e4093f452b0409c1efe96cc0f7d05d645f5a48687ff83a681f9c90a10ae30bae43742375d1b4c06d80725039a91d042eb90da48daf46d301b601ccc0726474105d6432a22eed0d748cee06c78199831f4175919ec8cf705f5953091f5a909c1b560ddb073701ce8489c049952300498824323d982eb2195148200c7a032c22eed183413f70d730401449b212211edc8f6440fc1005126ca429458d8912522dc1005126ca459522d0936866d05d1840fa1214ac3c207d11de0946425a025a80ca88caa46138199819b610b30cb10dd7521fa1b60180e0e6a194d0936465521265093088f604778251909680549466505ca85d721ba11bae8da6036c039281cd40bca43020ca6835ca35d919d60678035201b081a2e0c3f4613a41f82eb2366d0cf00d762e1509364b12a3a585d721b491b5e8da6036c039980e4c1541194d049a449b219511954865849f9032e80cc0065c453f214a414ac0cdb449fa1740af3418f018ee8f62080085d6432a232a9177686b9435d235d919d60cee033c01a040d4806c203570345c1aac0d9b061fa4fc80cb08660060d0309c08ac0a7e465d015e8118c8529032e2211819b68b96161f0b1e20730e6711d1a301c65341005126c8e6b4737239bd1b4c0dab036c01ba01b540dde024ca1261103e890e04778946832a219991e4c241814ac55b2093485210813a18b00a080a56027e223ac49fc24d90dd813d6217505d645dda31ed25aa1aea0c748eaa126c86d246d5236981b5606e806ed8126509308479048709468200221980ae285724587020ac230c1448146c23af11d50f4e85f585d6828a028ac1dac90250ed3238c0ca906390637a3808baf85498244081f824ca255c88ac2eb91c960e6705e52329917b6194a1b4c392a08028aaf047b015d910b6207e18ce08f70329212651cd486d81baf050c45350a1686d306e8821a012f024848e0119566e4a19961962187e92c346c3a21a90cf019fa1e760e7f079f2373916922dd90d2a1af86cd8658830b08de00bac93e842b8a89690b242af844daa1625169014510d7c48e40bac8654514503d390ce022b15175a8d690d988d9b4675819e00d900d76061502eed434a85e9060b017a00a280c9a433305cf10abc30a80ca88c27118128bc8080085d6432a22eed0d7286ba46bb21af119d60cee033c033dc1a9e06b1036401a680d5c069606ab033d82142233742b482118081484120b9b2195119760cbf0b350400432a215b9104e0a9f0205215e8107e0420021105cd90ca88cba065d8306c456a97b4464d213602d580a6a0515818d809d207a04587a2e581d54858e07a503c5c27c4231047bb23e3d0f6287c2452f02928e9ec32a90cb8a30b4299014c07b3c100530328cdb46d301ce50dc406d4046b2369c9ed410010baca2f305dda8bc40d7296e00675847bc21420d4f10e9a15b91456082741a30654460b173682eb22eed0d728ceb06c581b2116fc175944b422d2116608b74177686b946758353c1b1606c802b8a8919157c8ad60bac865442fb02fac0c280571432c21aa91976067a06cb0c9a83662366d19d6067806a7835d905b417590ca8a2c202b8a353d0d548ceb033d01ae41b2c8a760bac85f6020021759177686b9435e233ac19ee0d4f067b015c9154c51920ca88cab0bda214510b148a40187e86c246c32361d19d60cee033c01ae40d980d7b035481b2844da87a142eb219514530056e42a902eed0c280beb032c2313864d410010bac8569042301029104c2275431405ec8675233bd19d606780361057e461fc17590b2820bd11128898044da2274113e851c4187e93e8436122afc8c4c17590d988d9b4675819e01a9e0d7602b8a2afc5ddc89b928e286cc46758353c41fe15ca41fe4b0e080085d64338030fd27d092c34361233ac19d406b9055f82eed154e51920bac8654511b089010ce0225542eb230580bd205e810a9857285dda1ae51aec8ceb033c0353c1b1606c806cd815c5448c8cab0bda21450157c858a0ca886584dc92199814560c5e19352237111ea305d07f417590ca88bbb46bb219e01b365cda183483fa0bac8654430e0185017d605f602b8a353d0d548ceb033d01b301b2c0658465d83068193483fa0baca19c10e981e641ff60ffe07632881528e286cc46cda33ac0cf00d4f06ab833bc1aec11ef03c522ddc43ba858e07efa580d08008c1702a8015b90b08084602c021044205488001854065445c5884147efc1759185421fb460b054bd0eb410010bac8654461fa1b091b0c8d874675833b80cf00cea035c81ab01af606a908f782eed0f148b7710eea16381fbe855002b722118081484110413016090cbc17b22064940746d5811e41b5406ea0bfe9ea6860d83068423e7bfe080085d64338086f5175e1b9242fb02fac193e86c943652365919dc0678033d035381b0e06aa061fa15b918340827155d065450d2886bd19561b9242eb286d10bd020090ca10654461fa361d0cf006ca244105d6432a219612f688ceb035c86c301776865048c3905782eb21b311b368ceb033c01b080d900d7609098c3f829e029bc42362149428a010010baca180061fa1b091b0c8d874675833b80cf006b906bd81aa4423488270413015b9157e0bbb42f621858d86440c922861262080085d6432a285b5104e05e9107ea353d0d508ceb067701ae40d980d4e05dda2ab9183466860adc94a40cb105d65004830a80c2c21624b9e22af8182c056e45dda46206a7c17590ca8a15705dda1ae91aec8cee033c0363c1b360c7e429505d6460b017a025b2326a0ca88d4f4355233ac0cf406cc06cb019610ccc326a23f0326a08008ec6508f21044104e0826061501858185e2131061fa36191b0e8cee033c01a600d5806a904df815b93dec858402c7016007efc175942580bbb43060305d090419510d728d764675819e01a5e069606cd813640cb089ba060d07bd90b1c3f7e42348d4f500386a9908a11ef8200283f44216056e44230102919d48cef467b233ac0cf00cf703610366c0d787db241fe2104507f2195118340c2a030b20be82eb230fd0d848ceb035c960382a802e2c7efc1001145620d14675833a80d7206cc0205221180adc8c2a41c1040145d7212650dd086e94375236980da80dab0369039280db40706070b0207d1794854948d5083e82eb21951177685e902f5030fd1b0c8d874677019e00da006ca064d219982e381962080085d6432a233ec0d4c06c206c581b2010d48c3f4423015b90bd20aae460d031781934866605f587e8032c422f8233e2002105a882451dfe85161e9d14e80bad049a4338014f00a7c147143c521b311b368d9e4eafa10d019d60678067b880640d020d0e067783468262e432e08008572504a220ac29361ae6088808c74340a341919d60678035c81aa40bac8571482894e5903801e29402288661044a33ac1a2c13f2410d0d4f0bda04144dc9417590ca886b9103d015c90d54867a06cb0327d0ca0866605f59b0c820021759253c082b05dda231d1a0c86780354817d82b8c1001093485d6432a212f0086820190b81030fd408820514675833a81a8e06b90366053cd08148937102a217a424da0bbb42b8a18500d5286584297172e820024699108e472a0800849a4340834381a9e202e44632231d124e8571425882128129442920baca03902b9215c50bd205f60936880852bb80ceb03530aae86a7a1aa50d548ceb033c019e819d414f3468301a242c02231e09348cff0340834380d480d4f0463a249d14fc8572426e025280afc225e080085d6467501ae408148bbb4240017a48e544a8c0ae48d4f4354a33ac0cf014f34683106582eb219512e1217020328230fd197605e8372506c84365233ac0cf006b903660361cfb6424d9175c8caa45bb82e383f9e85e40312031281ffc8f76433807f78128c9f4e4298836ac1c8c1fe905d5a2e2c3ef08486048707f407c7c24d912d40b9f024c23fad0dd096c306d305ab01c0c0a1f1f1f040143762376d1b4c0dab0374036a809308499447b040dc103e8f8f424407de47f5c7e641e2e0bae465527f0d3ee61f4e46d5837ec1c8c11154fb70bab8200a24d9195489464ac781bb11bb48ddb46ef236980da80dab036c01ba00e420dfa07378126109328bab447b01718103e9f93442d021583f4a065c4299019b0b98c2eb919548608030489da84d50a1782eb21b311b368ceb033c01b081aec446a126c9f8a04a321bb11b4c07143ee3040148e1a3c680ce01037040fa3d9d09101f790f711f810fba9f4e849b22eb9186c05d0025b05f1c09b45ebe0f3286700fbe82e2cfbc41218121c0f1e43cb25b0cb56430d80930949f0dd50dab07151f718b8ba14c43dd430d8171616420a28327e0c1006093e2905d6432a2185818540658482b8bbb849b27d38128c86ec46ef236980db00721073787d6c5d5c309c66dc7ae065542eb93e9032aa126c8e664fa3111685d7232a9194e865242fc8189019ac323e08028daa0375012610932848520a50c4703120652849b2399d1cd48dab036c039181bae0bab44b504988200a24d9175c8caa488aa36ac0dcc06ea037b0397c1cce16a2024c21265090a096a02430259c11f48bab441d01c850e448da6036a037b80df80e6b037d0197109c889b64f8c81949194c8bdb18d70caa463f819a8135e13ba3b701962126c84b604ed830bc3dd4323c32941005106c08fa45c58452849b21be50df48da6036a01bb00dd2070a04a325a3c24c4255c24cc256849b47bd91e9c8a361dff0a9f0b9e215b919be06a9488c1db985d7232a93dd21ed24623818900f128ffe433a02dec2064865246d58e67849b22eb90bc40bc607fda1e210ce80b7b0819236ac1b5406ea024c212652e4a9e3a037121b911b4c0dae03760391c2d10251a126c8caa4f32079dc3d688f0647e3a3edd0ce81e87081ca7138280e8dab023c81ba81cce17fd024c211a912ce09464376236980e420bab42e302cec0cb88cd60ca51ea5433a040350f148fe74735a39b916ee0da606d58501d0dc406e806d505c9424c47a640f1487b247f3a2ddc2072940746d5878e81b5406ea0ec61dc78f43840e51b560daa037507a340f008f5b4a03a126108f217fd2e4b1e8b4ec60eff8f42a78e8280e0b8e0f0b0b7605bd8785849b279e00f0a8b760bfe8514c2ffe046a42a4a25ac128c966242e313d585bd9dc7849b22eb9177e05e103cca3ca91dfc867405bb840e5280e8dab023c81ba82ffa1428024c211a912ce251a08028bae42ca076ec3c9e8817040d02efc0bc20799477f219d016f610394a03a36ac3c7406e6047d25a70286e56d63c983bfe0b700c870b55093645d7278e5177c05e007e3a19d016f610394a298501d1b56054943750126109681e3a0a14094684ab8936849b2789c0f64867405bd840e528a6140746d5815251b5406ea024c25c95096806e246d301bb0ac3c1005126c9e164806a39ad1cdc8e6f46d3036ac0db006e206d50377808d488d64b368113880f477e9089c08d64371237191b4c06d406f7039ac0df40e5602e49dfe824d219510adc8d4f4675834581ace06cc049fa1961120e063c168f0caa4ef181971136c59de080289364ee3a2dec0b7207d603ff03fe80fec858a0eeb0778008d488d64b368227c3bce05494eb70709849b225ac128c9b6d0dd90caa4dee843e8e9ec24d9195486e24372236981b5c06ec07358385c2f7c251a19741dd107efa2a7c239c5cf2113e0610046b21b891b8c9d3106d301b501bdc06fa20df0936481ca501d2d380dab04a3259340dd406ec424c236980dc45c960a881db71e9d173c460d0c3f8ec3a16e020729c4e0c00836ac0dcc06ea038b038d83b421da9078302c98ecd41005126c94074ec62255808180f57452508fa8200a205c0f188efe45270292811f4501e08028caa4ec601e01149e0a4e032e244180c800b9e0235259b40b528856103f09364a03a126112ac1d702e4b0401449b23bfd16f610394a2987138280e8dab04ab01b981b9e06ea0733812613ae0046a446b2259c10ac083602462506847d432a91994441a1b4c06d20376101e8200247bc23f60ade454f815440b22040a424082d19124c8a270c7d06cc46cda33ac0cf00d4f0677847bc2b8c17590c1c179f461fa2f5823121b0a1836060c372505d6432a218800c4207fe464f219c094d419c02dee30fe1eb487a847ab03d7c0f6007b242c4818a80ce01c470ca1179202a4a54651c2e88b706d71b72826d01bf00e585ebe0e429028375506d41b4f0a4f0bc905934e3ec40e528a61c4e06d5836a81bfe0702070d038780e220716038c8392c0e500e670e8b23c5c375415451e7f09364655219710a641d0b0a9309364655272783980065c4665814c80a928a3e0e67a73f83a0487224723a1b501b5c07060372014a10958235a126c8bab44ad81740e40c1005126c8bae46552512814960946488301bb11bb49443046b236980da80b2706dd038e80e420dfa05d5a2dfc0cd81ce302e525e95098804c509d9040145d722e2c114e8817041b010700b3c8c4b031a02f292d0e0fd643f483e581f9e11ce03f2219c00c1c4d5a0802893643c601eb137540bab44ad82e78220c046a446b222dc103e841c0b4e94568200a32a919740b8f078b833283736866202e4815250dd88a5e06d3027b81b7406e2046b2229d106c041c041b81408394e85fe02bc91ce879ba3d391e96728a09b292630d85067003cf048e41e746e4e136e1c9b42e31c8086552197138e2853202ca0152514941c0c476501e4438b81e3a08028bae461b015080ce4100d439b26f750da804c40262817841bf40e5a28c70c6b0ca51bfb128d1c714e3ea71e8793c5e590dc490483737040145d7230d8102e0bbf02f0818140af28b8f15770bae4655230d80cb89c5b029901525149c11060235223592f2c966d045b8227c177e05e10793a2aec0c0a0ace15dd0f17387d09364655219710a640b9e02a4a2ead149c072148830369808d486ec2e8d0e6b4737a36980db006e2039083778817c17590d9086ca4675819e00d720d87061fa305cb01c6f74201a1c0c4c0d86fc037dc9bf80e17870c038640fd645bb0fca82dd016f07f3c19c0e16c3f990b741fa6384886c8467581ae437e26f221e0e85ba0f0b05cc12cd0482142f06544dfb21ae51aec8d774675819e00cf40692069d0366c0d381736420021484189e065043272180018ec09eb0b8fa13f1082c1332126c8caa481ca514c37da0dab032e236a80a641baa02a4a2ead12b605d00883025192f2c06ec429423698382c3ed90b743ebe0bac9bf103282327d0c52461a37c4175a0fe285ba1f9f1bdf1f971b9b42e301bb11eb68da6037117ff831c023f80c9c8491427d050a830002ff85ddc6ccc763c606c0b741fc21cd68e6e4737a36981b5606d80371036a81bbc5cae09348654453f26f300cb08a57052d827acbe04313c2e3e864e428209eb832a26e4d195605210627819410d908ceb035c9bb982410491860d826f91376898f0862889682eb230a8c0f413644df41005175c8a9a054d81f611f6e85ba28ad04004959224992f3a88e728df07214723a36981b5c06ec0372172b8b9b865489080f4f83149b92824d214d014ae0a5b36f90c6f031c0f8e849b232a90b920cca0bc9094686e385d25113c235a370205d6432a26e1c0cb086cc46cda33ac0cf006c806bb05c2864fc17590ca88614033302eed36d2327e0ca88629032825ce036441700330c27ac127e847209f90654435c81b30cd5c10010934846c046d84fc8372046a8365219e00d220d4a36d10da6071d05ca872523698727c45dc35cc12690ca88fff051d024e81276097a2c63049a432a228ec4f5c313c4fdc126912bc491e0bac868a467b82fac1b2e327e2446195233f0879e36a513e32f4b1b12032821b210d928d974675833b819ee0cea068b034d80d7206cc069d835ec0d1412390d9386cbc366609eb0d9d839fcd9d413c0d0741001315a9a0e4b9aa239c2776842208150400424d211b011b412460a721b2a4d4803b59145c1da613d611fb44fb9b1182eb21d9817dc05d645dda6c7d09e00a7a34f90400432a239fc23f61a7c426904c952776882702f62305885f4183026f427a828546a08d8443a1d145c3a1a17568b9f2ad3149d0cb105d6432a21ae40d985fc635700e7f0c56a1d980f4805d64d7d247ed1a2c8ceb03640327d17de06382ff3040042eb26b9117de0a0f031c06bb923f804d209e624c9508241246080086544d2a218980cb0922b46cd2108819dc0694135505d6464fa1b210d9286ca46cba33ac19dc0678067b833a81a2c0d360350035780d9806b20363035280d1409ea0d66214a817dc69f20800849a432a229f90a148cbe0240023f8090406584205224fd0b24094b02540249d104e1a3645970484462f4313c0c5207a40d0006a3835501241020021759177686ba467701a5009a889ab421113698200217590a721a900d4b233ac0d900c9f45f782eed0d748d764677019e00d280d1704d5a10108fdc10011a2c0d2708fda10102568269e08009a84093505d6432a267d80cb08638064fa1b2119d606b909208bbb82360236c4fb413c014f40a6b029c01d980f4869d2080086c846cba33ac19ee0d270345068184d541001093485d6432a26925189e0626032f039fc315a9a54064fa1b210d928d974675833b819ee0cea068b034d80d4006b9034701a2813d40bbb42852269811fc040a4c78093f82002175917de0a0f05dda1ae50d748ceb0677034380d2868e2345618ad4200217590ca89a36032c21b311b348ceb0677034380d900694064fa2fbc141e09aa4211092682eb218e0193e86c846758349c1a6c06a004f5014290900579e0ca89a1e032c2687d0c700c9f46cba33dc0d141a164282813e8248c68502eb417591b3499f60677068380d280c9f45f784d482eb26810341c0c9f4bf322fbc0d7495ee09a9040043642365d19d60cf7069381a28134e84220425892682eb218e0193e8bee2fe10654469d234ed19d60cee035c81b300d9266ae0ecc0e7f33db05d643662366d19d606780364035d80ca097cd193f07a40caa265980f3c06544ceda47ed1a2c8d17468d2604019d60678067b85cfc0d900d7606cf19ab8200212690ca899bb032821b210d928d974675833b819ee0cea068b034781a6c06cc069d81a2813d6173f04fba5cd50cb0853402900239c127e840a423f0249908400b9b12cd06544625818a8189e06290cd5227ad1a6c8d37434e233ac0cf0067a03640366c1aee17e60cb105d6432a26680193e86c8467581ae40d980bbb430a0658832a219980bac8654432c21b311b368d9e4675819e019ee0d0e069d0362c19de0d76068d02eed1e7c0f1703d0a18e40f448b6e0cc304e184fb410010802849a449b211c024ca04720205224fd107e04ae023f0249910bc11cd08f783aa91e7e8b1e0c00840c9103e8dab055b01c6428ac859e45c702d28128c8bab485a06ec832a228180f3c18a90b9f85f842ebc065843662367919d60cf70364034680ca08c9f48fd818e8c77c62fc315a879e0c93019410d9086c946cba33ac19dc0cf70675034580d7206cc0be5a35ec0d1411fb0c9f214d0148e5d920800849a42eb21951325a863a031c02eed0cb08c1602f625f7926ac8a6b02530249d104e566e0bac86544b1e229ac14ae06584bef1603820021951321a0c9f4b1e21b210d928d97429a014d814ae0ceb0677033dc19d406a0036605f2d0d1c068a050b219610900065e0c78040a824d217590ca88c76031d018e02ff211fb0c7781961197c065e065d831380c4c0bbb435ca1ae919d60cee06870346c0d8406a10b04824fd31e01566453598c58bfe04008200212690bac86cc46cd2366d19d60cee033c034380d8406a10677835d82c120bbb449fa17a00c5009470c62a13c009e204f2053583cd90f3487a2479f03c5c0f428eaa428422db80900040a42388249d10bc11ef079fa2c78c31c30fd0f42858905c587a082eb21898b854195113d48d36469ba1a7119d60678033d01b201b360d7703282327d315e0658431c18ad8313062ac0f388a2e1e6f05d6431d13d8824d2604023f61898427c813e00a400650449fa1b211b2e8ceb067b834d80d1409eb447f04918200212690bac98594c30a18e0302c8a57064fa33ac0d9286ca46cb21a800d720cee033c019e8142e8d3b06a5033f80d5408fe02400120814fc893f4bcea13c009e204f204a3811c810bc09fb4315018a430c4854a054b02a5c0f24080707db21f710eb48f6a47ab221ad16dc056e42c405ff4bffc5f9c2eb41f1013d68d36434e233ac0cf406c806bb97e6832a2613c13d68d36469ba33ac0cf006c806cd8497c32841001093485d6432a2605919d606a0035c81b300cb08c4f032821b250d948d9646cba33b80cf0067a067b81a181a760d6e03680352819fc06aa0345027ed08e408e70475024fd14ac08fe0813a285d124c84f2031d0607d152c0a970203021ad0adc8b17030f12bc82eb22eed182c0b7f26ad0b6e05b78fca8655239ac0e705e061a1c06c803282327d09f4050609230654468b2345d1a348ceb033c033dc0d900d3706cf01941193e89eb4627976085c717fd8b2222e7c979c40c924a05e5a0b8c441a08e204a94208892782eb219511a2e8d1a433c033dc1aec0d9e08ea8bbb82eb21b210d928ceb067701ae41a760bbb431489f7830a0bbb82eb21941193e862906370bbb852b818e020865d920800849a4313030580ca092cb49ab21b25253c8afa02e10129819dc12b246a7047bc104e2aae0c52063a1777049a468b01a802c1224fe19548e16073705dd02a4c37fc0e0804f6143d09f64239093f832e229982a4c4458384c19511a2c8d1a4675833dc0d900d9e245b17730ca906544330032f894dc19a432a4276d13ae85fc0c330d0e094c8927849b244a8128c8531088f96958bd184018307179f823522359116e4f6a2e401b32187e93b21377049a436424ac919d604722b230ceb034088c68200a11a92cda08b7103f0531022e015252d2211aa0ca88d16468d233ac19ee06c806cf01941193e8c4e2f010a7e464fa333c2974336c32e431bc32c432a90dd086ea46d3036ac1bbe0e6b070b025bd0a9285d00527865c836101b20187e8cbb0ca106c2187f0e6e201d09364369236980e12095b0a930c3f43282327d0ccc47e20ca886a00366014250c70196212b624da0ca88c760b5621b2119d606a0036605850284c14c82a4c1005195485b90b220207d11de049943742418d0b920da605cf1487849b2371c1bb6518a08b8251a08028daa03750207d08f4125a095c445a189e171f4b998650832a22af80adc8d4f467581b300c2c19620ca089fa4364a33b869dc100510b4085609dd067803300352853f41005126c846a446b222dc08b850060802846a446b22158106c207e19d634ea14560c4f029089f785bf86618200a126109328485203f09364655212d014cc04984374236981cd605c60cb90d874b7ba19e018de502217d62eee080086c843652365919d60678033d16b7820021b091b0e8d8a4675819e019ee0cea068b01aa40d085ace0ca886c246c3a33ac0cf006cc03650461432c436b837f45b54200c1b311b368ceb033c0353c19de5b1a0d848d874675819e019d406a92d8d04cc13f705d64675233d919d60cf706a781b080d78056e461fa17a45ddc1cd91cdc86d406d581bc01b54081f4242822e84b7c1ae50d788ceb067b8353c19ec10a12a0d10a102b10571836421b291b2c8ceb033c019e819d406b903660361c0d5410a12a410cea068b034180d54040a485084fc80ae2884a118d06c848e986ca828a031d864fc100508d486e246d301b481bbe081f4242896f8856031ac868c3add0b5c3aee0b6052f62d0e2b3a126c911546d581ba80930896a025a02ead0a928724436c070c870ba36b8372412d02a4c3d3914563cde175c85794b4382f685e5425a85d5c2eb90aec85fa0af3166408030fca45ad0fcb849b239ad1cde8da6036c01ba01bbc0946447782e9824cc24d9175c8caa461b0196412b405c804e3227290be218461134235a08028b7a024ca12611756883b0246216982bb420d81074271a195486ec46ed236980da80709039081c200a928bab466d0a678655223bc093286e84375236981b560e6b070b13ff827a079a849b21b491b548da606d581b881bb608d642270946849b232a91b5492f346d582e781bb60e6e201f0c9f4364233ac1a6c06a004f5050988e70464c79fc13d075541d6109e81eaa09348654428e01f590ce029fa09040c76049324fb864fc33dc6cbc16b03d1427b84ffc1ba10dd48dd746d3036ac0db00e4a0735839181cd455160800849a467503458297c102a111e060e137d0a570cb10e1f4388a1c491b4c0dab06d7039281cd60e46039a1545847f0295828441001081490a44aa38cea86150bbb85e7066182002126920ca094a02052120048fc231d088c53661b3651c6199c259a0bac8bea135506814683a33ac0cf406cc06a5851c453f433b834a410010bac840a433b233b80d280bee13550947128d0400435ca1af119d60cf70340833d8118e84450815040042eb25708118e84450205233a919de8cf64675819e019ee06c206cd81af028e2446a0e128e164386236981b5606d80725039ac1cce07242a8b05d64340a52a919d60c17233d0bae46d7a56190db00604060381c985e5433b8350c1005126c8bae46552261c098c0efe45bd85218128c86ec46ed237791b4c06d4036c01ba00e00072106e7039bc0930850045d5a12310c6250e208008cea0ab621084205431ec50bc10010814886b4675233ac67dc345849fc13404ffc24d90da48daa46d3036ac0dd00ddb024ca255c4a341b491b5492f346d3036ac1ccc0e6e28210b7b1dff157b0755a27983ab4279c09e83d3e08008480047f0102921488cea44bb15498675233bd19d6067806870345c924434d80d4009ea0a11094645cf100e8a968eaa820021ae91aee86bc4677019e819ee06a1034e033d8081489ea02400508888b06e882eb21e710ecc0f1607a581e900f3c07a143d12289c1776953744bb01ae52a6e8ceb047313e7867581118a4d42eb90b780bab4a082301c0c082f2a18cc2f2a16f6047a0933058a1e7f09264493a23fca33418305ddc12690d728d764675819e01a1c0d172a2506bc17770bbb482291ef84f38f36832a21ae51aec8ceb033c01b081b360c2e09da10c185530572823a02a98a3441759298c147102b9215c5187e85e9298f05494384a385d1b4c0dae0a0281b9046b424fd23f608ff124d04b20b450d0e48c414c6820023ffc088a082b020a02e282cd410010ae485714a65a2a980ac4411a080084bc0a79a33ac0d020d4f08c0a231d0ae485714425020ac115e4292093485d64675034580d72093f4a7223419295486780354815c90ae285e902fb0bbb820021269230288c744550257c0814882b020a015c9238a1242118c88c74833822ac08884292093486544857824fd20ce86814a55233ac18364e620bac857242b8a15480ac22eee0bac860105ff8bbb83070223c118e84de4a4e06828455093f877383a581ede91931d75049a435ca35d90d788ceb033c033dc1a1c0d17067b024fd23f611ef047f8490861787b48340a1a1119d60cf7036603628a44c48e86a7c33ac68b422bc46342f292276329a0b208dab1c5510a21b370cee0d310ceb034088c789598d1685d7232a90c820c86032e22f291cdc8dab1c970b8e02e902c985a7c22bc49fc11f849341624162c1d7228e230fe1b5639ba1cd619721dfc8478024ca51f5213e1ba616f605bc1e0f0dab0737065c8200a2eb9130e04c613ff0936465522519096c05d0023421971171e229e0ca88cde2133047e0815093644a3237690da806e008bd08e6124f057248e289278240811d085241580205418642764251908b811aa093486cc46cf233ac19ee0d1b068d024fd23f608e60953103942bb236ac388c1c251c2e870c46d3036b80db006ec037201c90817c24d90940045c023521b91220c8dae28150caa4376237791b4c06d8038481c841cde054945d5a1498173c1972126c8b7b0a1405075186c06e846eb2375d20c68da606d701b601cd607290735141e861b01bb11bbc8da6036c01c841c9e0e66073782ead0c0c504209328498423c13fa8a0a8152527aa8a1b0318865286552149813fc065c4320865286552329d194c8662066b065c8254893f870b814982a4c1b2864fc1265228640e608028936436901bb0103e844c128d05c902a4a14c032e4157041f418a05ddc12184a3419e06ad4361861fc4acc61fc33ac9cc421dc79fc2de816ee3f2a09348977025d093f8831849886cba33dc34542e384a3418a409904b2e19d6353e223a30fe1a1c249e0b740ab60aed104e0d9105c822e704014735a39b91b4c0dab0371036a811ac889b103f10b50cb9079e17770bab45cf8946849b232a914be053004a3219711bbc86d81cdf0da61cd705d6432a24f04278c0c0e277713b10d85040044030101026260c2b269b040042eb2201c080c05da05db933d88fe02499124e93b0423884c4c27664e6a183619622762491220921a6219d64ad2272e93a309a204ea519d612b4460b1399832a21a900d900a7e4328229688fc417590ca8866009cca33ac0d90065042f412b88423840a89b49325832a21b3085f41001093485d649c024978127e847e047f023fc185c13864675833a82568840a45d7820b8976c19510d901244064fa1941197c4b660ca8934406170196126e88626095a233ac0d481244053f214b0963c19410d9086c94365233ac19dc0678068b01b401a94124e14fd040042eb21951080a0406060701759177691fc035ca1ae9124c8ceb067701204090006c806c7830b8937419510ca086c84364a33ac19dc06cc03680198432c43c5899ec1c010e028da6036a01bb01cd6070a0835924f824d21b311b3c8ceb067b81a901a344c820800849a42eb21951264c880f074d81270177691fc061701ae51aec89274675819e00d0a06c806cd819410cb08c4e062788ee83cf010010bac86544205230388f6424fd0a5829fa09348d8746c5219e019ee068803420249d1294231e080090b2081505d645d7817600bb205da05db04ab023c211ec04932249d25f28481024004bd925ba0650436421b250d948ceb0677019e00d9806d006a511f78200239fc205413d850fc10010808047e258f06d246d5236981b5607210737105d82eb2195123c209264493a11c4258e88fe047f84b790bd00c160328230b891e448e832c44b510c4c12ce064fa30b80ca88658463f2366919dc363e080086504965a365d082c0cf7258306c8467581b30908c19410bd886c946770d7b824d2483449fc2c5c182e0572488e0c3f83450927867706ac834281b20242a19421ffe08ee45c381484330c1951185c1098485e0658835c9098867586c283642365d19d60cf7068b01a289524100109348408023602368093c0778077b924988fd89278200220b81056092748be08c782eb217a80bd2065048c38c3f835301b20155c85960ca10400424d21951239491a642b92257c10fc0d4f435421aa50d548ceb0677019e00cf40d470340034181a940d87034483658118e8c3f4493a327d12940666020a0225d09b80a7e451d0283809d014ba1b4e86d41b9d0daa103f0c7e193f040042eb22b18084c0bbb449321ae519d6343a08e808e718bd0ceb1a57094642a4a43883764313c32c419511a2c8d1a4675833dc0d900d9e0328230b8197c196211fc24fe128c881f46eda36ac6d5440342a4c12690a580534049fa1298330c47f0249447ec493412c053f4102908fc24fe0bac86c805f58c9f82eb2195117d60614064fa19610d908ceb0d9905d6460706548205223fc08e224fe0ca88cea4677a33ac0cf006c806cd8327d0ccc19620ca8921f4675834580d9811fb032c224990d148cf706cb8199864fc19511a1c06c804932327d23f68666068d2196119ee367a0c50062911dd065042f40bbb88eb0654844f81b8846b422784a3417590ca88d16468ba346919d60678067b81b201aec0d9e23b1040042388239808148aae02130570861591e1824d225d8097224fe197619620934865444a58129814fc8a5a032c218988844100108620867081505d6432a233a919de8cf64675819e019ee06c806cd81af08ec417590ca88d0e4345233ac19ee06b903660365c1776865046170189832c419e06bb433ac0cf006b903660361c854c46a079fc100110be0432081504bc058d010d0124c85724344a19e835543f180ea407fe03cc01f581ff4077e07eb23b19233e3dde08028bae42ac81560103e8bca442d0216c0af085f802772277913cc136a177686280ca1099f04cf052883010f4e82e104a9858d010d02302917b0ae504f21d5504f002790756858d1193835c8bbb8525047c8200a2eb919548c36020f02c1d0be2066402708612883e84230212a86814342233ac19ee06b9036603628854c2eed19d61ae622301b2a0c722eee189c1942175c857945ed1117825e010d01634231a0c5408ea0b35117a0d1106a9433c0d0682cd245d0364c33ac36441b2119d61a8219dc1aca171e441a0b9045c210ac126208028936487c2279c22c8886e021c8207d1b54914206d58376c4a3424d922ae106305d5a12610e428e4746d3036b80dd806e404a32259c23441005126c914904a321bb11bb48da6036a01b880dd006e002342126110ac117a126c84b604b5011a109308dc746d586ea865521b491b548da606d581c841cdc4382175c85f902fc0cdb881b8126513dc050011f5040145d5a1c851c8e8da606d70377c0dc8096f4214046a865521bb11bbc8da6036c01c240e420e6f02a4a2ead171e43aa171e43a60ce83d3a0ae28d87433c06a985dda305c61fc19e06c3c2bd8583c41204a3424d919548ddb070b039181cdc094645d5a25b80ba005494665065c870b0549860b0661887d0549849b232a90dc486e446d3036b80dd80e6b0723825190cb885d0175705320cb905c80fb5093646552438417568b8f0874825190dd88dde46d301b600e120e6f02a4a336832e424d9195485d004b7019710a928e6b46d30709886e893685d5a2e3c0ba019720e428e474392236981b5c06d8037601b900e1809464234a25ac2a4c2eb91c960e6705e5219490bf2329e0800849a4205224fd109404ba118d049a44a70253c330c15402c041951185c1099187f0c2e0cb1088e127f0d76433c0d9b849b232a90dd80ddf073590a88735a3698390c32e832e417590ca88c0e211905d6432a2303883ec2eb917b40bdf194f0c2e213d0946432e2243814cc25be080090050935067819df04004218104f836a070182eb21951181c1098482b8658866f865882eb21951181c416e0800849a4840810291156043004632419c12ee24fe0bac86544675233bd19ec8ceb033c033dc0d840d9b035e1072824d2219820ca1067127f05d6432a234591a2e8d1a4675819e019ee06c206bb03678185c0658482b905b84db09ca824d23ce849fc17204a3424d9097c097f128d06ec128d04ba045708c684bb8221c463c1ba10dd48da606d5839ac1c8c100d1757063217950c2b1777049a432a2127832c4337c182c30fe093084994244023d840fc2198154e15ca10cc102a19d6359e0800856202d1210842b8c33b86c34369837642eed081486bc467b8cf6867581b2064fc305c57fc36981b5606d203750207d09101262182e2eee1cdc100d2065040146d501ba8103e890f09310dc706ed8391811ac846a449b22ead096c095a128d0ceb1aaf0da60da5052105130a7e8200a36a80dd40498424ca243c08f4207e128c88b6103f0f3a0200212690f3c4016126c8caa46ed838581cdc100d02a4a14c40a64094642e4865c88008caa8200a36a81bfe0702040fa27b808f427fe0814893f4677a19e068bc19c819ce1972

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21646 25741 == pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21646 25741 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 79, 90, 111, 113, 168, 193, 206, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b55 b56 b84 b96 b103 b110

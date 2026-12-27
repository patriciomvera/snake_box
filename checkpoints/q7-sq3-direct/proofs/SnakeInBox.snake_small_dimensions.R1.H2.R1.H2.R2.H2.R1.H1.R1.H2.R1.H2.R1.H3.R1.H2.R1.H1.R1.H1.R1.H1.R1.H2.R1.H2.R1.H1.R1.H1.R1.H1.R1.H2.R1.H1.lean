import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 20342374506501) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 21442020368391) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42333143932933)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 26939175837705)))) (.fork (.fork (leaf 44531361882121) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833174537) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 101716168319113) (leaf 128104984289417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971431) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702591025317) (.fork (leaf 134702591025301) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 65424633258007)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 101717107859607))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (leaf 118211393151111) (.fork (leaf 119310502125765) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 119311039013001) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534031)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319301) (leaf 134705007239381)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 136903762026697) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313297) (leaf 70925010280529)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 65427854876711) (.fork (leaf 128108608643239) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192058063) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 132507192107217) (leaf 141303419347153)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4473273))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424153))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2f56a2d1c1ffe5e1931af225e81cbc0e9b077303b9c1dee077e03c023c181de6e30d1ddd0fff2f0c98d411cec075a03bb03dd80f7807d103ea01f590fb00f9e718687cc87ff97864c6848a4e073783ab80ee807c203e201f190f9007c0703e181987bdc3ffcc67a07fc07f301fe318f57864bd98633245fb03a280ec80efe07c503fcc1faee30d1f7d5e193194218600e920768078381f240ff40fdb718687e1af0c98c790e84076103be03e180fe00fea03f538c347ddd7ab50972052107ff97864bfba630c422001cb00e5c0e6e03a081d100e8c8748073f21cf1c0f980f2c2d8622307ff98c140fc0e236426d62e68645b7b30c5fa8ca707459828cc46c84dac46b62fb426d6236848ba29fdc0f862eb44fb18bc512760e7a6f5917f3439f57864c0f86235475781f05be701efabc32607c078ba1cc40f13886614fe8fff2f0c989281d1c076607ed37f341f9c855e19d002c2cc510628a42190982519cc86744675a19e119ce0cea033b033c80d3c0d7e0346034d81aee0d8f036201ad817de0a7f42e4232291ffe5ead463b0336cc0f805a402b2150c958e00702470521b281b3c0e26071f03758ac200f5f714d03d295ac08bba052302ea90f7085ea03190aa1d18f6c95005ed018840c9c8cbf0537819910c740a2a45b7823e859f429fd19148fff2f56a336c09ec628b452301ee10a6c0a8f6586a297808fc08ab2c510fff962b0fff31350f3b864523ffcbd5a8c76066d981f00b08294b249a94c104c1233542a98ae3340be00b8f45c72ce7d16e60ce70327219e81a0c126442d903829a6540d9e07afa375ab08581f0c4c692494364a1b280e040bef94970bef053fa17211ffe5ead466d9292d1c0c8e0a46cb836780e320dd6080035840148c0f5f43dc2604c550e8bba2a4ba2f5c18f684c8b21f0917453fb7ab518ec0cdb303e17b3013ec623c449d83a2cbd6452284585073eaf0c981f0c46a8eaf07c597ee43e0d888b0bed88c4bf9a0fbf308207dcb11122fccbf9a05c94645b7864c44a8bfb05ff03b280fd8e0c81e75607c2f59610987ffe17a87ff97864c0f8621703c821e380e620789078f83a7cc0783c6a14fe8fff2f0c97ab519b64b602a59986581d1c076607c703f9c1fe40fda47afa1690c3320fce42af027b87c68d509043702c18a9083d500244a12291e768564047d023980a6261b307a5227bcc38ee1db4317187b10d9407022f808ad7853fa322dbc325ead466d981f00d920e26072382cf90b780caa430506511152c0a9f02a93d78820022459bc325ead466d92bf195bc06760687834fc1abe2a260547a1288092cacc6423f023ec106c04187a1b04014645b81f0a8648702470321b281b2e06c9070b8391c1b3e07101e42032a90b78061202c121178541220ae0800de192f56a336c5768a88e42f9017c40d688d6a46b5a8bb419ce0cea033b034680d600d5e06878a8982d4eacbc0201020d808302cc17a1b5ead463b0336e5cad7ab518ec0cdb2f66186410ae363aec3080917453fa322d08c009ee30c2a29581efe8796427d5f0eb051e115848ba29fdc0f8093b074581cf9295d7aca1cf40fff30bba3ba81df460940f030f1747ff81f81bd5a8cdb04f71542410dc07be07df9828de38c172519168fff2f0c82edc0c380c3a061d818780ca2065203a501da41ff487ee705197ab519b6607c2fe681fa10fc4855e02c418460afa6079245f983cf90802e07c0607184c0aee26140309f842e11b9e8dd64365036780d920e0a081c882b84ff1eb48200b81f0c270082b4364a1b280e04499208028430056d238191b2e0db6038801690a8f4100514fee07c054f863911c6e871c471d21b281b2e0d9a03648367c0e1207100703922f915b48aca2457a20ad0b28089f04c7884aaf56a336c10dd5dd6bd5ae0fb05a397864bd5a8cdb303e17f34c212d551708222c19f1a57864c0f807dc475d981987e3d7864bd5a8cdb303e15545bd640b06078ba1d72864c1005122e8a7f42e4a322dbc325ead703e02fec17fc0bff0765017640fd88b4707dfb82d41e3e8bf32fe681f99c190058802af05f491c6e871c471d21b281b2e0d9a0364836e80dcc0daa038481ba424920aef4579259c10b68081a0211024fd138c84e1454f81524148c351609b30401703e01f990b10055e0be9238dd0e388e3a43650365c1b3406c903848381c24920af2456d2227cf9b429fdbc325ead466d92d807c68886e2a8492c501e748f5e45830f540a90807e6429881578be027aa214fedead44f5015440a9804fa04f9014841e745ead45a397ab519b654374583549c8200a29fd0b92de192f56a1300098204c2077f81e100ef48b4715fb029fda83ce07d4777a162017e6055e296881381153f0452bdd43bca0b928fff0553817700e740759077583ddc0fa40faa07d583eb90fb207da025d029fd92565ead463b0336c168e5fcdb21b09164645380f1149e0528039b03aac1dcc0f7607c383e3cc0b204bac0b10521bd5b5ecd053fb7ab519b6603e03c4227d817e6604c07bf3812016155332bc325ead466d94052a6b429fdbd5a8c76066d8fc4d1efc8a9f080722c28a6094c0ebd5a8cdba9850a7f42e4380d50ba40e8707630a5bafdcc29fdc05c8740075f83bd8bf5284fa1e6d0a7f42e43809d174e0e8f07670a67efd4c1001bd5adfea300f98035102c04b90290dfdd8200229fdbd5a8c76020485a5809720521300801cc113ec0bf33008a1622fde57ba873dd7ab518ec04da7ced0a7f6f56a31d8bf5289ea02a88153013ec04fa04f90148409743e6f2f56a2d1cbd5a8cdb1ab0b7fb0b21485710219150dd0b0812be6f56a31d8bfe085f06b9d5e192f56a336c57683c9e160c0588bdf704006f56a31d8102e0e5b03a60585809720521053fb7ab518ec0cdbb7dd091647ff9786408d80492072d03a680eac075903b003b1c1d968ecf03af37f20bf983a7a0ae37baabd9a5ead463b0336df4cc29fdbd5a89f605a397ab518ec0cdb29e5a2c18bf748eb745f9940500abd53e2bdd43aea0b908c8a6f56a31d819b65fa942e882fdc0bf80c9a07c502e5817364f9007e5a1622a99d7ab518ec0cdb2fcd21ef00fa00faf025d058500a425f9d4583593caf56a31d8a7a2f9be122c8c8a6f56a31d819b65f7242d4016a41f0c07f4025d02d1c171686b043592339c0cec0ce6035a01a480d805f7b2fbf210c8b9f49763026d02fce93a57ab518ec0cdbba075ead466d815780b10564b2e7d22fcc24921651a9ed05c8464537ce10c32061a03e497d481f9e84ba2f56a336cb9080b0a29e881e45bd5a8cdb05a3862611afc86c043612339c0cec0cf2067301a180d640d0b0a4117ab519b6613ebd5a8cdb02af016200974380442f802fcc0f22852004f7031e91afc86c143612339c19de0cf20673034981a16160f04dda26e9bd5a8b47535b5efc42b8815780b105f1802d217ab518ec5f1e1aa997c890f12df2a6f881249856f29d0c1c148d9e06eb029fd89ae8a9fa2a15ead463b0336c09755cdabd5a8bf3025c82d1c0a420789bd655ead4290012e8122e8c8b6f802295813dd7c3a0d9286caa3e15e192f56a31d819b6354a25b0021b87aa055092a4201e59181c1b2642f854eaaf0c97ab519b60b47ab550b0ebded5ead463b0336c9c4654440f1904ba2f6697b98bc325ead463b0336cbdd40f7f03c6353a517e73dc6bd5a8c76066d82c2a749d7ab519b604da029012c5014fede192f56a31d819b60f7f043712d80a9663eab44f703d5d15360a9f02a90f5400ac805a4024522399f19c2d1ef56c322d169e065403a081d801dee0efa03e101f441f4c07f103f903fac0fec04ba2f56a2d1c0a42490b03ef37ab518ec0cdb2f5903f2916154412bc325ead466d815c40b1156aa1ffe04b9278d937949e305b9326d3829fd1ffe5e192f2b21368147e5e7f03fe03fe81d96076603c083e380fac0fae07f301fe01fe40fda47fdb2bc50b4c4d8f466b82a7c552c8e47436501c600bec086e04f7110341e768f5f6f40a157951b43ffc9bba3f3aa9784af5053fb7864bb944f1e26f0952f49bc04f20278c9377ca9f2c96907db821b813dc0f3f6578a13e8bcbe5e661f5621fa5281316aa0abc05881f391798559c70a0e0f648beaa9750cd705f5110340f648b0e1aa9927b92812855ea9750fff2f2917941a97a1d9a1ffe4af50f030a7f47ff97864bb945e3103fe03fe81d960f8e03eb03eb81fcc07f807ed23fed0f208a4b07ff978cc9b1eaa964723a39290d940d9a06e781b3017dc4d5a95e30fff02d307e0853fb786492d254bc278f137849e404f192a7cb36601f6e0f26687122c182812dc7a454f8ad041f8c8bf3280a015789f0a9651aeb30b1a05a3176f519ae0cdb02a082a1c151605460547137949e305b93278d87ae01ffe5dca2f033377c3fc57778bbd0d4bc278f125a49bc24da52a5e937809e32448d07db8525c5b5612536dcaa361919ce4af15aa101001bbd285880b079104908d085f004ddaa01d45d53c703f4c3ffc0ff80ffa076581d981f1c07d607d703f981fcf364a1ffe0b062ee981ff01ff40ecb03b303e380fac0fae07f3ddc8aa5e13c7892d24da52a5e937809e324f2007dbddc587ff92c2c7f943ffcbb8a0fe69b25496926f085308bb7c0f264a04b766c7e34583d7494245919148fff2eaea24ac149c0a4f0294014a40e6c0e6f075583ab81dcc077407bb03ddc0f840f8703e201f191f1e07c82eaf231d809745d99458302c281efc8f7b6ecd81e210a41530a14fe89f6b4270a7f4290953080f10d30404fb1761d0b5c0f7e6988a29180a480f6647a7a311c11dc5317645b299c85c7a1ac10d648d664673819d819de0f2b467301a1019fc529902002100514fe85c953048ce109324048a4244a40011e9e88e6023b0373d0dd0853104c7010310d940d9704258213c0d920d9f037c020ad08cc850c422344e6825d4f1b848b232291ffe5cf845a7816a00b5205aa03a001d081d7e0761077b01df01f0c07d003e903f7c0fe00fe643fa03fa8ba68dd33453fa12e8171686b04358a1ac919ce0cea033b033980d6806aa034901b00b9f4dd3202920f5aae95dd17825d4de182e4228f8188e0c7b458f231f9177d645a086404ba26f0a2e2d18ec06b043592339c0cec0ce6035a01a480d805d1b2e7d2136a95e429fd160c5cfa6e7e1763825d1378517168c76035821ac919ce0676067301ad00d2406c02e8222c18b9f4858603f2342a8a8763eeeb9fc07e4685503eed2ec6543bb9f50a7f6e7d227d8ad803eee1e369678960f0fff2e29a28dc0a880a8a2e5a01ff01ff40746074703b2c0ecc078003c083e380fac0fae07f381fe01fe45c8407e733c7c1ff6dcde051f879087ff828e80a3c07b847afb72f8b986148c053faf209b9a4855188bf279865b48373d0dd086ea43650365c0d9c06c9072381c641c8c2a9624eb31178827c3ffc160c448d03f0298264b7410c829185cba64b73c8287ff81f81249286cc46cd0392add7c1725b9608bb70290cb05853fa322db934865403a083a180ec00762077d03e980fe207f207f593695b9080c76029003f290f1c89f628d322c1abb2d71d8b8ee5c9642908ff6ae421724c0ed5720e14fe85202e41a11b01cb4075603ac83b1c1d9c0eba474f370d513ec0b062b600eb782b8d0aaae40a1486790414849bca5b9307fb83edc1dac0a3f079336e55160d6dfe0a423c2e08028a7f42e4a31d80ce24f182dc9925a5098004c1026103a681dd40776077f03bfc1e0e0eef42fc171850b1171829eb03bca14fedc58458503bc9b8b289f6051f876cadcdd4b9a2468aff89e7e26091a6a0ef2825d010011ffe5c3242050205808d80e5a074d01d580eb20760076303b1c1d968ece076793c7918ec5c384583122e114febe99074f227d8b4263adea64085711f4c829fd1d3c89f6a6050a7f42e4232291ffe59092dffa2e98174e0619030d032581d1e074903b403c1c0f9207d907f581fe8172e05ce03fe3378131308d7e43602339c0cec0ce62e051703db82289f6b82153d10b078791ae0594f440f2289ee69ff09ea69130b062e0301e452c1e8a8e14fe89f613048d09816140fcf6b6007e18200229fd1ffe5be0440b825e81cb60e5e074d83b9c1dd60ef7077d81df80f00cf18463b16f9c1dae89f628a7a2c181614575d0ef104da29c6a2c1814fe8b0a03bc33a5abb2c3ffcb68c4de52dc996e840ecc078107c701f581f5c0fe703fc03fc81ff6dbcb4583112344c120fff0ba111039e41429fdb746dbc642a8936424eb43ffc0fc0dbb5426d029fd1ffe5bbd4525129c87afc17d81696056424d4aaa591c8e86ca03813513853fa3ffc29200790452596eb8552d117e1c8e8e4a4365036681b9e0702036604924138c8abe092b0ada87ff9337c7e756e691dd40776077d03bf8b7316dae699613829e404da5b72f0586b7254af145875b92a6cc1469879341cba575d6da8b6f44ddf258592bac92d24f192a5e83edcb6fe0f266dc296d543f4c29fd95e2b54104f702fa82ca36d2e14fe89f629e8a5025ad812bc608028a7f42e4a13000982072e03bb03bf81dfe0f0b6db5b52e513ec0bf2296884e0a66f8ef2853fa1538b6c2872e03bb03bf81dfe0f0b4525d4b9a6ef92c2c95d64969278c952f41f6e5b5403f4a5024a7a20f2644f74f1dada922fa87e3429fd2ca25b4a429203c991f8c89ee0437443283d932bc5a1264a721e4d0a7f42e4232291ffe0c762d132174417ec0bf702fe03a1c1d140764077f03e281f5407f103fc22e5817364f9007e5b6ca909b409f6287122c18b4263efa14fe8f1e54b7169a4b4d68432116b08afc1f7cd64b02c413e4c13dc0bea0b288b1b4aa3c5ad903d72311c11dc4992463da1e711a0c8d074342218b8181c0ce70675019d819cc0d2e034c834fcb6028a5b0547a1411143c27ea080084016d7684a291c6e871c43650365c1bbc2db80415a212c0858085702063284009880f6f4505214404dbc100514fe867008072391d0e488e4a43650365c1b3406ee038401c581c6e0e27070f0b6e00b18082b455f22508200a29fd13fc5ac7454d840391c8e86ca06f796aa108028abf04cd820f8a974050c4bcd0159100f4100525148e37438e238ed0d940d9703670375c1bd40e470395036d81bbc06f80384838b81c9e07012d50831ed0c5c5aa62d54a20681336083e028625e680ac968aa0802882b45655658853fa322d14cc0caa460faa668200a29fd19168c3e2d47aa83814cc0caa460f8a999199e5a930415a215a211c1005157e041e0302057a8200b6a11b512082b44cd820f8286410051594085603ce23038ed341005122e8a7f4645a2a99b4e004fe028521425108e08f74415a24b809520aca042b0413870e4058243350caa853fa322d0a780caa4605ab6f87df21622bad429fd153c0a9f02a482a5c08028fbe6b258162045ee4f93043708afcb4508bea0945238dd0e388e3a6a8f01b281b2e0d9a06e30391c0e540dde0727837ecb46e0c7b4317169040a4c879c46070b6e01056842c042b988b8200a322d0c0805642d1a2ae2cb4548caa442b032e8f6d430f8188e07ae4200a245d1916860402b2168a910ac1ed615a50adac655445c13c90d9aa17d412e9a0990fff2c9a22c18b4208440039601cb81cdc073a03a081d100e8cda181f3b0730853fa27d816140e7b439e3592c17e61249a1d90917453fa322d1ffe593c2ae59677114ac052c039c03abc1dd40f7a07c7212600f1287be44fb02fccb3d459f12cf9215c4b3ee8524b3ed59f303d436694b2f7581a96d3413216143dfe0b9084322afc28afc18f68bd705dd22b5853fa30f8188e07a842921678510ee12494b3459dea5b49337ca0983dfe0db40defa2a30401448ba29fd0b928fff2cda213000982098603a703be81dfe0781440f03bbd0ed889f605f9966f5187c0c4703b82149009c086e846cb836d80df00a164284a12a047bc29fd99be56066cd2965ec1de48770696881490270429fd1ffe5966074701d981f5c0fe707f901e410fc0b3a0058503ffc1f9cd9a46c6cd606853fa3ffcac0c85f002b216615187c0620062383d7d0a48597c46452322d086412494ba0162300d9286cc4365036680e300e4a026502af80bd28c0f0655232fc2e90193a0b908fff2cbd165ec1ebed97c421908afcace631ee96d2413eb29a1722122c8a7f47ff829180a4807b847afa23b8afc2a60942320339919d68ce7033b034180d140d0f0244303112c7c17250bac0a7f6cafa1cc513ec0b0ab25312be2cae22c2ac86c2c28ae8c0fca075d81e310fb88bf302e42b19c249256066c6c964f81eae8c47047715f854c128ce646772339c19de06a906bf01aa018f6934105eb81645177d525e14fe852498310a7f47ff81dd80f7807d403eb2f9bd13ed64621ffe592b439c81dd80fa807d6687181f31a876f9beb2345925a0370401420a03a2cad821cfa14fe8fff039701ce80e8807464398227d8a608542e45f9873c826d0f9daae5c2c28aeca3e6e0b9086b043592339c0cec06b403603ecb8304830f82f4c3de80f9c8586aecb549ca8d105c94645a3ffc176c0bb7030c0187018740c3b030f019440ca4074803a501da41e0c07d807f983fe9960a8c762c791572c3c9429fd09b409f62c76a2fcc3f141f89b1d5639608c1344a086452bc458302c28afa61fa2b1c407e8458553ab82b881620a036d60642c216364b06258bd515fd77fab07127100b90974013e19524c4f788d06467381a181a2e0d8e2c63831ed17ae0c5f2aef22efab38c1721191486220310031dca92e864e45eb159740b7019920b90d7f503d8b60c42e8022bf114d1620d0c440620063b9525d17ac0bda2c461628919ce068606a70361846fe134105c5a5ef56ba4855a2a5d0f3e8200232291a0c048a4244a5ce508ec0b1b047d0343908188b8b521a033a8109e08ff05bba1a581ee68cc729f71617c7a5c339919d68ce7033b034181a1e048a563c82c6c5c5c24590b908c8a463da2f5ca92e8bbe2c1e03dcdb0bc8ce6433a233ad19ce0cea033b034180d180d1f034b01af81a1e06c402452122518d488ea047d159740cc0049669f7023ec12b40f4b426a013d84edd5755b0ae8d064683a339c19d406aab08d04004244a5ce511f4084f0214834390d10d3ee0675033bc1e96869606bb834a809ec09c758bd0686068b835381b0c173949a08cda1163c88a7047da9ebab331575511fe048946832341d19ce0cea06a7036180d553e764c1288c60435033990ce88ceb4677219e119ce0cea033b033bc19e406a2035481ac01adc0d7e034601af81b1e0d0f036201aa00d6c13412c09831edb006cf9daca7091642e4232291ffe06220310031dc17ce8aba032722f58acba066445bb017002628125a122c85c84645231ed532c0bd706352125931048662033082ef80962890b0b2305c844770311cafc2a6094673233b90cf08ce70677833c80d520d7e035401ad818f6934105eb81645177c620a0b90a2bf24c9231ed1a0c8d0745eb8339c19d422b546a701aa8177c13410b2305c8421915de909b407e245f9849250d928d96436621b281b2e0d9a06e781bb81bde0702071b837981bee0dda2bbda8afcabf0d77f2bcf95e9c0f62c99244770311c728c0d064683b306918f68ce7067502d781a5c06991607a27e8177e282aaf128a7f43088558d152c0a9b0b4a21378284c29fd4f86549313de234191a0e8ce70675034b80d3406aa2bc301ec509f8578943088558d9f420a9607b9a5a51099d3a5613940f3e4607334f82e4223b8188e0c7b69d1a2f5c177c8ad614fe85242a4fae5183d8cd1e83f741e49ab9607ee43f1215780b4809ee1ea8015925b2c29fd131e576a44e322a6c0dd2947431c90c0e04c78227c138c935a09d304006ba32205c1cbc0e9b077583bdc0a420eee6b2595d6017d543b2a9e42b6a08641249076ba59dc3c42869046932339c19de0686068515d1d0be01651252583bcd9d3edba6aa66cdf6ae6c8aa7073b01d680fa2573c029081f317cde8bf3a1d907cc6b25849243f80564b0924be6f8200a1725ad828aae0557815601cee0eb607d30207c104c0af607cd21484ad9284322b6f95c401e2ccb602b6721ea91e5e86d1436923699a9748c0e03650365c1b3405f0072381c241c7455f80577aae60bfec2fcc6974d6cf448ba29fd163456ee0797a303831c89cb8471ba1c711c76845003650365c0d9c0dba06eb8385c0e120e2e0380824fd13940aef45bd0a83815fec13c44b3025a8137c2a9a122e8c8b43088558d1c6e86ca06dd0385c1c8e0580457f222f80b78093f4f6dab97853fa19c0201c8e47436501b440e040708038b15b381e2c8bf3056bb5b3d163434b441d505a41f3f04da25b0021e90f54aa481e5f56c6162d256bab61417c017e60f166af854ee9a5cac5a8290d6bdab2582fcc24933fa2ab54d64042191592814fed6a1073d01d70ad48d6a51cb7a2a6c201c8e474725a1b280d9c06ee071b8376c0c08166d04e51463c3cc417c2afc43c5d15ec09ee78e30401448bb592cad2e8887044595a64ab961cc60c080abeaa390401448ba1721acfe88df023895a0109b40bf32afc28afcace60a7f463da30f8188e0ea742920181009940abe02f4aa9f050b5572c74fc4924abf085f02ae588afcace80c7b462383c3d157c54ba0f0d05c845eb82eeaa4bc32294f86549313de219391a0e8b5e067502e2d0d54059a163d0ce64675a33b919ce0676067781aa40d8806a89f3b091646452a8ac198e4424092d0604055f152e88874a01e451304004645231ed0c60064e45af02c792698164217d5404e122e8c8b45ab02d681d0c0762024c81f79abbe8abeab15560c03ef151850b325618426d039e80eb8560642f8153d058ce561007ab2311cac4e8ce70673029fd4c12396f515f8e518153e56121ed505c8468301aa41afc0c7b45eb9525d177c49924477098250b228cee49a0a33bc354439e81e2eb5f002c2027b82c1ef1c6138ca79309c50a7f4292279886bf322d95abd57b50be00bf32af8957c0a8c485c86afc2982511940ce64675a19e158140ce7033b033c81afc06c4035b5498915f88b040c7c8c7e515aa1880188eadf60e62b5f004f70583dd4cc1005122ed5e144438222c093c16510a0a3572c0e62904f4567551faadf943b1ab961e3a0b90d49705d521ad11ad68ce7033b035f80d893a6e0800a609020628ad508ec062202452a6691a0cc2a7268335f025a785208457e173946832339c0d680d86144712d9845828ad6122ed5bc449d50ec848ba322dab708b5aa1d909174645b56c10d92d0136ad581b2816ad443a122e8c8b6ad622d5a87642afaacc5566853fc245d1916d55145ab02d5c0b580b5a074301d8809320fd643ef21578ab008bf32ac55599854fd123aac8029fd0c080aef4384b44591b2e0a9f038e44d7853fa1b25a22086ca054f838de26bc4925087808770364a1b280da807080577a15e1181c11460f1c85a42ab8b55d927b886c9436501c201c3e2d0315df0bea2885a1c251b2e0e06836f0a7f6ab402fa84e8614384c722303815364b60368d0bea0200a29fd24c885a40381238194e862c5f03650365c0d920e26038481c408a5e0b2b4415a2b2c1676a70d442d8154846b5546caa4e5535078ba1d700f308c0e19d321140113e2b1605f5955050864396f426438028200a245d14fed4f416338b1b42000882b449fa2a7c11762b362515552b078d2157817d4e0120b0817050c308cd50a86038cd9f3d0bf30b2894131a37740520802891744438222c0e628e7f473d215780c0954721c2ec6900e192b4715e504da2a8c353c2a2245944aa240e7a04f715424aa10f1c615ec550a1a3d03af813dc086e1ea815212a83cd1e873fc1612a2255210b07c245914fecb600244a12290f58879a4607014c43864852203db2c691597ef43a92d23f7a2ca25013056d353c89fbc373d2b5acd720802d07a14ff05f002c2027b8a908160f1ea80efd151c5535d2ec4976745f98b19ca9c40b0a1f8f3f06453fa2a7c201c8e4743650373c0e0409c6492b0158056d5440aa324245919148a4f029401cd81dcc07c403e413c6da98e1f020f4084f60a0da5a91916c1a7a0a4254c203c423ded17e6b16e13dc141b548c8a3212c4a1a7a92d23b5a0b928bb7960b0c0e3d69040142e4a1300098204c203c2541ea58e952a9511c86b4435b2339c19e40d06033c4a8baa5405209f494339919d686784673819d819e40d7e036201ada5a1429fd0f248a461ee70b0a02c203cdca91a4afa96cc2eaa0b908fff05d525bbc5f3c36191b148ce70679034180d12ea160a4054840b0781e610f328f3e25842af7d0be0d6de122c85c84645233990ce88ceb433c2d7c019ce0cea033b033c80d3c06b0035e035f81abc06c4035b0a23858140c7e431f22ea97d303e6e062f0a6c8313551959e40d4440f134f9f463b151100f25510214fed45647459516d13ec54440e6305212a0da39e917e653860e6354406a24814841f7ed386078fa2fcc2fa48e3a46cd0381ca03612640fd90a7f44fb1510d1e3e8520a7b30520a70d0a7f44fb12b8478fc1484a870875c6a1d94e1874fc29fd13ec0bf3a837543669c312beaa0db4f44a70c0bea1e2f056402d2056c86bf2cd08360410050b92d31d2a0da25e8098004c1026103a681dd4077603be03be8a838d41e42c3541da57f876ca96884e1a7498ef28200a1725a8148aa7055702abc1dd60f7a03e903e98a81e4e930f9d058607cd22b690e04d2cf1c0f091769fe224ec093c0e5a072f039d80e84522842c3059441cf4d01b09320e7f848bb4f9d08d8049c049d03a6c0eb4076129c303a7d0eb8d3e842c4059469f5429fd14ec09ab221e90b8a80d8499075f539f475dd4f810eac0ee703de03e18a70c51a60f1353d045a781d801dee07d129e894e183c74339919d686784673819d819e406b006bf537c826d514fa9cf94f281f7607cc29cc2136a992c29fda78284da298f94c951eb48524079b22c3a6a254e70a7668ef6078daa5450d6086b24673819d80d6806920360021b82cf0c6b20800d3b042055391a9b394eb01de653861e35538da037040042e4215c49d26be710bf10ccf012ff3c6a19148c7b42c92317c81dd4d68a6c8539a43ac0f90c3c554de5a72a0eb7077714e1878bc16202ca2538d29c82fa6474f54e18a03612641e35040042e4225ec097c0ed744370cc81f20c27b89f244ae14673233ad0cf08ce7033b033c80d6006c4035b0a23a7cf54d99a6e25320274981e3195c2b5f0162d8fc782002172112fe074c03bc2f9c42fc4333c278a03bcd0b492c461ddc4e930fb90ef603e803c6d52a286b2433b0b1c9188e07ea562d8fbb848b229fd191484da298f94c950b5005aa075f83bd8091c2951435821ac50d648d664673833a80cec0cef0673033d80d54068406b781b0019fc532f03f223eeda66c07ea5f89a2a7ca65c100e7e2705c847ff8311c96860c7e463da2f5c5f3c15c69954391d0d940dcf08000f368200298240912848a4475b39a8200344090814532042b8d302a7498eba83ac01f428a7c100108120e6e03a094a75a1da1cf21a0c069806bf012210a08851118f7530628d321cf117e60588256ba40391c8e86ca06e78400039943ded17e7400208654b2617d742c20800891647ff811b011b408db024902498124e075603b003b181d8e0ecb47678201c080c091a2976210c81d6e8bf3a1db05210487234191a0e86844685a339c19d406760679033dc1b0c0cf6033f01ac80d840b8e67cf217c01d6e8588280a05944a5a4ad420932075e822518d586e7a56b5a65c1b281b340e47071d040380b0cae2a14fe8c8a47ff94af10c300c97032603a3c0e92076803fd01ff113ed469a1ffe529642f8026fc168e5298295a02fbde4142fcc1cf40400448b34a8508820442049503a1c08cc8cfa433f233f919ce06760677836180d800d66a405075c03f103eeca34f469a080089164204024aa92143ffc0f8c8bf31ef70a7f47ff94888a450527a294623ab80f8c87c804fb5275a94323a6c0eb4076103b21463475dc2d1c65e45281293a23fce93fc29fd13ed48c21ffe0f0607f503fe99d0e1fa2149c0ee703de03e181f15463a168e0a7f47ff949250e6c0ee607bb01f081f0e07c403e323df91ef6d0aa0924a1b250d9896a443650366809ec0e37072503cad0f40900e1630a2b58a49485ae05c7a1ac10d648ce7033b033980d08338424c903d3d0a62098e0bb0189b9f8987c082002245965e452414204024a81d0e4e931cf7522b4924a1b250d9886ca06cd038dc1c9452306919a2fd80efc07f0274387e6a8d322d3c202243c61ffe078007f301fe09d203f3a1f760fbf28a7bc82872f039bc1cec074207451463439f54880168f4836122e8a7f4645a3ffc127c0a4e052b014b014b40e6e039c03abc1dce07bc07c303e281f1c849804fb5196853fa3ffca4028440039601d040e88074643a4027d8a0281cf20a433e7a1ffe51ef074701d980f0007c603eb03f980ff00fff1f138f209249286c9680d81b281fb4870294970a7f44fb146bca3ca51e045a781d080ec20fea280a0fbb873783ab80f8407c8280a0f7b99791476d1d14076407f9d1a68200a245da38e8887024f039780e940e7a42c4014842e0a1861280d8e3341cfe8b8f42af0399916b60c0e675351c4474d83c1a8d34245da362858828dd146991274165102909406c68f43afa0ed212495e7d21b2509ec06ca079f23d2d1c6ed3fa0eb807e2a34d0e8b0765146a10d9286ca071b81618be9449247dfc2fcc7dfc245d1916d14f449f029580a580a5a077381ef01f1407c9024c13c8118ec0cdb28c7346310f7c92494364a1b280ddc0796426414bc87bfa2d1e749cd5280b0c51844364a1b280e040beb282607be853fa1ef917e6517b451b82a7ca03607c1499d926482909456d082c0abf0200b459c0f50a798426481ba11b2e06f80384838b80a1085094210811e82f341d970af5516103e0a49911c148d9e06eb515082002ce1866ee08ee24c92ccd4206410051056d15046eb236781c140aca056d21578a0361f0611ee142a94801e5a122e8c8b688122d5816b40ef703e881fc41fd64da5463b0336ca206164a053fa14840fbcd10442c414489153e0524052303d6d1edcd13409d151078645215680abc0fd659bb94418188e08ee02442120408fc13410843216450c8c06a946739101830222f183ef34465249286c943651406c0e100fd642af510ba88814448a20e870946cb81ba01c0c49be0abc501b1fad06c943650373c0e10510a138d341015df05c94302017a0577c1810577c35398a00353e9d0e3f2a18ecd526080085c86871215501556055607d3817309e328c76066d81f3117e61614053fb438ca1d08a9f2875b43901f3685880b28d04c87cf2fca50b491bbea1cc2c5b1f3d50e428000f9b87ff909b821911e4a864b4364a1ba4af1463b178485f9943619e308c762c2d0b479bbf50d5463b12d10bc2525a40ffc4af15aa9a16200fd2cd5942a082a1c15160546130548b0a7ef942e119ae066c066d0336c0a820a870545815189bbe4f182578a530817e60b0e1304b501a8549377c9e3049692578a2fcca12a4daa0fd30e47472521b281b340dcf03664a3e851bcf5882002172118ec509144bf83bec1ddc921f284a81de17ce2333c0bf113c501de6bec44807239291b3406cc7d7d05880b289404c249341320b908c8a682f22fdc0bf80b9605cd83ef99f200bf307e5a16202ca2501402908100514fed06d07eba4fdd0abc0ada563393f9d15940a9f0415a4a290e388d97038481c6424ac060402f4a2c9cf5dc29fda0d08c4703d7214927f3c3ffca0c48ce64673835b81afcdffe1ffe2609199689ed5bffd41710ae33a1e5a920a7f45f594064a0108a37054f02a7c152e052405231413c9f9a1f72a03885880b28d04b82b2104fa80d940c919cc86744675b278d19ce0cea033b021a80cf40cfa0358035781a1e06c405c722e3d88324bcc680ea2d6ca05684f60acc4b0d930485c149154b8cd027b02e3d16b6126403cd23d1925148564060701c7115b48d97055f836d80dc22b16423e1b729a3d07b6a7f6ace1866ef3ffe14fe8432280922a7ca012e5be2492974f88270a7f6804912990fb88a9b080721e61181c04c8337b112224934ffa45f5940009f9e900e4723a1b281b9ecb8e0b113fa24c1217394ba00cdbd27702e3e0fb88bf3029093fb0201c4fed59c30cddc4c124992058703d5d4c0f30627e043f1e1c8e86ca06e7840003ccc594458ce33dd48072391d0d940dcf04e329e5c2714172119148ba7030c81868172e05ce26f0231d819b613774673833980a42260919969898a7d101f8414fecfb1451b81490148c0eee1cb7a3da91eaca6094673219d119d6c48d0673833a80cec069e06ad01ac01abc0d0f03620e484171ec4190a61229794f2c3bb8726ca6094290810c819cc8ceb4673819d80d600d7e036213e790be04f940f310beb5a870a7f44d59821a4b48f3fa5518c7ea7cda31989a0c17211914cb40431102ef80c60103b163d05867dbf0bea70510d7e4b12b489853fa15c49efe8a3702a702a7c161404ba07df33e1109b4f8f625d24fe21e3c8bf305a393db07e1e3f5e09740b4727bda1369f23c29fd1e3c89f6029083ef917e60b0a27b603f5d9ede92494ba7bf0f9f87a4039714c1e7208008fff02d704249171e8ab7035821ac92e808ce7033b033980d080d6f03600103117ce0c7e44270163824443ffc0a420a3a028f028fc9e304f1b27a721df09bc23f9a9e8e076a03ff03a581f6c0ed607f7cda487ff93cf80ff80746076581d980fac0fe79b494896916b0401453fa17251916c969426001304130c0eea077d03bfc0f08077243b821db113ec0bf202702373d0dd086ca06cb837d81c8e06f82791032a90a78b6ea14fe8a6654fb49691f2f0c767c4f49690ed54b0a916b160f916b0fff9bd14f141de749691f6d0fff04bd01e0192d23c2a080085c847ff8205c12f4097b025f0396c1d360ee703c023c18101c0b9a05cf816640b5c0b8f435821ac50d648d674673833a80cec0cf20343034ac0d340d47035201a981a9c0d7b06c3034e81a9606aa035d035bc0d421341029093a5c122c8c8a676ea19180c400c7b54cb031a9092c8a6e023f0512853fa32291ffe064e5f2083b5d9d7a8432275622f9c243e0a8602a00de7818fc863e43b8a311c0c5c0660052303b7d9d3cb30653cc2163814ec09ab06e7a12210d9408fa31170916464523ffc09148489563c823a8158e0be7024b231f90c7c895a02c70198015f40adf704b0c8a47ff82b1c17ce063e4331019800cc20a8f4463811887e148afa15bf27ae122d053047ff81120b25c322918fc863e4310380b853fa13e876d4120418cc14529d20872e074d4e7087ff93a1c0e8c0ecb199a0f9c49a6697a55f13ce79a742211001cb539c214fece23426d027d89c744e7d43a44e70a73da1cb2738539e10e8939c29c421ac29cec873a9ce14e7443a0ce70a739239ba738539a80e7833341f38934cd2f4a86b04290ce2182002245917e64e6226ef21104088408869c2d4ae90bd98fba80a424e4b0bd2b2c908aaa86b04358a19d819ce0cea06a781ab01ade068603520352c99be0b16057b02b7e59fc1001122c8a7f422081108110c4e4326fa8e7e82e4216b8171e86b146750352c0d740aea455b4dfe82002245908d808da046d81d580eb20760076383b3c1d6e8bf30290812210d088676035902c3858ce0b8f4924816b858b61d7a9c3605999c3d0ce7034312259d42d37791d3c85207d330400448b2110408844aba0e610a7f42e42136813ec0bf326f8137d81cfc85ae05c7a1ac10d6286b24673833a80cec0d4e035a0352c0d5406ba036004d0496860baa42e4223390a884b135f8522f5c0c4031ee14fe8466421901cc97e1e8a9f714f0cfe467783598171e85ae073f22c3858cefafa0ee807c664b48f968200a3ffc104e4b091d1d49691fdd49690ffd49691fed0cdb9a670fff07fd03a381f5c0401448ba29fd1ffe04b9051f936b09b1e8a96054d81548552c8e474392239290e4c86ca06cb836681b3c070206e381b301b7e4af142fb0118010dc09ee266f910341fb48f5f5ec7211e89b6288f308b822158569424fe0802bd8e423d020ad0ac052ee0b400b4b95e90fff025c936911df40fe764b48fef853fa3ffc9b1c855126cea1e0513ec1db21ffe4d9807c703eb81fe5365614fec96904fb0f2687ff83fe81d1c0ffb66c7a2d2de4152a124eb429fd1ffe1eb826ac83fe81d1c0f8e07d703fc81ff687904525935a0161432f81e4123ffc88d80b4b244b114c01e948f3b66b7922f50d9286cc4365036680e400e4a9ad30dcf437521b280d9c0e4707230aa5883e43ffc0b400b460a4612bc51fb4ca84554b2391d1c9486ca06cd0373c0d981249962b0a7f6582925a496120ff707db83e5c1e4ccd43451b82a7c148c052403dd21ec91f8cc46c0a04935157ddc505a912cfede131d2c9a16144d3f4bc2311b1f66522581f8c8b0e223603cfd58c21249162d930601fbc979942d749908200a29fd0b928c7605a381180972acd12426081308130c04ba05850fb1496283e71197c05f880ed889f6029092258719a0489666f914c097d288fa076f2e56c0c22077245234b048200a245d99de84700238811c809740b0a1f6292c5065f017e203ae23a7d14fe8521244b0e33499be45302345b2fa5171c856403a92169072b60b6f075522ced148c09ab053b038a958e628ba14fecce444fb027c8962817620787212e87d8a32f81304c5308290812e4991c4cde266ea2c2a2e052f7a619d2258122e8a7f4645b330d0a580a5a05850fb1496283555427b0f9c465f017e203c4a1e850912b8cd0308823e897d2b95b07b3a291813572c1299708fbf45850fb14723c8b0e02b20cbe00be038cd14d6297b853fb32a90e940b0a1f6292c5065f017e2263ba1e49719a0a4625f4ae56c7b9d328499444b14053fa3c5d1e34cc77454fbf29a58a0731853fa136897bc4c97473d239fd7e268e66454d83028cf1c29fd98ee8a9f05230149072dabf0225e62e56c3db4245d19168b5702d602d680fbc8b0a1f62898246aaa84f622e00f9c409128f4747eb22c380ac808fa0308816901676c93615fd04014645331402ec40792078b03c5d7cc2b2f80bf10ccd04c1245c002f802c3858ce38cd078d22e3d97d28b8e564d8fab90b482c5b45ad816c472b610de48072dda10cc20e474425831ed0d94082b461f0387cbb852f78989a8b07921b05c94645b30cc983a861c061d030ec0fc4856405850fb144c123e71197c117000912848a5c6681fb911f408e605c7a16900b3c8b5b220d8e268200a1725155c055907cd22c287d8a260905870f9c465f045c002452e3341f3e88e605c7a169070068b5b07032a5f02cb52fc90b5c0b0a982d0d0665aa0d079ed289ee13e441001122c85c85f3885e442fc433342589a2e3d0d6086b14ba02339c19d40686068b81a901a9c0d4b035502b7c26823896244c02ea908188bd704270109818f684884310023a8092c97bd121904b1a5efa27f81614333413048cbe02fc433341c6683229171e8b8e564d816c02f8490de4673819840d78cc2e97b92f320be03ec57c7d0b0a1f3885e442fc4333413048b3987f84180c468721a2119d40cef034101a581a552f161eac87ac42d202fcc161c15b05633924995b4a17c0161405c846452cdbd171e8b6f02d8019390cc20cc7066302dd896800baa45ed09824975a079845870b19c24922c5b0f3509c70200229fd0912a667047d01209109e04c8027712e701ed4b96f43d1229d813564b06201d33010924827191b9e86ca0723840389c5429fd19148fff07fd01d980f020f8e1f13812e816143ec5258a0f9c465f017e203c8317004c121698629801225719a391e44f503d2911f4330f45c72b26c1e7685f002d8043792f8486610673831ed968006bc0313227f84cce07b8452338e28705236781bad2c4a2fae322a091484894473023e8487a2cbe7cd894824673233ad0cf08ce7033b033c81afc06c4035b0a23a5a34339c19d40d4e035504d042c8432291a1e8689433b033c895f8ac72656523628beac18f97cdc31fa17e6fb320c452bba0c7cbe9818fd3eec0b9105c8464532ccc18f68c7e462f818c40c9c8baa42d801804177c15d2122c85c8464523ffc7d30063e42ef02f9d7d9485ec032b02cd9529040d6138cbda589b70d8646c52339c19e406b003448428cbd2c343d0d1286760679035ac58e4cafc46c53e98a5200f3b825d4af782d7389385f7a7988ad822c382fa4ca861c7514d7452f14c2a4b48ff79f62960fa4b48e978b190a7f8b07b4fc8a953300a4b48ffe853fa29d8145c84f24b0c06fca57e92a1e57dc336e57ac35ae56cc2bd895ea85201621a2c287d8b2b8695183c2e95de8cdb077783ffc95be1f8216152bb6156c2c7a1ffe4ae60fc10fff255c07468645235f92f581b021dde073c075b8ccd095be89ee0b07b512a4b48fc6835821ac919ce0676035a01b00511c18fa0800891642040102408820442255bb2ae118ec0cdb2562b2b1c95641cc20b908d6b1aee2c72858512aec39e52ae80e60ca8e467f233bc1acc0b8f439e32aed0b5d2ae6914e39ee0a412ac60b4839fa92d23a5a95180e96466d92a8909b405207ced09ee0467233e90cfc8cfe4673819d819de06b406c301b0058e48d6614470f73031f41cc10974073c654d039ed16144a91163a4a8e8200a9e742676335c092482b790adc84e2455fa6f982b8816b87e1a39fa08cc8432916f0c7695151482750b05c9425d017624b4c2c38777c36681c0e505e14fe8fff24b481d181d96078003eb03eb8941a85a12538228dc14960a47052501e410f70c8cc1ebf09ee043743dda4e70439420d493e9039021c850e448e4643650365c1b3406ce06dd037a81c4c0e47037081be00e200719038001ba81ffe07e0651e03d7d0a3c49f76524a10c82da4079044f710f75170e45aa07e7215781616e00e1ffe10bf4583129000f2089ee043710f218b55103a14fe89f320010a7f427c2d6087ff831581e768401453fa14c48cbe082b45659288094544a2e027f01330284c100509084a1b421610c4848ba29fd0a9405502511824fd0ac05552122e890604b38b3e8645a18d81954860802b01b19848ba29fd1916a980453b814f0127e8caa45b50bcfd7c7e60021bd40df604fd8519a4f0927ed160c0fff25020f20916140fce42fb3504853fa3ffc146e0a4b052501e411ebebfc20929c9aa9e41327d893eac9ee29210fff1e7749ee92d70a7f47ff927b80f208a4b0b69048f64f6428fc13dcd5b21ffe446807afa14786ad8a43f427b0391992243d2a2f42854430c30a7f47ff81f8110dc26095f6281e411f9c8a4b0585817e935ac29fd1ffe0fda45a3126d113d4054e24e6a3ffe4bed2720891a260924b5a28fdab643ffc160c49b624c087e09304a231808c80ce6433a233ad19ce0cea033b01a280d60068c068781b12452c10c892ef25ae14fe8fff24d4a28dc14960a4a03c823d7d10dc174d04f7440d87ff92600931e07904a480f20993308b0624ce83ffc161414141f9d0704470521b381b3c0e4692db0fff19bb912344c12499222340f5f8477014782454147a378c1368147e0fff03f0217d810dc09ee0ba6922d4881a356c47e723d7d160d118228264d461ffe043224be217d83f043ffc92ee079047ff910d03f043ffc147e07e047ff827b8916a356c47e722c19a8c43ffe4b64375a247d22d6207429fd1ffece8608028a7f42e4a19c4924e8aa7055702abc0e740759077583ddc1ef407d207d303ea81f5607d903ed0207c104c4933249592535161c3e6a0b908fff05eb060e853fb25201e2c8bf20525c938853fa1368926e4938451b829280f548f9a45a582b5d1c0e8d9a071d030bd917e34b40f9d44501f3505f81f3517641c350ce65c4f0ceb8583029fd1f3485f82229a136814fec92a427d0f2f858503cbd81581f3a0b9285d6048ba322d8b3a85f8246422d3c16ae0b5a032a01d041d0c076003b103bdc0f8407d103f883fac0fed24420d9c06ea5ac148d4248582c3a4854ccd0529723126a1a29fe88728b462482210c810dc48ec0f1d0401453face5491dac8ef03c7228fc13dc440d245a83cdd1eb68fca42988303831c89ea84f24238dd159e085626ab124945a5a70ca475a2d2e465429fd0f1c8a3f04f711034916a0f3747ada3f290a6248c64607121bd3d508e37438e22b380d940d9706eb8385c1bbc1af015fd0a7f451b8292c148e0a4a03c723db91eb689ee04374847853fa292e44141725175d225614fe84fa31c92609088d859d928ee8544719b086e8e4905888853040149248271909c484d62c710b0a1d753edf0e6514af4c130b0a21988dfa565f0125391510a8b8b550401456502b381056889f0af5319e0bd0b454a23c046895a0849259eec245919149253244d82e2d16e405b8024b2193911d4fd12122c8b5f0c41a9eb8200220ba441cfb15304c322d0b320b4b241e229381cdc073803ab03abc1dce07bc07c303e280f9206502437210c890e521ea105e2baa0b92c4971380227191c8c86ce0382017a056f429fd0f2c84fa05870505d0e0886ce07232700853fa292c10dc1e264e86639214fec85c03c4a292c13ec0796642f8b4250d9406c90924912451b340dca0380124682c51125c4e186f9209b40a3f04f7029fd0f2c84fa2426121190b14270c09ee0b3c40f828b46223091036219c29fd148e0a4a07b3a1ea18e6f0f7631c42d094c7201b281efe86c90585116a88b7846600f830a7f632321368900e89ea02a7013e828264830458302c286a301e661ccc07511f1c116900ea00732241423cda407c3cd8147e296f2410a1e08534ec0ec0ef1040042e43204d0aa80aaa0555815581f5e080a040781730173c0f9b6076387083cf01e650b10352c6ad90a3f076d0a5bc0f3c0f2e22e001e69161d10ae8fec8e5b03a603b981dec0efb03c1028fc8ff2167704370a69d168c3f7b1de70b0623c582c283bc410010b90c7cd42aa02aa815560556039c839d80eb0075a07bb01f401f4e0faf04050203c0b980b9e051f916b88fb68b06058503e6d6a5809ee70e10fff04f70e22181d815ff5fa1a19b019b4125342e105b1d1b0c8ce7035c860282002245914fec6ed451b82a5c148e0a4a23c8a236811b6046e024902498124e0ec607670201c080c091e03aa31e301d74c5ae03a8224391a0c8d0743422342919ce0cea033b033bc19ee069a06a381ad01aec0d8606c70346c0d320d4606a5835e80cfc06b20693051f824a60b0a04f7011a1119e8458569f22d180ebc97067f6b45ae1f1c11cc08f1287e442c401590157cf94e0800891663b5a2c188ee4844102210202c123e0734473dad4b013dc08cb467d219f96ab00ce7033b039f90d0206840477114e9a8a83f3c1f960f5744f7107bd170eb38e8e84474d23b183f3c1f960fc747aba2d199bf41721191485881a9611d550c320c3703d823f6d11dc048a54ce227b8150ec67a0b9089ee239e22e58173607ae47b7a624538a41001122c8441039a239f9168c08ee024521a110cec09ee2f914732239fb1cc473dd1cf58e623f2e13dd1cee13dd1cd68e6a0f5747b5b07bd0a820a8761e705881a9611185c50c3f3d0b10d5620b908c8a42b891c990c320c36061b81da0172e43f70f6147221fbdc71b84f7116aa0f9c1d000e8407610bb1859e08d46469952a30400448b31c3d08820734473f223b8168c048a4342227b8161441c28e1007ac43d7016b8168c17400ba6a2f3a380039fc1fae0ebe03db22c287f6e95f60f3505c842d711bc9172c0b9b07b7a2d1845ac08ee02452341919ce0ce604f7262b858502d182e9acd7a0b10133b27ef141322cf91b8108800e5a073781d081d140749039f3169016140a3f8b6f0400448b31b0908d808da046d82498124e0ec6076703ae988540a3f043702c28121c8d0643422339c0cec0d8603590494c0ea0c46d0587057d85a2a0b8f42d7075e864531ab5192c0c97032603a3c0ed00fcf6215028fc13dc086e058502c3858ce2d1507eda2d180b5c174022090b8fa34c21d000ec217630b3c028fc10dc46a314a8afd68b0041ac10d648d664673819d819de0ce60342033f82d3095f61e6d0a3f2343a1cb01d5c0764075da21b816151a320d940d97071b81c90be9cfd686a520ebe4ba0016ba2d5c17211914c42a1f1c119cd17ee05fc07e5a27b810dc0b0a05870d40d4a9a055a07eba2d18212485410543a73782e4a27b810dc465d073d9198d160c270c1a81ab4541f8e8b460ba6910341eae8bcb4e592ea807e3a4394161cb45608f409976a5d0400448b22c288c96844102210119919f48cfe4673833bc1b0c0d660929919310b5c0b46171f3f7b1cfd45c022d50fdec881a45e80f590a7f63179190913ed18fa1d3c079103c503c6e310429fd14964632231ba39681cec07428c4546342314211b22cf41d688b5a3cba0e92076822d6879e853fa39781d360ed74525827d88b5a3b6a14fec61823102292c13ec461e473783a2a2fe41e201e3d17f28c3445fc4757116b4795c1d908b5a1e72122c8a7f4645216a00b52074003a101d841e368a4b04fb1119c8b3e3f3207ad25d8c0fd49600047701478171486b043592339c0cec0ce60342098242455179d146e12be22fb228e850bc39ae8bd28401448ba28e80a3c33d6446f811c008e20ea74755311102b049b8a2df4a7234dc50a7f62e391768256e0a7f62d1917711496459f075d916b43ccc1e310b10d4ae0ae212be0585117008b5c0a7f62db91745149717427ef63c6a0802891762e42fcc920d488df0239024bc9fe43afa2cf429fd0880072c03982292c13ec45ad0e650b46199a098248b5405ae05a302e3d666832f8719b046022d5116bc7eb23334197c0e3342f2639fe7ec8d4a2086456c288da124964f5174d171f066c066d01504150e054616d5b1af82191417853fa1cc50e7c8a4b02c4291a85874438a281115b10b4044fc075b81d7014fec583451b8292c149407e103e601cf01e2e87be04f703bb81f7c0f7b07dd83d5910dc41f342a082a1de3041ef80fc407de22bd039e81e2e8bf207dd2f09dc5fc13681cf40fba43f081f301ddc0fbe07bd83eec0e7805a1051f8f09c10dcbe3614fec52d22a63159d13ec3c5e0fc40eb703df01f78292007e1078ba29fd14960fbb22ad22c181615137e0f98073c053fb155114963c5e0d89135a1ef60e7a03ae03ee91ddc0fbe1304acb89798429fd8a7e8739073b01d600eb407d003e883e9c1f5e07d803c5227da253429fd0f7c07e203ae039e80fbc0eee07df03dec1f76073c075b81f841e2e89f672df04f6592b0ac602260578826d03ef81ef607de0777114480f7c07cc073d03eec0e780eb703f0913f010dc09ee051f8f1c5529604684467a115811542d5c46738341831225a62160c07be073d01d700e780eb703e601f881f7607e1227e02c2813dc07dc451f821b9d4c41f880be913ee19ce067603580343d4c4cc6c053fc29fd636044d542d001f780f9807be03ae039e81ddc0fbe07bd83eec0e780eb703f09137514fec4e54525821b878bc2f384254982510dc448d5f6283c5d160c07dc5a65b2e49cb79136478bc1ba51b344e0a89648a3f898506045573125367310fbb225ca2c18168c07e103e601ef80eb80e7a03ef03bb81f7c0f7b039e03adc89800f17451f821b813dc058478e30a7f4525912f10864e5be89228d9a071d2e9183f082d180fbc0e7a075b9129c0e780fbe225601f300f7c0f7b19bbc48b87bd912340f980f174777148283ae44a283e601ef81ddc0f7b72df0eb707df01cf01ef6448d03df112650f980eee4c1307cc0777396f8374a1ba91b3406ce071d039194c7c1ba40e4409c656ab85c98675aa5899c3410011e2e8e7a0777027b888fc8541054382a2c24a694c216d5911cde38cce18680c08cf4234311e069d81f720b5c134a044782e3d54defde2119e8d8a4455033c80818868952d710b32c850fff0a4803c9917e63fee88ca9e6288c827af621686ea8364a1b280e409b8a1517104a885c50521697115a19168ace092b018a80c8485e946370303c6554504c0ac844340add0f1644fb0292c16960c8b456ba1c091c0e87044365036680d9c0e47071d0391937c429fd19168e37438e21b281b2e0df68879162f145d0e47037c345a900f22a49a160fd6853fa292c4de6a70c249310ad2493442f0f5105991a3d0db047ef4505d0e0886ce072326e282b0350382c52ce489fba10050abc1bfc0b3d8b2f85af8b8b8200a322d0d920e170723820ad19548aca549306ca070f8b2e848b23229530c295f05c72331d4d7416213cec19b019b405410543b50185858fce853fa172119148fff21eea18600c32061a061b030dc0ed007c907f581fe8172e07fc61f190f940ffc867103f0a2d2c87d20fdb45a3023b809148d07467501a641a8c06aa0505216450b2084c447e30b0e03cf229fd09f5005a168e1813313105f003f0a17e00ffc8b470c09863e87ff8fee885060ffa074701d980f020f8e07d703f9c1fe40ffb43f030c7d0b400b4602d083f6986c88b0602fb029fd19148c8b47ff82bd816160fce5fb890cc40c9c8cbf079db0e4d0e40872143650365c0d920dba072381c641c9e2a960655214d0189e0401448ba1721177405600304017a54f2493ff04c38266819ce093f4b05a20ad19ee0d27069581ad00958084b04e382ea908b0860c0268014e44ebc29fd1ffe438208352291c0f70bc3e05378bea161e6c38705dd22aa82e42583109a40bd605ebc370853fa2a7c0b908fff05dd018a4190c862e031c01ee1787c0a6f17d42c3cd4554960c426902f5813fe0a26434d234d91a6e8ce70675019d819f40d0e036405ee0332417d886c2c322552d0fff079db0d6d1c8c86ce03823f66853fa3ffc20d4854e054f01524152e0a4703dc30c8886820fff07e721578853438035e3f838195f508d97038c818241774062902f4aff0d15550cfd1614f0fa5f508c8b57fea18d80c800caa45dd015800c1022aa5c01a58311c0c898766ab0400448b236190d888d8a4673819d819e40cfa067581a24119e934a02342f0bc24b4391d0d9407027ecd0fff14fd860a07f840f3b607d817d814fe8fff2181a2a6c0aa22a964723a39290d940d9a037701c080d983c2307e722d2c2828b5134200a2b28850820ae14fe8fff1c50a2c280b080fce615783f6911dc17400245234191a0e86844673833a80cec0ce6067b81a181a2e0d2e067981a640d7406c6033f10ac01e9489ef217081ee1148e0b4b85970400448b30b490a80052e052f012592f7a047e153621184114e040c42620d8a441dc245919148fff15c2a5b5854560a6f7f990a1a04fd10ae11c8e8e4a439321b281b340d9e037701c800d980dbf2028819117f8a0c3e028221825518cff6081248720436501b241b743fc52028c2a6a133ba24853fa16980abc42a92150a1539a81c29fd0a92d40e19ce353a8124872143048365c1bbc13a614fe8fff1a81a2a78152e0a4703dc21005122e8fff1cd483d2970068702470321b281b2e06c906dd037181bbc0709030490a18127e88be15a51bd582da011402bd418256dc429fd8462855102a60153813e404fa213d22c383cc41e6184ee85f81e7f0f3e079d03cfd84a629fb0c1401e581e6e0f275acc8d60c74488799613381e690b4cd5620b9088ee0245234191a0eb3774673833a873520ce60693834ac1a5c0d76034c8271c13f4409942620c451149c16800f2c09164645308c815ec079945850fdc47eca8cfa467da339c19d40686069381a901b0c0d4b035d02b7c0c9cbf7a024b214e81e6e0f2744e38d40d42e0a92802ad01830a32c3cdda964245d14fe8c8b60f9a295814b40738075783ba81ef40f8b03e503e5d0ce207be42fc02c3884240f7f5a7801f05168c22d614fd81e5931c88c0e038e2365c1bbc4051139d0a7f61040ff08815a415b03e0a16985a2e8a471cad8f67853fa1680168c05a103e0ab45d148e0f6745850f0f85f508bba02b008aa97006960c470321e59130e0d9706051b1f82e4a17580b928bae048ba29fd1916c1a645ab02d5c0b580b5a074301d881df40fa6049b03fbd0ce207de42fc02c38837a0f37423002d2c0802c1c607eb223b80914b377458503f2931c88c0e071ba9d0d681e86ca020f0385c22e08aca042b0aff853fab45d148e0f6e5cad83f290abc41b74a5b18e4853fa1680168c0fd6568ba291e0d7c100527ee9bfc08b8220f8083c05964d93857882b20571c080286dc070b8389815fe8b3b442d890a853fb0641201c86710723a3c2c1f6e0e970365038dc1f8c8bea05870d54c53f618281f35a50251e7e8c0e2028859b5c015063517d405f41f8d040142e4b00298226882a02600130409840e5f03a70207808240eef60ac860a07f8438ab057b02d2c122c859920af215c48238077a447708a682e8036840245234191a0e86844673833a80cec068606a7033d80cfc049649a08da951db688ab06070af0076f43bc982a8077a42d7102c19af41680168c077a608e02c38191685640af91049d828c414946cd038e81c940c2f608e8caa86d30381c10f4505e1916ac54076f214d81db6b0f3452d904ec195486060ca30c2f848ba391d0e488e4b439321b281b2e06ce06cf01bb80e04070c0707836fc09cc941742b80226808d22b99127f0a7f43b925220148e106c0643a30bd0e4086ca0c04a181876dc29fd1db698e4438e241b11b2e0a9706ef14bc9a5cb8038200a245d81ec888702220222881fc85a01a94239e981fe0a7f5fb22a229153c046a436ca36780e3c101a1ccd058a7ec929fb0c14103e873d42c19c50cf08c0e7cc0511a648e668200a245d815e88df0239010380822075c6075a4ee5a94c1621a964a7ec30503fc22058a15c40b101651205db030c1d7c88ee0ba0012291a0c8d074673833a80d0c0d17069701a640d7406c603a8a63911c6e871c471d21b281b2e0d9a0723837781b4c3fd820288615c10f40b4b2829052e53e505a602af01d4531c8871c46cb81c400c522cbe14fe986105a58a469152e0a4707552999d66ee35581d7d3c231d774027191505c945d7c0a58583ace88d30063911c748d9a06d30381c10f4b16a811c0af6204e0f1c5813c8b4609dc879a9c50a2c283ccc161825d2382978e3040042e42103108a8099f152fa2f5962f429fd148e0c87536e06448200a245d14fe8c8b60060b1848016c01720282f2002ca20c0e0c72238dd0e388e3b43650365c0d9c06e606eb81bc81c8e072a06ef01c640e02351714fd860a080a2405b454b82a680a9005340533832a9127e8c1f02df0e7987f7289ca055f0273d0bd2889f063f820ad1594f94e0802ba5d4274a184408a0089f154a020ad7f8e0aca209f39eb0b91401949748ea202034871c46cb8393c803018281fe102c281f8e88ee0ba0012291a0c8d074673833a80d0c0d170697035380d3206aa035d01b187fb00b4b0645a16640ac813410af902b5d1954855a030303138197c8b5b163f08ee114d05d000b5c048a45c5a341919ce0686164a218900c9c97bd42dc36849c50a1680afb4169825d2101a438e238e91b2e0d9a06db01c400e3207224c3f0b0e057b3c71878583edc1dac0e9707e322c386aa629fb0c140f9ad28128b0a02c208bdc2ca2279d0945238dd0e3886ca06cb8391c1bbc3fc2079fa303868f40fde4ba0023b809148d064683a1a1119ce0cea033b033dc0d0c0d17069701a640d7406c6033f0ff60744084ea1fe28bbd0274c245914fe8c8a4645a3ffc14b6053415c2a32a9545616d6065f81259180c13630327218909a1410055f52e8820802bb15122f09872c190d8643622362919ce067606790341819d6b36a168ef9b219ac994d185d3e71199a266782e4232295a7c88ae1fd30171916e60af70327215d10cac0658030081410098c809614fe8c8a4645a2d6c0b600572057382dfc0c9c8cbf1fc6032a91c8e86ca03900fd3820d48ea6452385b790ea885401fa58289d158e17c021410a7f4627818180a680cbe4727a365c0e38072106152fd380c828c160753218b841fc85402dbd0b0e273f05b102243f0a8200224592f70049642e32229c29601ac21914864602d8029787ed6134a646b0cfb505e816c014bc16d7644b056070072c951e4f0401440d810407eb82c5b443d21b454e42369a14fe8a4b083624b0853faf9c4666833fa44f7013d80e628e67452582c380c22b31e14fe8c56052506448645217190b60064e460b8319c14de199214be252a080085c842aa02aac0ba80739073b01d601014080f02e60fcd110dc078a458726939f98257d8797429fd1496cbfa14feb84448d7827b81e5c878a4525951a8200217217d7a84da05f98fc4d0ba80739073b01d601eec07d007d383ebc1014080f02e6058501f368b0a1f61846bd62dcfb107e1e8e6f1f678f2b9f86a3a29f604fc190e843ecf1e6d05c847ff815d926962baa7e048a37029083a5d9eb417211914bef0430c818681d1e0ece05cb817380ffc8fcf4b16a2c28168e0ce70c4c233984c12ccb67ddc8e5a7d813ee342203ec0863da177831f4322919f48cfe4673833bc1b0c0d662f513ec31f668fb780e7cfb0259d4406a16143ec5197c0f9c4719a169845c7213d87da893c21d2f05a41f670589124928b0e568305a405873ec29a9d82c39aa9c91bc63f417210d68333d06a702c5882a42c2999a43979f60410c962dcb1842492e05a161c2b410924ac5b8200217213f803e501f378fab912f604be072d858580ef08ed75f20a2c2810dccc827d588fdf7cd33e481f4e05a282ec40730074f01e310f223e61599a0cbe00be00b0e13048e33427b2cc3e7cec3e8a5ebc821b9f2d4172119148c5f031881939187e2eaa717a86b446b5a1ad919ce0676067903419f3d429fd13dc086e1f3aa2c182812940a058501e651f9e3e6c1ea803d5d0914853104733e788687819e1d42c2fa830d4406a2d2cf8d67cd6b53b058702fa9aa9c341966741a127c8c1e2a0b90ab5c191529fb747d09ee1acbbe5b83a001fd01e36967807f725d8c2c2a3e5152a30730074f01e310f220f26599a3e3e98cf3e5282002245911b40ece03b52122913dcf5422ca22b5e2f42d1f610dcf5ae0e6c0ee603c423e591efc8b0a0437027b8b83c3f2d1614f8f60e7207580b0a021b813dce22210dc09ee136f09cb64f72609723d0e87076303c791fec8b477c69073603c4221b9eb6c27b9acbc21b9ee6c29fd19ae0a961e690f5e07b1c3e2a025d0f645f12c7f017c4e8bf37b4b0fff02908ffb8200a3ffc7b923d7f03fe01d181d96078003e301f581fcc07f807fdaf7947bf48b060b82861847b9a38cd03c822e391e768b6f0800226381b9e86e846eb21b281b2e0d9e06f5038980df00e0a02862142115b684fe42b082c98444620ae1ffe056e4381238191c1486ca06cb836781c4c071006eb09e600f20bdcd47ff827b816143d5007e7212250abcf7521ffe3dd11edd2f73516140fce42af015b10e048e0644f701b281b2e3d50071301c400912bc8a047d0f21deab43ffc160c0bef03c8227b9aaac3229171e90c1171d0fff04370f6ed160c3dba02b721c091c1486ca06cf0391c1bac100e13cc07909edba2fa81ffe0bef0f210fff1ed40f6b97b4a0746076581f180fac0fe67b530f1b039801e201d3c078a1ed0a60987ff81e011dae900e4723a1b281b9e9e621ffe3d9503fe01fe00f20b33407e72157815b68e0a46cf037593cc440391c8e86ca038113f99ebf83ffc168e3fee0b92aa96462b0391d1c9486ca06cd037bc0e4006f602862142909fc863802f20c8688072391d0d94070205f502c3899f42d1c3b5410c8249204ba1eb2240391c8e86ca038102fa80ac00b0e15af078844f72946999001ac10d648ce7033b01ad00d80d3f21ffe07fc03a303b2c0f0007c603eb03f980ff00790451f827b879d20c5b7a8b0c8b45bf032a90ce48e4743650e578683234291a169c384673833bc19e406b4069301b08511ce2fa122e8c8b47ff8f410552c0ffb45a38f3e9160c0584058503f391e76bd1e0286237bd0df08df2437d21b281b2e0d9a06cf036e81b8c06e60379038180dc40712056ba6854791405f0049fa32a957680ccb1df70f4a820021005122c8987041f870e04128082b4244a12291096040c420c0239c7a1ab1a4423f22a5848b2dda112b404ae04ad8232d59a48cfa46738d1e8200a391d0d940def028621429107e082b442b810b1e7cc2d1daaac2df81c8e8724472521b281b2e0d9a070f8395c1bee0e27037b0f228790e04fe576d06728200a3ffc0abc056102b503f3910568b0a042585d65168e0ffb554b231581c8e8e4a4365036681bde0720037b014297902321a19168fff0364a36590d988d9b43650365c1b3406ce06f781c081c3e070c071381b781c1c0e4a06f704038552c07fc03a303b2c0f8c0fe603fc03fed0972052105a38f2bc790e0caa42b03c8a847d0f2a018b605c94286215800bc82b6e122e8fff0219012251a0c86844673819d80d0c0d8603590316c0a1484fe4483824fd7928855e07e722c294b3c322d79140598465522d6c0b680ccb05c7a15c0160c56ee19168cb6065b85988645a199819942cfa18b40b670b310fff0fc1063809fd24641b7506904348a1a495b380ce70675019d8292e8d5b0359014b814bc0b660bde85c687cd01d700fc407de1e0d81f7114febc1f07e3219c478b6866c066d01504150e2dab058531af853fa291c14940f6a58798f56853faf0b5152e39df4523829280b420f6a47ab22c28787c2fa842f80c6cd1c8e8e4b436501b380ddc0e3706ed81e6117740c0a1155230a92c18861104c398ee8200224590d20869256ce0339c0cec1497467301a180cfc052e024b211a1119e88a70447840c9e11a1680168c05a107dd2be351c8e86ca0390017d083542c282f42319e197c1698863b0336c161417846aab0a7f42b88161877be8cd7054b02a6c0aa40671080723f191c8e8724472521c990d940d9706cd036780dc00e3706e3837381bcc06cc06df81e610802891746070efe90be0166d77c73a9907dd2ef980f4486111df9966d94ed2a4e848ba5e1072f60f564d3121725117c0b7a027a212d956940bde048384d88200a245d09d42ace42280227c776a24fe08028917453fa172575308c76066d8ec0477208a5b054d01e61181c05310533814d01eacbbb34723a1c911c948e4b439321b281b2e0d9a0367036780ddc0e3706e381b301bb60dbf080d21859127e861104e501790139e889f0415aad015a54245d19148c8b47ff832a92ffa8cbf060f838dd0d940dba070b81ca8127e85be066b2ee480f44bb935447217c80d688d6b550da339c0cec06b906c581b10180c064e42d9167a8bc22bdf845f0ab95503c1e6114fe85c946070ea9876c685f01d548ea641f74bab8471ba1c711c7686ca06cb81b380d920dc606eb81bc81c2e0dde03808edc0154c978415da01e890c22187f02f204e98200a245d14fe85c9454f0ec35556c05e40274a1140113e093f55a5082b848ba29fd0b92ac670945238dd0e3886ca06cb837180dcc0dd703790391c0e540dde03848ec11153c3b0d427501844556c04f442670ec84511c3a9904dd23ee9634a869046932339c19de068606c301b047670093f4228016d075a8596e0802891642e4a322d0958049642970525d76500caa5503a16f810bc0a2b066b22f7c26c4322919560b6703272e1c90cc40c3e18f50401448ba1ad11ad48ce70675033e80d20067c04dba261c09d2844602280227c1196893f4415a12b0109611620802891744e5013a108a0089f049fa20ad1176ad2a2f083a5016321b17848b2245d14fe8a6b02a4015240a94079846070ea9875a6128a471ba1c710d940d9706eb8391c1bbc07091d6e8272809d08450049fa12b074ca86904a4ba339c0d0c06b4024b2a2380a5c3a9935410a7f42e4a322d0c220a7b154a232a908a0296d42f404e9853fa322d0be03a9907dd2eaa475708e37438e21b281b2e0dd70370837780e120e4f1d5ca27290c220a7b154a232a908a01a1554b6a2ca99914ea682e4c17250c2c97fd430882d9c0bc80c57065f239390e5286ca03670375c0de009ca297905c94723aea88725c17251b748dbe5636a1b280d9c06ee071b8376c0c2c861104e501790a5e4168921643f1953e2079846070a93074ea869046932339c19de0ce603430342875083a881d42af8d8723a1b281c6ee95a0b42cb9a14fe8549054b8291c14940f6a47ab260a10b4205f40945238dd0d940e47182031b3853fae9591c6e86ca03648375c0de43a55454f01524152e0a47052503da91eacb9c074bb0a7f453b829e81ed487a244e50267827fa52f213943a204a5e21ad1130e0ce705dd20bc82fa101a82fa04a291c6e86ca0723b15e8c140a7ec747c0fc654ff01e6114fe8c0e1d0483da9747aba2f0308829d8154c86164533814d19bd4a239cbdc29fd0f44ba2442f80a23825148fc6471baa9300d943a2042a40299c0a68a9ea14fe854a054d0e8680f44ba2442f80a23825148fc655263a2082e4226ed1374898a54ff05c8471ba1b281bae09ca1cf594bc8308818591c6e871c43650365c0d920dba03790385c1c8e0dde0c3f813a5130e1e1a18af0fc6853fa17215f5085f014470b1b458ce128a5c5023f191c6e871c54ff0a9300d940d97037301bc81c2e0e4703950393c735207a243088e7a50a940a9a0c3f813a5130e160c5ac50a7f5cf321520c3a4245d14fe8aa64533824fd117c2aaf09e90a7f454f01524152e398d1cd4027b8715639a656368b19c511c0fc645250291c1eac8f6a4c140e6ad25148e37438e21b281b2e06f20723837786338879846070e6a908008401448ba1844556c04f44267026dd130e04c40274a1140113e093f4415a12b01096085e02062a81d1956535e72b61f720f4485365fbb05f004f70100114fe85c85cc983f1972f60f56429103da9554609bb44dd2e26509a204d206bf22ea919ce098b2ac90a7f45250291c1eac8f6a4c142fa8848b229fd0d688d6b435b2a7ec19ce0676067903d591a0c0d0f033c0148809128f6a423f0b2fc24b417211914981314fd818f918fc8c46031082ea90bdc0c5e0bfa064e826d0b52414feb936451b8292c148c052407e323da91eac8cdb0c098a7ec550e85f01ca303ee972b639550fb90b0a199a0cbe066bcb8cd19a2266782c304a290e388d97038c818100b908bba02b102ea917ae0c7b461f017a509901e620b908c470477031ed091486320633034191a0ea2b54673833a8177c0d4e0355063382c8ce4a915160521051d014781f8c922107b523d597256339c0fb90b0a71873922466d85d3422368fc6491083ee9160cbcc217d6e44e09ec079856a407a2864522c28666832f80bf10e334171c8b8f564d818f90cc2437a72020fc65c87ab5583cc41f7116143334197c0e33467a68b8f43cc213d80b5c07a247dd21844169452ea14fe8c8a463b0e3780fb88b0a199a0cbe02fc438925c668cc41171e8798427b0b26c0b5c17c242d801e8921bc8ce70330834180d78330b4244a999c13fc08fa07b5229d81356163b4264163382b8816182514b4cb071d236681b4c07984200acea9181c2d47080021140083c087b442b2b36820021ac50d64939c0ba0033a80cec336f034001a1197d415100a4217a10910b3de99788fba9c4c89ba82e42322956ae0c7e431f218c418be0baa461f819391b0c86c446c52339c0cec0cf20683033ad973c2c187148b334058738a588072c9dc80043bb9a864e2850ef085881ddd17a16a1917a118cf34fb8673819d80d600d0f0362295f82e4231f9634c18fa0b908ab602ef0b1e8bf0231194b20ccd02fc4333c07770d3fd633c341f033b0d3f078bc10010b908aa702aa02aa81556055602ea039d80eb4077603de01f400fa20fa703ea03ebc0fb0080a040781730173ce1c21816164d0c290a7f5c0983ed90ce238444336033680a820a870929a36191b148ce70679034180d12048a4244a239870b68b0622370916453fa1f310bf0384d024b2256808fc07b445a58291c282637e91a8a0f9b853fad74808e80f9e43d4a16984db4b53744fb383d886401f31706485f81c1d03e6d70783cba4f201e2a14fe84fa705505b0058502e3d2e0a319e0358212293124122614fe87cc42fc0e0781f3cb82607cda41d826760b4b6a290a7f44fbb7fe82d703ffc1614109245c7a18090d628cea0d750a7f42d30e0541f368b0a07972479009f4253e2035055e1a9d3803853fa31d819b637fd07cf241d870148bea0f990c5f0c9d07cc45870e00116140f9b42af059440b484f4e201caacc57c711e458b70be718fd361c14ff35d21bc48dee9095807cc5bea02c386fe835fa6fe305f005f9890b03c54245d14feac6d049fadf9c6fd237d345338f2e85850cbe0467c245912b4095e04af812256bfa0d0743422342d19d406760679034e81a7e06c20547adf4818fc8c470a610456488f37731f37091647ff8256812bc095f0455812256bfa0d064683a1a1119ce0cea033b035d81a7406aa069f81838151ea0fe463b8164511dc14c2122c84965bb421a191a1c86894673833a819e40cfa068301a780d600d6e06bf019f01abc0d8a0244ade790be0361d1bb201f31161c0a8f5afd0296dbcd4322918fc863e4310163687ff8d8746f1c85f003e622f9d161c360c022c0233d1614378b1f370c7e431f218c15c84d83008b0ddce122cb778024b21a191a1c8ce7067501aa40d600d571bbda4ee026c68c5f166d0b1e45c5a1881537423f849f08b720683242f859bc2459191485991ba92dd906ed0853a04ad812c00912b5fd27490916424b21a194044343a122c8a6e05378125926c60686468721a2519ce0cea0679034180d5206b006af036280912ab90163d091656368dd34092cb7190d0d09174256024fd6e40128a471ba1c711c7686ca06cb81b381c8e072a037081c046e6e8d074342233a80cec0cf6033f370e853fa1229091288e60477011f80f5287b442910dcac6e4e84501e5d0a7f4645a553916d67fba14fe89575b7ca1528183e05bc031c8cd6853fa1548201c8e47436501b806e2c8ce7033d033e9b8741a186e1a86b146b3233a819de0cf6067f01128465cdc10119684461b842a6ac683c122958f208e60b810b8b867da19f95b568cea033b034e80d08048a563c823b86bfa14c214feb6f342a90403912aeb6c21c8f0c8b4945238dd0e3886ca06cb8391c1c9e0caa46059ed78200224590b90b6c15216217c40be422b5425f010102ce886904348a1a491a4cb3a34673833a80cec0cef058501a181a2e0d4e06c3034e81a8c06b2068502ae82682048a563c8d7486bfa08ee024b2a8ac0a60525e0d941b82122c8f0a0ba008b584534361d02b20b1b46d083690024b2da751a0c8d0743422c67919ce0cea033b02c281a9c0cf6033f04d046d4a88ab03d321845b34c10010b9088cb4225210680832299a4b662293848b2122909129739563c823b812b60ce64a6122e2d19ce0b5e034e0530820021a191a1e8ce7033b034181a340ceb02452122508ec08ee2d4d091642e423229091808ea05af8cdc109148b8b46832341d0d088b7746638339c19d406760323035381af40d3f09a082a3d6ba4852e02f08c4b855fa01e848ba33980d0c0d1706a7036186bae350c4b9ca4d044e4e14094683a1a1119d40676067b01aa81a7e36230617238dd0e3886ca06cb8385c1c8e0e4f1b2421280127e8b7a045f058282002245919148496551582a3d14b6363905c5a257c275488cb46578112908342c7a08008c8a4645a2d6c16bc064e465f832a918160cbe461f0d8a1114e040c54cd28cd40ab88a4e080088cb5aed810310834a66a201c8e474365038dc2cda8c0e1e7f05846713360e454b02a6c153e05520807260fc1c94872646cd036780d980dbf09ee339d93ce8d4c53e7c2459092c868646872339c19d40d06068d01a400d04048a4244a120911dc099e2cff0b5e0310043e45c5c29fd13d4055102a6027d813e404fa025d07f006b2ed7820b908c8a4673233ad0cf08ce7033b033c81afc06c4035b0a23818fc863e4311018815a64d5a41db40f361ae9878683110baa847d84ea8091292ea54d90cfa433f2339c0cec5cee1e5cd73a11d40b5f02452a65c58fc21b86b4485711ad88d70919b60f9707f783fd80ffc35980ba68fde879b83cfd0b908af603ce0d6dd0f920b9702e70d660456a3f6e6b6885a403cb355883cd23c9d58c6af7e08008916446d01d580ec00ec6076701da90914b598066d834190ebc8ce7035a34659acf21da91d748cdb6ab50799458505d78633c17a167f52ca21e4f05a46b0b0400448b2102008120441022103a1c1d1e0e9643982336c10dc08cb467d219f919ce0676035a34759ac003cb9abb41610115c294b119f040042e4212f81dcc0ed74437059d166408b0a1aac07789ab581da81fec07fe07cb03c990f4c886e16510d5603f4c6245a864336c6ace8788443729469ab123a7910dc35581aad0eba9aac01e651614355a443703c780f2233344c130b0a03a8355582af015906a142b5e2f42319e69fb0a7f42d00d4f06a92354a1aa621545aa44d5012b70d4b2168e3e5e168e3fbe6a7e0b4707cb83fbc6a8415f61e7f0a7f427d0f3f8afb140885a383e5c1fded4b2168e3b5a168e3a5e14fe933b42a713e9853fa292818ac2d174322215319a3429fd13ee279d27b926e2462b33469a91a1590157cd49e168c3afa168c39fe14feb503456ba153899dc29fd282c95ba4381238191c0e933b43650365c1b34054c281b0abe6a0705a06a2b08be6813133b02b202af856bccea0674634891a7fa19d9a7e413e879bc446c633ccfea0e048e064703a1b281b2e0d9a281b055e02b20504c56bc9b684f8e9e3e1a1e43b2181c59b60a42cfea0a40c6b2122e8c8b5a762295814ae0a5a03e481ef90b10343e03e0a15780ac805a4099d8ad782c3017251916b4dc430e030e80fc4b4dd471d236680e4433fa4290828dc0c843ffa31c83cfa080285c95a632130009840efa078383bbd699cb40603bd216900abc05646975046842230d32476dc373d66941ba6181c09cf4c5698e48200a172569668aae055783e980fb20f9a5a5bad0181f3e85a4056ba1c096694381e08d084460e5c23038797c245d1916b49e5a398d28116ac0b5a074303fac6826b3fa42908d018146e0a3f07f7a3f5953e005a65a01279d1a3cb48783ef04a291c6e871c43650365c1bec0e47037c0d2441cf4341f1a3e348c8200a245d11be04700238b4649a0f83c5d147ec6721afc90ef0d81347e5a3fa1d90249233fa428f028dc56a61eba68e6d15668f61fc067f534560f233452523505a42b7333fa451b8148452343a5e0d2406c063590401448ba237c08e00471049d04a291c6e871c43650365c1bec0e47037c34649447242c853fa322d67f48a3702908147814740ed64753a3aa956b40caa429e031b828c428fd9fd41368686e3451451bb3fa848ba322d67f28a56052b82968161c343e03e0ad1141efeb2f8687b055e02d20159015ae8702436501b25259cd018119e88a61a068d0241efe957a0f4305c84645218640c3407c905cb81738684c342803ff22c39a15c169968bcad0424920b4b4de713774877937a853fa28dc1496052403ff21ec1302631ee14fe8fbe03e60d055146e0a46029203bb81ed4a6671ead07be03ef3401823421118681e8c0e1e6f0c2f4ac80af38234211180f2c8c0e35a7061104f3a5d84617433e919fc8ce7067783598c4f4cffc0fc2cfe614fe8671077701f3066fe17052d3133de477722c385682124919ee81de165f0134a0467acfb458b63bce122cb37702d702e3d0d608ce703430125912b408ab0487a1db911dc156353dc0edf99eb33d3899d84a291c748d9a0374842e14f2e271a161c2b410924937b820022459677ab2f809a50233d08d0888f02062229c109e049643432339c19fe0d06035802e3d0b5c04894487a147823c4ceb519f48cfe4673833bc0d0c0d8606b302e3d171ca96103ee2caf41f74a92419bf95628234211180f30b3a50fb92b470af506b44bcf8d6b82c32b0882c30303958441a4121de1a4a0f2089f31e77068606c3295f82c4a7a4831c016199adc1031109e4d361a1e06b203622986854585d341fac8a8b02a30494d59c60d86467382d281a0c1c3959b10b8f45c722dcd9bcc33ad2024a63a14fe8a46029203d994cce3d3e0a423f1a11dccde21e148ed7466da26b885a2a7a82dd13638245234190d088ce7033b036180d641253313d336843bb06864344a339c19e406b006c50494c5c7424591a0c8d074673833a80d0c0d4e035501259162ea65a171e986159cd133a0dd3128a59a6038dd0c8486ca0314180986cb906b86c32362919ce0cf203449851853fa14c4131c273a0e4087224365036681c8e0e3a571507214a16050c85c72b3a46834339c0cec068606c301ac94afc17b05d541a410d248ce7033b01a181b0c06b252cf084e09110ce64675a339c0cec06b0068781b114b3c35f90d8086c24673819d819e4068603590342c661e912e66210a7f453513ff8200224590d20869246932339c0cec0cef034301ac81a1429511987acc41091488da225d330e171d0b8f54a88336c0ed45d7a0b90863e463da62600bbc189a080085c8425f025f813ae1dba161cb1860dec06fc2c7305a60b69048f45a5cb4a6319418ac08190cfa467f2339c19de068606c32c7583e811e4877701f300e780f7b03f083ef81f760eb7025c82d2996dc1a240912b16809150432080007988673233ad19ce067603580343c0d88cada21ca2d1748352b560160c07204390a1c891c8c86ca06cb836680d9c0dba06eb838980e540daa06ef0393c0e000da703750caf9086407985959acad009ec1e8a2a321e6219f48cfe4673833bc0d0c0d8606b30161852ce1f720c2252ea08028a7f594ea296c0a8405401946ac9d80a942d7504e501e895a242e09443da33e91096042c0673855fd09c0852e32390401453fab6f4651a8a6b02a50b5d4139407a256890b82510f6adab4216014783238138208028917453fa322d154c94ba4613018445b7009ca043da13a110b4085702530548408a4ad7b195508f312af15190800241f120f6373e14fe8c8a4645a191819560cda06552c86d0b603248452d8297c14bc0f5643cc2149064a685a00bc222d181f748c560a208584d287c2db5039021c850d940d9706eb837a80e5406f816bcadd8848b22e3d0d608d664673833bc0d0c0cfe024b25629114e233e122cb2364246029fd26948cfa467f2b6ad2e0a8ce70677829ac2f0886ae06c30359814960c1f63973225048b211a1119e967618f822578092c868646872339c19d406b006af02e3d0b8c85a116ef0916467d233f95b568ce7067781a181acc0496425805c683ee22459637404684467a1118183e320b1904222380942079846070b5542f081695314d0a5e07ab2c6ec3cc4245914feb1f044af012590d0c8d0f4344a339c0cec0cf20358033ac1b1431f454cda5e11168c0a4b18f08fba8200229fd0818b1b853290400448b22a3d2984069e469fa339c0cec068603420125912b408a704872106020641001122c8a6b04af012590d0c8d0e4687a339c19d40676033d01a601abc0ceb18e5ac70d0832040c54ca216800b0cb45e0b8c8b8f42d00168416ee907c49f2250a83904100119148cae03cc211296376041805058f5694ba8a7f853fa5c150b40178445a30292c53523eea14fe84da18ce213e83cc411a12694088f2d7905c8544705aa558e4863e44dd2178953f46c5c3cc41001511c2aa304dda26e9106c5bee1a0c90ef0d090c8a58b183f192f080cdb0c308c59919ce0681034301ad01b0c288e12160c5fd1a0e86844685a33a80cec0cf206ad834fc0d6406c205c7aa59c0c7cab9e18fd04004244a122962d031760206220d862deaaa32d530400448b223ec0852049644dd22518aabc1001122c8402041b012092d5284ae5351040058ae8916951d26145363ca23a14fe8c7618ad83da9148e05995f1b24f8122b049682002245914fe8c8a4645a16645f1c8549054b829281eacb0c41879a2a1c0a5c0a5e03cc2c49119ce0ce60343036181b1c17bd024b2193908fc0cbf065521818626886b2433b01a100d24090e447581408296410320b8c8b8e45ad81680168c0fba4627832f91c9e8d97038e01c8418548641460b018b8332410010b908d06034801a600d602fa858898243911fe047e0a6b81031098809b74b70a0bc82ef0a0a820023229191688ee0475814080a000fba44dba2d2809a2040c433a233ad30c294d74675019d8090c0d3603620289d0c9c862e065f82dd8195485c646278181816b62f3c0c83040056d7a525c298430de4673834180d30069e1865a2a3d11d6125342062361d09a20cea04dba5ddd1a6c0501510d0400434d0361824a62b854547a34f91a7e8cea033b01a640d0830cb447581218081884d104dba140428941001121c88ff020621310136e8a1f140d09164645215000a820a6f0537014d80f44b05c18560125908e830af0245261450d088ce7033b036180d6410360c9d05a005a30c24c7dd410010b90868646872343d19ce0cea033b034180d200698069b033ac1a5e2fa84b6b08aa941788bda05eb81310081888ff04872140428a4245d09400474049fac1e108008c8a4645a38dd0e3886ca06cb81ca81c9e16f30655232ac5af6064e4a6b81f711b0c8ce7068301a28121c982030690c8a4645ac1a119ce0d860327232ac19548636030802dec18548cd6439521b280e405db619168d06034801a600d78090e428705b3c0a088c4a43cc232acc7341001122c8dba46dda1b281b2e0720072b0c040092c84741822236190d888ce7033b034180d30069e0675834bc121c96ed447fa62086452322d0c9c8cab5b5b0b06048b2bff10a8005410537829b80a6c07a25676238dd0e388e3a43650365c1b34072a072781c8860200496423a0bb781f748b46114d05d0026c61828024522e2d1a0c8d07434222ddd19ce0cea033b02c1c1a2e0d2e06a7036180d320d460355034fc162eb96219148c8b43432343d0d128ce7033b033c81a0c0ceb06c50999d0c9c85a005a3032ac1f748caa431b018a4320c322d5fba07a25676238dd0e3886ca06cb82c280e540e4f03ee2bb780c082dac07dd232a9168c17400477032ac59c62b854245214b81a0c8ce70bde8313817168b5b197d09164645226785f46afb117da21704170e2fce04dba1a41292e8ce70297029797ccc10010b90898a026208aa917ae0bd617dd214b814bc050204ff887dd510c8ce7069b2341819d4090e433a1834820025308151e840c434f223fcdc74b38c5972852e570b0b4604770b38c0914ab854683214b819ceb2b65b70599e0b9089bb44dd298911314b66a122c8c8a429b026785b5e89ba4297029780d208ce703430349c1a56069a06c301259138e064e423f0275d0cc028aa147e0a7f44f70bbb514d6054802a5017d05efe8dba4a1f21b2816940e3717710fba97978172117742f5a03d12bd8c1f748b4a16da841f15a2e872043650375c13942e09467d219f919ce06760693834ac0d68069205d52bce909a00bd658ab040045a308a4d22361740165105c1408d08419314d0917453fa322d14f40a7b053b024fd19548c0706270bcfc1f74af4146cb837ac0df00e4f027f032f916b604a9105d83d59168c2ce32e83071c17688c2f85a502da820f88cbe4b260721853fa322d137689ba44c3826780f308f6a44e7214f0b2242d2968bc2c185dc08e37438e238e91c76871e43650365c1b3406ce06cf01b240da00dd703790382c1c2e0dde0727836980e440701036c841f10b400b4a07dd28b580f308401448babbf05ac20b0a03ee2303830e809ca04e7213a1130e0450044f826dd127e882b42670556c12d4056608632ef744e52277c205a983208d52cef02b80bbc9130e0bba452709174d2c024fd1134181d34732edf46dd21b281c6e05f40a1f22d281f7484b9051f821b85dc02ed12fa70b062fa705f45db30c8b458501f715af6b6b60c70146a5c7c0fba425d0ba3d10dc0a3f1765a2c18168c1740174e22a1c171e85ae5c1104014645abaa12fa68e37438e238e90d940d9706cd037a80e540db6037c0393c0e440b0a03ee2bab85b580caa5509818a00c848638027f0a8090a12884711ef0a7f4645a29981954863603150642820022d182e802e9c454382e3d171c98610c4a2339c5336299408190c8a574902e3d171c8b5e0c4a24ea819ce1363434f10f082a0974a858504a283ee43d5914762e4f42d0023b810dc22d6167185d0009148d064683a1a1119ce0cea033b01a181a2e0d2e06a7036180d320d460355019f81a7e0b1703cc2b9c5160ca526122c891746452322d5ca0871c471da365c0d9c0e4f038089c9c529887dc46070b9610a5c0a5e024b2193909580cbf049fa32a9189cad26122c8a8f4b6b0a8ac45268496426202d7c9c0c40683cc441f10e448d9a071d05f4d160c086e05a3023b82e80111b05c7a2e3909148b5e05af84ba8bdec29fd169410e50836041a95a2eadb5039021c850e4486ca06cb836680dcc0dd706f5037d80e5406f8038c81c005bc80f5644fd828ec0974086e170382a995c3c86110a5d0798848b2245d191487a244e50b7380f30ae09467d2b6ad19ce052e052f01a181b0c04964327212b0197e093f42532da5964a816183ee429fd14b60a9a020021005122e8a7f4645a21b80f30ad6a0533814d00f4489ca16e7024fd1954ad864a4b8530816f60636066b230980c520bba115525831130e04c402f4a273d08188846487d0c56053fa17255ba28a9a16eb2b7600c220c2a568e2179808f414321916add45b5b09ca16e90798830306bc061543028d50c29fd154c85310f310916448ba1e895b788536029c017a818de0f6a4bc1a1461099c09070bbba24fd19ce04a029b32d800f3107a256ceadb986370a2f829b0f6a8200a20fc083c13a60ddc8dde43650365c1c8e072120f914970a6126248655218d95c5c33e919fc8ce70677836180d405246191687204390a1b281b2e0e4706ef051fc655418e15cec29bc14dcb65a0cf084d2067901ad85d5424590d2086924673819d80d0c06ae033f01ac8092c88cf42342251c5ab885c644550b77820025308292e09bb44dd213113e4c29fd1916853406552307ca5d42d9c189e90b6122e8a7f429f014f0b44c245d14fe8c8b56b52152014f60a7a0655224fd189e060627ff0917453fa322d154c8a67029a024fd2de632aa17742eaa54201006080284e244e32135892a41001122c8ce60343272896a1ad3b85e78644860701005122e858614f884a295a8e2b0153ce81140113e093f4978ab368587ab5286070161856028450044fab1682c4ab89864522e3d171c8b5e21390c8a45c7a5f245c745f385a5c04014a20841a918548720460b01b281c8e15fb44cb0b3c8415c172520d48e46436701ba885cc100527d2106a4390a39191b2e06ce02b0018a40e3206ea02f4a431c92a429fd309c985542a4029d8b444439408c02d104a208b41c617c1005083c60da4a9a87be5279238ed0d9c0dcb038092468372037f8923441a90e428d9703880172517940bcb298f2cfb43c723cdd59e892490fbd2cf75676a49240f7c95364a9a878943cb2546459d619121096552a0f7c944149e50c0e02271ad383c4a54d83088c2e9386a4d0c8004339cbe1451dd52b606b055c086b2966c8a7f82a082a1c24a694c206c32362919ce0cf2068301a24c06427dd4424245d19168b5602d603d6d18aca5fe1914a0b80465a2e2d19f68cfe4675033bc1ab606a014f68b6688360c2e8200211e108188680447da99e84cf014d965cc10010914983509130916468301a78c1c41001595a8ce7067f834180d20069e0245226dd151e8502041b0478848b21a181a5c069a024b211f828fc84fc4c140ad6d13fe26de593c8d664677833f964acb260161414aa52cf0b8f45c7216c09d541a1919ce0cfa0585157a963ca34191a0e8ce70675035381b0c0d1b035501b18590418ce058f21641156c0ab7047701319149c2459191485b805b901939092c9342447502b982c942459091484894475112a86b3296789fb0b8f86cf0dfa86b581b01632c1b250d940702217f0dba46dfa1b281b3c0e37039317d3836625d388864a23863f490b10be205f2456b06cc4ba717cc929e8daf87ff8275958ac13b20b4856c2080285c9455702abc56d414e460d4271c4ebc184457462c1b445d082e50de48de6437a21b281b2e0d9e071b81c181c36156342b8015a42c043bc913dc04ba15fc2aff858262c0b076da303857800ede42e42583d10ce086b0673219d119d686784673833a80cec0cf2033d033e80d600d7e033e01a581a1e0694036201ad80c7c89c705d522f6c2b5885ee046304ec845d082e50de48de643650365c0dac0dbb3e6b288e435b233c80cf0583e0b908c8a435a036195a64583d19148ce64675a339c0cec069e06ad01ac01afc06c4063f2aff431f4afd853fc30fc0c44064e54f0019845c5c29fd57ea84fa1db70edb46070af001dbc89eb15f1812e814feabdf42f80a239185e871c46cb83778139c853114fd8770853fa2a6c201c99db139d040042e423229480e2bc2121b8a708137689ba42680267c175486b4435b2339c19e4068a035e035f80cf00c7e420621310106c04190313232bc195c094a5437040055d885c8853fa184457460616471ba1c710d940d9703790377809e48548139d040042e42aead53b409bb44dd217881316099f444b05c8521b8a708137484d005d521ad153f6ae7e14fe8a960807259ac2794339d172c32b94f041005145e8518442f09af85bd0aff85b38f9f8645aae291954871c46058365c0e122bbe122c8c8a4327232b854c02e2e183e5da24e5e322e4f3a17ce1232036e93e742a3d2984069e469fa339c0cec06860342180c82e4232290b940c5e0327291191b0c86c446c52339c0cec0cf20683033acba1c245d14fe8548053b832f916d624fe0b908c8a43432343d0d128ce7033b033c81afc0d6b06c5018f918fc8621569b0536568b0a7f4533018a028541b0956a88cf21a1724f848c50beb4f392ac105f585f4d1c8e981455930c460327231785d54241881e429fd2a9c58360e10aad10e130a8f4a61034fd27fc999e17d6443208028917472521c991b340d9e0366036fc105688bb127f0401448ba29fd19168e37438e21b281b2e06c906dd0375c1c2e0e4706ef020ad127e89ca1590a307c195484c82b9b0401453fa322d562e8a9a02a4014d01954aa0742df1ad8826409ce8200a245d14fe86110c2c238dd0d9406c906dd01bc81056893f445d81358b8dc29fd56028a9b08072391d0d9406ee55a52ab9471ba1c710d940d970364836e81bae0e17072381ca81bbc2ad415710ab910c222ad2448ba29fd191685480533814d0127e8caa5503a16f819ac8b3a0b0509ca026409cf8200aab7013942a5a44e7a22ecb1c41005122e8a7f422f022f81056893f44c7aa4d853fa2a68099013a60d940d97038e2ac388072aae11c9689ca43670ddb872521c991b340d9e0366036fd55d4391c201caae61c6e871e4365036780d920dba036c85f393d8c2fac617c29fd1536677608028917445f01178127e882b42281bd38200a245d14fe8c8b4533814d0127e8caa5503a16f85428085e2ecd0c8a43482349919ce0cef06c301b0418fc863e4318018c80c9c8c3f45db0a7f55198c8b848ba29fd19168a7a053d824fd1b748dbf4365036781c6e07260b22061682e42322918fc863e4623018840c600632487704d0175505ee175506280a130df343670e36848ba322d1b740e47153a2a80c49fc322d1c8e072a0655231b917c458a43584245954d0322a122c8686068b812c424b416e016e4436a122e8a7f42a4014c819ac85be127f04ae16ef04004673034ac0818899f09d90917453fa38dd0e3886ca06cb836e81bae0dde049fa272814ce13a2486ea70a14ce13a61bbc8d97038e29ec860f858286070113815e487084384a38590d940d9706cf036e81bae0dae037886121518434180d2009ba54d689bb862d81824099817a619be066e19550a5b09d30a7f4227014c409d09a3208d5091644ad82578096029eb17170400448b2322912b6049644a30239c1716840c4663812005bbc24590d688d6b4673819d80d3c0d0f20cd05be28850c0b031402dac65f421fd103421fa122e8c8b45bf025580cbc16da113e099a10950c8b46e30391c096c85be195529ec438e2365c0df082ee0e0286ce071da9ec835a235ad0d6c8ce7033b033c81a0c0d0f033c180c85af894a94f78dba8364a1b281c6ea7b20cb22a3e0be84a2a122c8c8a42e002d7c16bc155e092d0c8a432722d9914de052e151f091646452193916cc866202520a8f848b232290d20869143492349919ce0cea033b033bc1b0c0d5b069f81ac80d820c7e431f230fc0c9c8661033102e2d151e84a416cd0916464521a410d248d265176a339c0cec0cef1181a1ab81a7e06c10323031f948aa0caf065702a3d171684b016ef28be08010b6f171d0cea067b044a82c329238aab0b8e8b4221a410d248ce7033b01a181b0c06b2529b04fa0f3d0cea06838489938a848a94b98400823b012290b2290881a0f0b5f047505908200233e81a0c08cf44278489938686448673233ad19ce0676035801b10171ea961171d0b8f45c722459191485b805b911258871188b832222cb90e428d970e2105c94645a17f817fc17d249e18afe8607014c4d57433e81a0c0468420c048a853fa13e83ce4302c16d615ea122c84684467a22393e542459191492532f110d6b4bc8a19d8afe42459214e322a24a60b8f4929844a45c74245919cc8ceb4673819d80d600d0f05c7a2e390b625002122c8c8a42d4016a45c54494c317e2e3e19f4956632a91166171d044802d88576848b2322912560a4e0527814a00a52052a073783aac1d5c0ee607bb01f081f0e07c407c781f2012360490032401928511e8a3f053faa44952320f9643388a2414914267c08a808cf4aaa89d685a50510494543ded0b10133b148da1680168c15b90f81267e1232a915866d8a239151e94b10d690b4b083e2521d179429fd0b90a8b9146403e590ce2267e07bda162051d228fa4673219e119ce0cf2034801a780d6c09ba4547a2ea909a007a044f928d594488a364137689ba547921ad119ce069e51ad040042e422ea9134c0f2b42062303809880abe4fa10a7f54722339c19cc289051b70a7f434801a602d9e0f2b47a7a13e8181c0b4b4e5928d304dda1a490cec0d3f0547a9b6816969cb608008a7f44c50262c1e9e840c4795a14c410960c0e0f2418e4866d82a3d0d3c8d3f4673819d80d68069203600a234b54c122509148429041b040c820c840c82d00a24414fe8b4702d082d181f2c8f7b43e0219c4515a05884d010a7f42e42291c14940f6647a7a998c4c4886904348a339c19d4069a035a035ec0d320d7a144b2172813140634050321218513c172117548c4a02690a214282429fd09f43cae51043dfa28ea17220b90a2ce42f10c7e85a5041b020d4a2f50e4126690b9104860a2526f3538613dc8585028fc0b32287942d003ded14fe8f2b427d15f6853fa17211ef6a840141fa2ee850b8884b1409233e919ce0d2b034d01ad0175485f105ed02f5817ae0f9644eb828981696267e03d023d9913e4063813918c878200217215096040c4447811a119f4867e4673819d80d0206b4034201a481754960c441b114e82e4219d10cf08cea0679034d80d6c0baa45ed02f5c144c809219ae5a925040282d02342223c5072884b5025040042e42103119cc86784673833c80d2006b604dd22ea909a480920b908cfa433f2339c0cec0681035a01a100d240baa44dd21348134c602a0800a802140a0103110962812433f219d80d2409ba4214010a4a3d4262c111e586a14fe84684467a3cad088c08a6022a013e80f408611058727e58200233e80d2008cf421409ba82002172119cc867446772339c19d40cef067d033fc1a0c0690034c01aa40d0406a802342233d137489bb4b6784d04111e042802f102f184fcc85ae163d0478229d0401453fa322d2f9815634415a38dd0e3886ca06cb8382c1c2e0e4706ef015c00b028c0a04cd062f509d285be2cb51eb41e9f22f713d221b651b3c071e25150456092d099f08191686217b0b4b07ef23c280ffc5d2a122c8ce64675a339c0cec0d060687a7ae8200212290912847625b90e3a46cd01ba53d7c35b90d708ce70677a2d18200a9ea848bc49253cc41229091288fe047504968c240235d11ac88b6022e04358415c1005122e984809358235d11aca2fa127f24640d93128a471d236680dd204ca138d0401455f026584df22b6a29121006177405e944c3a0bc8200224594e6ea78613bca2368124c0ec60767270f848b229fd09280e870747839f91d2c92534525036190e688ce704771833848b229fd1914a770429483b981f0e0f8f13410f96853fa9db11e148a4b4e310a7f42e429d7d172c0b9b07fb23f5d148e0a4b052503dbd1e3ca7520f5d0a7f42e429d05148e0a4b052509c4d4e9a8b9702e703f6d0f2287b04477060a00914a62b4a578d068a610494d1b0c8d8a4673833c81a0c0689133385ce43d6438e91b349ce20ffc14c20929a36191b148ce70679034180d1294ce1c0e50524e5a0fde47cb03a580ed40f0a03ff03fd8ba5430b9205e30be4e0e9c92185e8e3a46cd01c893714632c206416b8161417b81715271d439021c890d940d9a0723838e8878c19114e1a8e3743650391c83e43bec0f0414972d0916e70a0918284c570f4e47b901ed911dc125349d1848a937d05c982e4a1b2545e286ca039010558527039b80eac0ee707c501f242e941f060b92864453722381d1b340e3a05e50c2f8218082b8617230bd0c888c87432e105782e4a9b850d940e47137421c891c8c8d9a0367038e80e0842da0c8890641372252d861741725179c2b7a0c5419120b928702039002b79179c191219168c6e20ef0a7f47ff82c684d6807fc03a303b2c0f0007c603eb01fe01ff692534a61016981b0c8d8a4673833c81a0c0689130489b051494180c1ebf0fff0914a603016140f5f47e7231580abc0644472321b380e084f4e2da44faa4d208739073b01d600eb40f7607d383ebc1f6c925342d3036191b148ce70679034180d12269303c5221b8122c8a7f534ca291c149407b4531607a989f52510423c88c2f4585018107cdc29fd2da40a4b27d50916453fa32294c9c8529039b03aac1dcc0f8707c783e590b4c265313402292c4cfc1e222882101a1e570a7f42e42291c14940f6647a7a998c4cce8d064683a342919ce0cea067781a680d680699069305b3c4c488baa45eb82f6851341001091484894475983482e4233990ce886784673833a819e40690034c034d80d6c16cf05d52134813748bd7144d0a7f421904fa91496086e0f1105c8530d217481d0e0e8a076301d901f1407f105cb02e6c1fec85a6131f094f820341e72122c8a7f421905b481e3ca54d4523829281ede87ae4c14098ad19cc8ceb4673819d81a0c0d0f12c8848a87ff8989117cc8d6e435c2339c19de608e080089ba44dda1344098810320c52064142b0051310b382b5e0800891653082236811b60ece0929a361919ce0d06091125e54219098141d2c0f0a03ff05308080088664bcd06c9436510bd82d3097ed0e820ef707f58530827d48a7f4525852083c7497e54a7c950214fe9353439c03abc1dce07c90a61094f84bdc8a4b0a41078992f60583c3c4c30bd4bd086ca0364a4f282e4a373c85cc21a820641005122e8a7f52e02237c08e4093a039603a6c0ed0092f076b2494d298405a606c32362919ce0cf2068301a244b9a8a4a0c060ea78645a2df828820c2f483521c851b2e0710071704a280c520b2e465d8b6e82e4232294ac28ba7030c81868186e0e8f03a483fac172e05ce03ff216984b3e8d064683a339c19d40ce6034301a680d3225a60a20840683cf429fd148e0a4a07b921ec1144e96af0a090a7f52c701225091493ea4525829280f2287b052b98245914fe8a4707b92122508e8047e092d12374200224590912848a52b9895e119cc8ce7033d033e81a3420bc441b095980f608474024b22568245288cb458518c1853fa60300f608a4a0a20a565820023ffc0d0c8d0f4673819d80d200d6e105e233ac17cc08360b7a040c84ff04c6853fa60300f608a4a49e709174929a525c29840d8646c52339c19e40cfa067f834180d1225454220024ec093c0e5e074ba16984a96144112a4106a853fa2928301839aa0e4086ca072390348200224594a768441022108cb8617a3028399438e91b340e07217f0a7f5287294d51dee0fef452524c8929383c2808008916453fa60300912848a43d9214880f7488ff023f06100206429fd148e0a4b0525016982d0824b40886010010802a51342af04cec37f8082b420b0103130180489447f8f4e8c060122509148f5745851106848b29345091824e40200a93d41f2e0f0a08860169049f28e3a46cd0381c49ec855e0dfe060300914882b420b0478927b8c2f847f0489830205024baf41698288210e5083521c810e448e464365036680d9c0e4706e501c000e0810bf49ee0491881a43bdc1fde85a60a20830bd20d48720472321b280d9c06c90382018101f9490bf525e22e182d7898c6119f0916424b2128049728ef707f7a1698288224c7185f180c1eb7106a4390239190d9406ce036481c100c080fca486f042fd2492078e458517339244092bd0b4c24b14a20a4b28c0607a889249384880d07968a208560883543e5c1e1424aa0617a302879fc245d14fe8c8b471ba1c711c7686ca06cb81b381b740dea072381be01c9e0701049fa32a949248a9a0baf26030281287b2460598ef853fa6030091487b244730299818b40aa64285229dc27f491c548f60f0a1237238dd1c7486ca06cd01b240dd2124904e321329238417250b4c14410b69030bd20d48e46436701c1017962b7a2d0891b630181eca17ae2eaa183e30ba080089164244a122911ce04a102062213c465c391d0d940e3725150400448b235f90d848ce70679033980d0c0d0b024b21229091288e725b905c8464521a411a4c8ce7067781ad01b0c06c10327231f90c7c8c3f03188baa82c219568645219391b0c8ce7035e035f80c4c31fa0b4c41aa109620ae1c3e94850b3d0baa4327235ad0cec1b120b9086b0516406b2835804ea85c5c2459191484b0029d052905c5c302c65f410010b908c8a51c98901d174c0619061b03a3c1d9c0b9702e70626145da0d7e46bfa1b01137689ba4673833a80cec0ce60343033d81a3606aa033f034fc0d642332519a82d7c0b5c040c4225010a0465c1001122c85c851f82205811b408de040388f991afe86c14675033bc1a360d460355034981376a3e702c8a1641178c05ae15750400448b28f9108820442040308f990d808676455106222e390c7e4311235882e428de047b68ce70348035f81374863e42f723278645233980d0c0d4e035a03618475e23d1063f28e54bea410010b908d7f436021b0519d406760677833d80d54067e035903498171689bb44dd28edc081889a6021408c4c1754862205e3016493182232e08008c8a441b01070163e8592458ba188082841001122c85c8464522d7c16bc04964327214e8472a8d7f436021b0519d406760677834e81a7e0d260547a26ed1374853044c501310459e2eaa0c7c8c5e464f0c8a43c105a110d20869143492349919ce0cea033b033bc1b0c0d3a069f81ac80d82063e463f21880188e8cee122c8b5f05af06250092c9227429d20fe8200224590b908c8a42aa015581f5e080a02e608d611afc8d7f436021b0519ce0cea033b033bc0d0c0d86068d81aa81a7e0d2604dda1319188e0591458f225180a040b5e462b0c8a431f231f90c400c4711a301318137686904348a1a4919ce0cea033b036181a740d3f0359233b8645234691a36868e4673833a80cec0d86069f01ac41a76064e433101984151e8b8b45af85308200220d8083816460800891645c5a1641163c88370263223bc0a04049642580a8f848b2172119148c7e5188a18880c400c4705af82ea90d688d6b4673819d80d38069e068781b10b72c12592dc4193a0b5c22bf02e4232290c7c8c7e431101880175486b446b5a339c0cec06b00362043005c5c32290d208d264673833bc1b0c06c103272317831f4113008b220ae183e335a1b7490b445e506ca0723912385850b8f85f5128a8364a1b281c6e0bea185f05c843482349919ce0cef035a01b0431302eaa080085c8468301a402ff6a2b90244a122913768baa4214820d80d6c840c4679067883482349919ce0cef067301a181a145ce6134c10320b908f8707c78506d0d3c8d3f4673819d80d680692036002ea9456c26ea0c440c7e46bf21b0919ce0cf2067301a190a6417211afc17fb42f7063e82e428a8d19ce0d0606bf0626017548d6b435b219d819e48a9e0b908fff2de3067e11970d0f033c17398d8f04968f9fa0df82e4233980d0c06b40b9ca2ea91a169898467906c283572357919ce0cea0683019d01a1c5ce60b90a0bc4673833980d0c06b40b9ca2ea91a149a182c190a7f466b819c4152c0a9f02a8815480ce00cde0fe0089e50b92870843650391c175c403a44a285c942f20172533b40bae02e4a40391c8e86ca036d037bc41740bc70a19040042e4225ec097c0ee6077b03bec0f040f0a4779a13710d20869246932339c0cec0cef0359034280d82048a463f223a80c400b1b0bde8b8b879f224a8200a162015962227056d2215c59fc1005201c8e474392239291c96872643650365c1b3406ce06cf01b681bde0702071581c581c6e0dc706f30389c1c7e06cc037b038781bb60dbf1072813900b18082b505d0212c2ab8059944450c2b457da0ea820625e8c63f4121059dc1005122ea1f6074f03c780f220f1a478ba1e200e600f1b07932162043ea0c2b507522b69182c08570bb882bd8342e0afb0f1303c39167e8bba049fa18b80c7484a0050d087f9130e21bc461f050c908d0847d277021f74673834184202122a4242245a0acc87d20b107d2a080085c850ee225f81cb6074c077303bb91dec0ef34b422162015b486904693230ad2ee20ce70677830580edc8d0a10b8223a824548665130e050c4284230f809fc8bba050d03cac1e7e879c10e701e781e6c870608008916440b0236811bc080703af212291a0e8cea06a301aa815741646437a0c2b507522bed0de416203cc41001122c89174615a83a9182c0af60b36815f809081f92425b02cfd19ce093f431701a041af604a0063da7ef11afe86c24675033c80d000d0b0244a12290904883604ad87e7808f08b5e41fd0401448ba172119148af602c30685c2cda0c2b50752305815f60bba10b5217400ba20bfa064d0326c1d0e0ec6064703ef91fec8fd743d222b693c4c0857049fa2cfd0940063a450d085c119ce0d060fc92122509148b1b41f509164343034ac092c8538045589da82002857d0e6c0eab07bb03e3c0f808f964e1c0825030ea122a0b908c8a50a5a2e980c320c97074783b381fb687fe4c4c27e813f2486c2433b0339c19e40d0f06730342cb9cc2459122e85c8509a03f191f6c076a07f703a580f4ca0bc4f130339c127e8686069581ad00940049645d5214e0115604d013b70401448ba83c115b49e26042b824fd167e84a00317018e9143409164645284890b5004910647a08e8797211883430419507f482392754053805c5a40e907f484380c407ef2080089164e1c01225091488db1086a84383f7886200f350b5e0f3509164645283e942028ce70340836181b1c04824327212b812b619921ab41f92458d8b668645236181b1c06640c9d09164fde28239123e04ae05c5a1ac52e800cea06bd062685bf01f30169c1c38059da23e8244c245d16fc0aef4579212a82db41005122e85c9446f811c43e5c676a185e8e37438e238e90d940d9706cd01b241b740dea070b81c381c4c0e4706db01be01c9e0e07056d22b5d08640af60200a245d0b929eb80f9687cc40802858c0415a492410960856415d0cea1a2d0fff2df1062a0a151eb7122f061113cd06b246b3219d819de0692067f026dd2c1808cb445589aa848ba322d0b320b4b0f6d27b5816b60caa465582dac197408f7049fa14290a1884ac05bd013f9130e0582450d02ee80c221fc0079fa336d047433990cf08ce7067901a400d6c786a0800891650248820908140816046d03b181d9c0e9e424525488e1c424591914a0241032a339c0d0206ae0241012250d088d0a4685a19d819de0cf20359034980d840b8b4f10862600b52152205bba19241e5c04004206270e039841001122c8c8a468301a400d3c06b0035e035f83f2484894245278841716989803132120911d405a903412548819d4141b0687035a8092c840907439e2082002201c0808080a101e2339c1a0c06bc06bf07e4909149898023b0626848b232290d0206ae035a012080912868446852342d0cec0cef067901ac81a4c06c205c5a62600b520b774a91019242d521e1a2c182eaa19cc86744673833a81a0c068230150401420702078082c20130617a1c711b2e0709057b07cb5006429fd153e100e4723a1b280e100af63fdb0401453fa322d3fda0c2f471ba1c711c748e3b43650365c1b3406ce06f50391c0df00e2e070381c0413360ada420f020f82cb685084286213f93b2e8cba0aa7214f06554100514fe8cd7033884039282c0e474392239290d940d9706cd037bc0e040716071b8389c0d9806f6070f02b691856966d02c60266c08641249020f020f8182c050c4b2da2bc90974050842cc82ee8187c1d9745ad82bec09fc84a0050d07ef9147e05211e4d1fbc07851f8c82002245919149f92467381a040d0c06ae06bd87e810cec0d3f035902e2d0b521f9e0a9102ddd28360661063da1b0919e40d0b0244a236c0904880b092d068403601f90848b21721095c0b760244a342d19e406c20c4c031ed18fc8bd718d50d0606bf0122518f688fa03170b3f848b23ed80ed40fde47f703a581f2c07fe07fb01e992e80152205c7a2e2d3ec684610fb7a339c1a0c06a2035481225157404ae058f21259162e8d0f433b0d4f8200224590b908ce60343034ac0d68040c424b22ea9134e04b013b70400448b27d5409128d0643422339c0cec0ce60343019f808188496445788cb848b212b8092c868646872339c19d40cfa03410232d08a8120a08029f3f48072391d1c9486ca06cd037bc0d980acb0f9a082b8200a30bd1c6e871c43650365c0d9206f80f9a02b28415c612046b41005122e85c9446f811c40a108bcf0a150401448ba29fd146e0a9e054f815240a4405240525030bd282c0e37438e238e90d940d9706cd01b241b560dba06e301b981bae06f2070b838981c7c0e4706cf81c241c5c07190727836981c0e04e40f73211b008e00472039603a6c1d5c075a03b0810380822092f075f23b5909720cdb02b202b690864087a4ba007bc00af484693db505c94645a2df816b605b645c5a327816de0b3f45d5863a8200a7b5515960ada442b07b69122e8c8b4f1307b58127e8b6b19550c8b4f6b032a90c5832fa183e7af60802882b4f5e228380a0c1ecd444f0765cf5dc245d0b928c8b4b2da21293b2e8cba09ee024b819548c1f05d58136009e408bf02b2016f02c14266c2f4c10050af4841e250105d80b9308f744a7812a4b2dc100514fe85c9427d014c43d5084c0026103be81dfe07840e6589ce848ba322d3b081d940f50a2d5816b46cfe080285c94f20079e5155e0558075b01f68103e1cb84f368113808a01d410f40a1b281c8e100e0c7221c711c748d9706cd036d80e120e2e06d30381c3b400ada443d223dcea5429fd16fc0708038b038dc15de98e4433805b68200a245d3cd688df023881da4081c1e6d0e71a7209089c05643a830def4e6486f88200a29fd0b928c8b4f24063910ce20a9f0a0b06cd50c30061c030f03c180fb00ff307ff2776c3ca88def4ee921b28113e58d608029e4c4284a265c105688f74364a1b2836d417251916861c030f050a8200a38dd0e3886ca06cb81b241bbc188510570401453fa1044104c081a0f0ca2a78153e05490c72238dd0e388e3a43650365c1b340dba06e30375c0de40dde0703878a108a071b2122e893f4200a2b2815b48857042b103c8b3b96848f0d03a781e348788039803c6cb9cc27b8b54c29fd3b9618e44615a19c4152c0552033807828201c8e47436501c0815941b8d15af05c94645a18600c38061e078301f601fe607ee47ff216883bb604ba0efc21c293bbc0d9a06f9050a8200a245d16fc1de246f7a1be11be486ca06cb836681b740dc60703038bc127e85b60577a2b2811760afb056d2215c25b41425131c079242901dd48385236681b6e23de08a01dd20284a26380a420792425c827b810dc773e1bde9c5b43650dd782852142511cc09873881091742e4a322d1c6e871c471d238ed0d940d9706cd01b380d920dba06eb837a81c2e0e4706db037780df0070907170381c0e021dac430e018780a1488f74228012a42bd41005201c1d9b456502b6910ac09174d7806ab90b04845004b3893f8645a2df815e48aef42281d95853fa2a9936d60aca36c50c8b45bf032e82db4172519168b7e05ff02ffc194c0c9f0be921c711b2e0dde0384838b809d08aef422805b68200a245d0b928c8b458d075a10bb405fe05ff02ffc194c0eca0be9238dd0e3886ca06cb81b241b740e1706ef013a1113e04500415a24fd159408bb0b01040142e4a7365089c089f022806d183a708aaf02ac01f68104c1d410eac21c093658381e15b48ad74ea4a1b281c8e100e0c7221c711c748d9706cd01be00e120da63a8d098e0a1906d106f781c2010f48aef44c702c9c0b28143214fe8a9f0292063911c748d9a06d30381c10f42b6a14fe9d31454f863910e388d97038c9b19853fa172519169cf8430c0187018740c3b030f01da41e0c07d807f9812e83a24867107ff22d1c0a421d134365037bc0a14850944730261c131c079244f7021b8e2041b24e254100531c89933071ba1c711c74879243650365c1b3409ee051f821b80d9206f8070381c881056850a4284a190837f888e604c383ff90b407102080289174e71238dd0e3886ca06cb81b241b740dd7070b837780df01ce70415a24fd382e6d2e08028917446f811c40998142231c88c2b48072391d1c9686ca036701bb81bb66bc2122e8a7f4645a733d16ac076207d301fd831a08a9f38651cb80e62a1da4355486ee46ef21b281b2e0e47038e1b288200a29fd39261cb1454f863911c6e871c43650365c0d920dde0c46082b8200a17250ab007da0d15259a52b5a1c2208029ca60274a265c105686c9436621b281b340e3706ed1bda8200a1725191686ee46ef2377d0d940d9706cd01b241c8e071c06f9020ad31c8847a04cb840390c381432080288260e3f87208366a18e4438e24d641c6e86ca0364836e81bae0e1707238403838226fa214fe8a9f0d5698e4853fa17251916861c030f071a1153e05490c72238dd0e388e3a43650365c1b340dd70379037781c0e04e84565027292ccc2b6a38ac1c5843650375c38b6050a4ded237790de28d9706cf038181c2c71321be49bda46cd0ddf86f78713828541c711c748d9706cd01be00e120e070e26050a838101c2037f885940af50401448ba227c08a0082b4e1f824fd1b7486ca03811bfd8e1c048a82d202b2c120c1bfc42cf2521438142398245434191a148ce7067781ad01a4c5aa614fe9b460dfca154831c897cc071ba1c711c7486ca06cb836681b740dd7070b8391c1bbc0e070e0a81eb135548401448ba227c08a0082b449fa259812ce704e0abc1c0038231af0056505828200a245d191684e84274a634513948b6702da032a9127e861102df025980b048aca04cd082b8200a227c105685a40200a4fdd10b42b5e08029bd203d62157837c618e44be6038dd1c7486ca06cd0391c1c0e1be8444f820ad0b48563a191698d14d3502d9c65544924800440391c8e8e4a4365036680ddc0702036601690decc68702744100527ee8ad7442d020ad113e099a09d31b8d0ddd21578366a04014645a63912f980e37438e238e90d940d9706cd0391c1c9e0e070c7784fdd15ae8caa442d069a9113e20ae08028a7f4d9a863911c6e871c471d238ed0d940d9706cd01b381b740dd706f50391c1b6c06e106ef01be01c5c0e4f070381c04154c9b9c4dac26dad157e083e15bd09174dcb824fd36e488f236e30a7f42e4a322d0a7c0a7a065522728197c8bcf139d0ce728a11b4b0d9a829fd31c897cc071ba1c711c748e3b43650365c1b3406ce06dd0375c1bd40e170723836d81bbc06f80384838b81c0e0701055322af8db4c11404abc322d11ee84500274a69a8141e52ae369e08f736b112804200a15a036c49b4f0dac220f847bc1005122e965b444f811401056893f4d78022ec12d6160a122e8a7f4645a2df8369e093f42db229dc1974583a1916845005b5869a86554245d14fe8c8b4d9a86a30c724245d19168b5605ad03f591eb6855e0577a1c210e128e1643650365c1b3c0dd7038e01bc4d96c40391c8e8e4b436501b380ddc0e3706ed86bc0615c1b281b340e47071d04038c724598c3854245d19168a5a03e0a1ea11efe855e363b0dde139d10121ad71aa146efa36680e3404cc062d85e9853fa6b5d146e0a9e054f81524152e17840caa81ef814fe85c8473d01f301ef6073c07dd83adc0fc20eee07df03e681dde0fbf03f101f781f74875c07ab21f710a480f17425d021b813dc1ab64200a245d35de322e0c226a8a160c0c2f4be6038dd0e3886ca06cb836e81b8c0e1707238393c31de0caa460f86ab9113e04500415a24fd0b7c08bb025b2217c2c146850347007be073d1ad18274262b4617c29fd1dde075c03ee23038359485311ead0fbf0d50225b82f0805c843e603dec0e780fbb075b81f841ddc0fbe078ba3ee91eac852004f7021b8355217050d57a17c80be20baa435a2617c6b5c47dcc2dc30a90e388d9706ef01330274c2c18185e871c46cb81c6409980c5b294509ca026609ce85a38245d14fe8c8b47bd81cf01f760eb7078ba1f880fbc0fba47ab2148013dc04ba0437069f1160c0c2f471ba1c711c7686ca06cb81b381b740e47072781c0431de0aa64655214f834d48450127f170502342111834d41a6d4473012291a0c86844673819d80d0c06b20c5f845982e24322d34c61a65195516620d1fa365c0dd80dde30890c5a02661a4f8cac8e47849fa23ccd0ac10050b928aae02ac01f39181c044e02c496698200a245d08b8096b02352235915fe8897042d18438286229fd1bde86f846f921b281b2e0d9a06eb837fc0e380ddf0553230a9139c84f013950a7f4645a37fc0e380aa643348c2a84e504e6853fa2a6c0ce00cde07df86554d18c22e84e54686c0f7c07dc4645a3bbc0fc407de344d040142e4a2ab80ab02bca19548e474725a1b280d9c06ee071b8376c343209ce4b3689ca848ba24eccf1c13307ab433bc69341618183c30ae08a0594e14fe99960cdb22a6c1f7e07dc4607068211ef40fa603ed0680c3d5468040f588fd603e081fb8131c19bd201d0401448ba322d33cc852c052d01ce01d5e07a844c7027390ddc8dde46efa1b281b2e0d9a036481b480dd00df20800213810a1097ce0216011e843dc678c323819da339f0401448ba221c1114049e03a5013a1201c907b0ddd0401448ba237c08e2093a03b483a9d201c85084723a1b286f7c10050b928c8b4cdda18700c3c07b14284a1be11be498ed06cb836680da406e806ef813813332271a1c8e86ca336f19b743650391c0fbc403a333e10060b928c8b4cd822fec181c198c1f8f19aa0cd5866301f8e87c13343198c1f3f0a7f42e4a322d0bfc0bff07af230a90a62098e328d19330cb58fba83688373c0ddc04e044e32615c09d2842c044f887b8200a29fd0b9284c00260813081de48770427023038ca64245d1916997f452b029680e700eaf07bd01ea11efe898e0607065284e74100514fe995e0cb02303832d6881f041301ea90a62098e0caba1c711c748d9706cd037781b4c06e90c2b99478200a245d14fe995c446f811c4126e093a0753a14c4131c65060f9c0ebb32b907e8460719338caa8647032361f720d940e3702c30c2f8caa08cf860707dc867d233f919ce0cef03430359824a02e3a285438de0a6219450dd119090c7ea1b28377421ec4e341c7126b2273a16ce0c5a0b3294298284237bd0df08df243650365c1b340dd7072381c701bbe072804e72595c4e5429fd0b928c8b430e018780e9407b14298826380a128def437c237c90d940d9706cd0375c0dd0071c06ef81381139c96461395098e1ead0f564200a245d14fe85310c8486419110e04100274a37791b2e06d2037401c70138c8c2f42c4887b844f811e831e413a6080298fd436501b441b9e06ee02702271930ae6272080286c90415a158818b605e9438ca365c0dd004e0421609c686efa36681be45ee616ce50a61394273a1bde86f843650365c0d9206e80be709c6865523028b21c30380b1030be19168e37471d238ed0d940d9a03670391c0e440dcb03808321d248c416a122c84684233213d8c2e416200abc0c0e2b2505c84645230d858bc223824b41001091498c6020c0466848b21229091288e704ad0496848b21284225419f80d6443a614fe98b6436501bb81c6e04e9454d8c2a848ba29fd1b740e47049fa403814ce0c2a4274a4d6438e41001122c848a4244a6030109e5a3e122c8b8f45c72251c21d0844a43432339c33d42e3d31282e3a085821ee1b9e06ee0b2304e082e4232290c32061a18f70b5f05af17bd8b1491068673233ad19ce06760687922984cb84e9853fa37a81bec051a451b214884fdc265c113e13a611fc125a0b90861807f98baa8200a245d113e04500415a24fd08bc096702c1210c027a411d82064245d14fe8c8b45532598814f40caa449fa2dac189c32fa14fe8e37438e21b281b2e0dea037c0133018b65a3619cc8ceb4673819d81a1e614612be1162243a114b4ac68b8e85f58c2b822703038274c245d14fe8dba0b29184e868301ac02fc62e3e080286c906eb81bc8105684e4296b0917453fa25d812ee24fe139413a20802882b48b6843e84738496853fa1b590db086ca03670391c0e026056151e84a20915083f09cd08e7047f840c8683048a8200a245d14fe841e044d010f9127e842c053d0402855341a411a4c8ce70677833980d0c0d0a30190a76145f052e02d8811244a54245d14fe846a445b824fd14ce0aa644ef84e688070aa6836506d686bf21b0919ce0cf2067301a181a16048a4b57848982410489853fa322d1c8e072a0807032a9183e05bc029e0cd6853fa14c811e614321916900e2b1904004683034680d20048a426e220d8263410011b0c86c446c52339c0cec0cf20683034680d200ceb034481229091284dc441b05abc263444b85c7435f92f8e1b02191485ae05c7a1ac10d648ce7033b036180d80063e463f231780c40193a201c40d20b928c8b45fd817f8615c10050874521a0d9286ca071b901a82d8109c833f04688673819d80d640b8f45c7216c40b605ef619148fff03300c1b848b232290d0c0d86214b0c5b0a19091642342233d0890095f092d0c8a435a235ad19ce0676035801b10bd44339c0cec0d86035902e3d171c85b020a10b8f48700b8e86732339c6bf4339919d68ce7033b033e80d600d0f21d50bca0b9307b243d485e480f588cdb025c974282d70b8f829087b2848b232290d688d6b4673819d80d600d0f036202e3d171c85b102d810a585a38fc6853fa291c2ef8906a44fda1c810d9437aa14fe8a470517a41a92df837da1ffe069006b7026dd1374898a17cd165908030401441f010802cc4172519168bca060384168320c16f066b42c283ee433590a2c13621b341c5216141f9216141e322c6838de0b928bcb2e170cdb02a303e580ffc0ff62b2904004b82811a1111e040c4673233ad19ce0676068791f98366254a880741504150e05460929a53081b0c8d8a4673833c81a0c06892e7305ae05c7a1ac10d648ce7033b033980d0c0684020022459091484894475011d8b55c5c890cd80cda02a082a1c1516125346c32362919ce0cf2067d034180d1204684b4081120b5e42e3d0d60971a4a132339c114e562a188e131a14f413d2122c86b046b32359d19ce0cef067901a1819fc06a1023421120092c8788451f941b8b80238e91b340e072e030b472d4916df0b910cfe4ab1033bca73c2d6c4abc2c389e9c558d201c8c270ad90e47836507208268840c851f81478787c1a401adc160c05f309bb821489ba85bd818409eec2ea917cc86b446738d6e8297011d0151e890e4503214384fd4341d19d41a66092c864e4298014e8547c1778143e282a2d222aee0a0896cb0b67831290b6005c6457b8574823a158084c505b3d136e8a1b13f50a7f4525848f4924c172113140a0742ef09bb82e422aed178c05e1140f040042e4232290aa80aab07d383ebc1f3685744327242386a541001122c8c8a4327253081b0c8d8a42062339c19e40cfa0344858dc467c1001122c88eb023a0103111f6125a0b909626137704004206210a4b3fc3aac1eec141b434f234fd0d408ce7033b033bc19cc0684067f0122924781226168e3a5a2b1a122a09c084f244c704e485e302ef84ddc1199094211e2142e850c429104fe85a38f26849fa13f811e6142a0d940e4721e3040042e4212f8b3a41001100e452e0b9089ba44dba2efc263420f8415c188414bc196a13dc3c6e13dc3b5e119e88aa2b8b040042e4225ec136e3b5e15de8af242da0451830881618615c37991b2e1c922b222bca0d941b26105686112b7d072842cc23668388c29fd0c200a7b061522a991c7686ce0e0305860af505341955042c042b04f18645a181018548610280705b412af0a7a127f070243650391c201c4cee28501c721b2e393e0c042bba1ffe0fe743c722fcc3ef430a913bc273a0c0c32aa0c2030aa0d9286cc4365036681c6e0e4a0807144f86f5037d813f628ba131e20ae114e125a0c60193a0d9220ae0d941bca2c60138213e404fa1e4f06ca1b9f0dcf43650df687ff835b81afc0be718f50ce70d0d064e45bb04b18b0616178a57960f853fa3ffc1e4e8f3a079da3cf81e6e079604f902fa8ad8411a1295a26ee1b34379e0be42eaa168e3c2a168e3fba168e3eda191686444643a18a082d44f98200413f8285429a865f457f82e4417211ffe086e0467a19f90cec069206b7826ed136e8bda17cd0b460fd50b461f3d09bb45ed09b783621253853fa292c138c90644a1686ea8587015902b608c0a2bd70c1f0617238dd0d940e0b070b815c0addc100514fe85c94645a5730185e8e37438e238e90d940d9706cd01b241bae0e0b070b8391c1bbc0e0702b802b5d0840082b442b01601183e06110655227280bd00534139d0a7f433884039282c8e47436501c089cec1001122c84684467a223c08900456202b0401442b010b027a416f057f450590abc4f4e14fe86710807250591c8e855e036501c089e9c505d26a68702483d900e864522e3d171c91290ad2a2dd821aa5662122c8c8a424b216c809480947032722339198c0cc7022c2275d136c530a122c848c04af8112846742a2c222a494e0af48c2f4384a365c38e42b2c56bc4ff8359432a9183e185a08008ce606c30103124a6088f05c7a4fd8234443c520f61c820890252a122c8c8a434303618214a55de08d088cf44479471848b232290d0c0d17068f0349c1a560d86024b2271c0c9c88ab0258a521113b4847e030604d4867383618929c339820641844a27433f927a20cef06b30b8e8258a14e8327427b83c34245d14fe84b2025a0aa685c7a421c349440dc695c245d14fe954e02cc212a012962a9a122e8a7f44a70255855342459191495290a8da293c0a500529029503e3c0c90106a472321b380dd409c6485c2261c099c09ae026b03d990f408a3a05dd0132813ae8f4f4695a339c0d3006bc06250a0786cd0e4a8a8d041a91c8c86ce0375042e109ac04f61e4f0c8b43340333859f4245d165e9443165715174835239190d9c530e0b92906a439021c850e448e4643650365c1b3406ce06dd01bf81c8e0db6038801c001c7406ea04e3242e1135c04d60314813280bcc05e80617a2c18183e14c703cf03cd80ea0073203ce03b681e5c09174645a1e5819548cab0a668166116d4093f4256053983ca435985c7c3ca908008916428e0535c0818886a0a6c011a119f494a14673814b80d0c125a111e1e66122c8c8a4675a19d81a1e06c4024b219390a5c0a6f29850917453fa23d9125c04a804a59089848ba322d16ac05ac165706ea20010ce64675a339c0cec069e03621491860709ce85658adb8314830280c889487185512bf1c75040144f3a10b8279413444dbc339c34f4103119ce339a09f4399a0cfc86760d250cbe19550d8649fa2339c111e0cfa0a3888cf832724238358415882f4c322919f48cfe4673833bc1b0c06a009298193914de2a3e0d2086924673819d81b0c0d3f09298a8f87ff852300f2085f81e2f0fff05f9017e83f0426b892a418e03b9451d0391421bc415c1b287134349c1a56513608008434021b040c8a3e0a7f84cf014d8289418180a6813a210dc0489489788cf85c7216e8a39c17c8a15c366871d42e3d21e42e3a0800891644558115008188ce64675a339c0cec0cfa068785144234410010b908cfa467da19f919ce0cea033b033980d4806b406a581a4808188adf05d52223c13160aeb45dd89bb82240496834d0a2a86050c2a85870c2e84e389d6848ba15801814062902f4a2cad165e899a0266012a447b431ac66b438e91b34072220d50dba46dfa1b281b3c07200393107c8200a157827ee8e0646cb836a80e12071002bc21659084211460d9c391a1b2e1be20be22eaa0d941caa18b432fa1b2e0e4f197d040043582359919ce0cef0673033f8119c88cf44478219c2064245919148a4f02940a8f8587135185a382d187ef42af856f41c090e0886ca03670391c1c8c41f21c8e0e4f071d140785a382c283f4c2d1c79fc322d0c080614460f832a918ae0b67197d05ba092d0b6a197d06760d090987136f072146cb815809b742c382b742c3885fc1620931c33f919de359a08008d8643622339c0cec0cfa06758233908d0845427cb10bf438221b381c8c41aa10ce086b08190c8a4645a2dbc16e6064e4655832a90c6c335a08028876021c082b89e581e310abc05a409e904cec0ac82b5e278a29fe19f4867e4673819d80d0c0684225d0a7f42d703c690b48056409e2213e83c344ba49cec4d5071bc39781cec0e8a03a48148427380b8f49dc039fd161c4ea2122c8c8a45af02d7c2754049649b1a1a190cc20ce70683035f809148b1b18f7091649d38c8a82d2139f825702dd80912864e48470d068384a365c0e384a2a25d2056402b00ad78200224590d6086b246b32339c0cec0cef067301a180d080cfe0244a1229095c0496447381284911c29fd27001373474501d9026f83c7a0b929349267d0e3a20350aba163f0a7f43a481da00f2289f60587129287ff835bc0d804dd21ffe0d6e06bf02f9c31e429fd26c21350474fa27d89b641c401c5c430e161c10bd43650391c20688e3a46cd01d450dd24002122c933d19150401448ba29fd0888088b0398a27d89ac41ba11b2e377a161c0564085ea2bfd0d94385e161c12e902b2056e895e84af8161c4ce20894119a106e2aea0bc0180a089011a21c0e8e0a46cd036781c740dd6217512a11c750a5f0cb5040042e42155858bc169085fc2d7816be436a1c0e8d9a071d128a848b22bd82524078a076b84ba425d80b8f435821ac50d648ce70675019d819cc06860352035381b0c0d4606a581aa80d8c068403600125915be04a0098982c5c0ac80ada42b7215680b480f1a44750b1f8200232290b70064e46558297c26068620032b030fc1e3492f003c6243510aec841a15770917453fa322d0cb486000617a38dd0d940dba072381ca8127e8caa429f0307c19ac862e02908c7b845d882b8200210050abc12e115b512cb4971a339c68341c091c0e86ca06cd0391c1c7440d225b612d70f190aca0415a10580a4204894240040c82d703c690ac805a40add040142b202b690abc0abf078d220ad16be084b02908406508ec122a122c8686024b22d7c0b620f1a43c621578250e8564071d22b691b34381e256e29fe122c8a7f45b9012b816ec12b5427d027d83c34322925120b8f435821ac519ce0cea06a7036180d54064e465582c382524078a058b81590250e8e3a495023668374c322d1c6e8e3a4365036681c160e1707238381c19549262456d218800ab42c7a217a86ca0723840d11c748d9a03748381c937c1810617c2c3824fe0c2f42e4a43c51c8e86ca05e581c080ac82b6a19148e37471d21b281b340e0b070b8391c0dd20e070934019391b0c8ce7068301484244c1725138c925602f40ada853fa25dc1136235e19168cab05af04988655416900abc2b7a183e125e078d2169083ac1005217089c6492b02b690b0484240217082b8200a2b28132c20ae1914866c066d064e867d233f919ce0cef06c30359822522e3e08028877021c882b848ba29fd19168b7e052b0295c0930049a025e0aa682d310e58200211a1119e84180427840c8200a29fd0e920768078381f640ffc879147eda292c10ee043902d304394415c33e81a0c443a0b908c8a45cd8173832741031109e119a1e2e8bf21f8d0ed745f98eee820021721147e09ee08fb847e519ce0ce6090421a111a1486760677819f81a4c08cf4234226e913768428020c91e58200224590b90848a4244a452d095c067e424b219d811ce069204dd212f80852103219f40d062297040042e421a191a1e8ce7033b033e81a0c069006758233d08d0848a4244a26e91376842a041d012f8206410010b908fff0553817500e720e7603ac01d680eec07bc03e883e9c0fa807d647d781f601014080f02e6012e4223611af48dd02e3d171c900f03c5244cd0d0c8d0e4673833a80cf40cfa0683034680d20069e033e01a081abc461e0d6086b246b32339c0cec0cef034301a1019fc100f08a5878a8200a29fd23360b8e435821ac91acc8ce7033b033bc0d0c0684067f0452c0f1487cc44fb021dc08721149229f07cc48b4a1a191a1c8ce70675019e819f40d06068d01a400d3c06b0033e01a081abc0b8f48c381e29087245ae122c8a3f04f701229091288cf423422518095c117b45b9843782254116122f090e008950c8a45bba1209198e099e0547a26dd0a04131a0802882b443d21b250d941b460802913614ff116603c5210e48af444cc171e86b246b3219d819de0684067f114b8200a29fd22740b8f4359235990cec0cef0342033f82292114b03c5227d810ee10f81057090f4245228e8241428fc13dc443a08028a7f4338840391f6c8e4a42908366809148489436604419105689ee043b878a8200a29fd2266078a44fb021dc224420ae147e09ee0897243a120de1a12122c848a4244a2518095c125a122c8c8a42dd02dcc092c85b20c9d0b0f206906c9436621b281b340e37072504038878c32290cd80cda0545815180c9c8d8646c52339c19e40cfa068301a2409149106091306c9436621b281b340e3707251034848b2233d08d0895a02508496848b232290d0c0d86024b2193916be0620211b108b163d06c9436621b281b340e37072510f185b990de8587103486638a8f8673819d80d0c067e035902e3d171c89164467a4390234441b8364c257c128e125a0d940720190f0b7202dc02459191485b102d8012590c9c868946790d8a844b093f82d8064e848b232290d6086b14673833a80d0c0d8606a5812590c9c85b20ae90b0e0f990401485c210c00ac02b6e19168b7e20d30cae0330864e82b00ade86738d5682e4a373c1c6e0c2f42f309c6853fa27d827142b79179630be0d9438de0d9286cc4365036680e400e4a20c906c9436621b281b3407200725107c85af82d78092c8b760c9d091644b7812e024b432290d4c0d8602be22dcc327416b821248b8f4358a33a80d5406ba058f21880301416b8171e8574481c06b186738d86858f22e3d0d548cea0d630a7e154d0cea0d5506760d650c8a42c8a1aa50d548ce70675036181afe064e43180c7b883d0c8b83650e4783222321d0c6c0c4e195504fa1e5d056402de02b5d15fc855e0ae10468433b067e836501c808354418c645c1c642f4c18a432241659165e8cba16dd0a8f429c0496882c8c8b871ba38e90d940d9a072381c880c888c874627818d86554321d20ac0cce19550c4e0c890bca0c890c8a46ab03618166c85b80c9d0abe15b50917453fa322d183e061106552302c185e8e37471da1b280d9c0dba037f01c04127e8a7e05350aa685bd04b685af064e867386b085650ada86750d4b86738cfa82d90b8f85b904968617a30b919168c07060f8caa860f8302c6554100520428d9a0366040690e3c8d9e036c8235911ae845a044b882b848ba36bc0dbc08d6446ba22dc113424fe181430be0800891643c503c6c081884964675a19d8687c2d3c0fe0403a17e61f3214fe8c8b466f019c06554245d14fe8c8b4533814d00a90093f4655222dc0c2013d20990271a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21359 25454 == neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21359 25454 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = true) (b114 : f 114 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 97, 152, 207, 215, 229] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b76 b103 b107 b114

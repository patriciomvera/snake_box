import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46730922074117))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 30238650327047) (leaf 47830836371463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161703) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 95509714816837451367415836)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681115943859833552900))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933703852101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 128107668906183) (.fork (leaf 128107668906181) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 113813212455051) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 121509793849541) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085556937) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 64327135158341)) (.fork (leaf 64327403610181) (.fork (leaf 64327672045637) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415303))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 123709622509721))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773452495) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440295481)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833435)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4473319))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 12550832180) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39998783592) (leaf 40133034092)))) (.fork (.fork (leaf 5620291) (.fork (leaf 5702319) (leaf 5784135))) (.fork (leaf 47518786119) (.fork (leaf 48189956681) (leaf 48324190793))))) (.fork (.fork (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 49800766029))) (.fork (leaf 6079197) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 52619682389) (leaf 6431319))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff2a90967cd86700fc607e381f911f940fcb072b0395c0e940e9603b203b281e740f3b07af81ec00fb007d9b39b07fe07ff167a4b3c289ea073d83abc0f280f3b6cd487a283ff03ff80e900762079b83d6c0fb2d9a91f7707fe07ff03ffcaa4259cb07e303f1c0fc88fca07e5839581cae074a074b01d901d940f3a07af81ec00fb00f7b5d8407e6acd7966f8b38a8fff075bb66feccdc1ff81ffe55b22c3d23dfd160d666eaa4292faaa42085b2cdab66a1b37024beb36f552149c525691450c46887ff81ef80e840eb7079583d3a232c1ff80ea00ed607a381ed80fd8c468ab65599b442d96680b182874803b103cdc1eb711a2177e074c03b303cf80f6511960ffc599743b3156c87e7c1ff8aa42598e424d038b80e6c0eaf03ad01d8ac47c14390ffc55b22c3d23f5c1cbc0e5f03a703a780ed207a103d101ed01ed40fba07dd83f38b184592542b090cc4a2fc0f8f6898816910ffc218710ce9590cb2ce89d604f3813c81de6878943c82836067f6d76b917707fe2ca50316d0e10870943852385d0d5c0d5f03588359c1ab606c006eb0376c0df0070c06c501c400dec0d7f142b965341f56d5d215770ef383ff03bcd41b15a02093207fe0779a8360b280594145cb01868ac243eaeb26c2dba0a1c85a443ff02dbc0b58d937461b81e4113aea49a0ffd64a20ffc06f846f9a1ab80d620dea037f01c201c3e06c2070d831791774d92607d5b2bcc7cf556e61fbc14390ffc2f77278d95758b1f0d13103ff014f809e80c5e462da2e5816dc8b7b05bf03bcd09321676435881ac00d7c06e11eec963dc11cc87fe07d5a3e7990a80f8f4b80a37a90d5c06c0037401c3018fc8c9a032605b5421100482453d0f9242b0413d2c7ac18604ea14cc20a1c87fe062f2316d86680b9605b722dec16fc0ef34268812642cec86b1035801af00d7c3dd903ff03e79080288e66c6625c051bd486ae036001ba00e180c7e464d01930193604704238a5b5486ac045c4241210247c9243f60ffc0f8f63943215016340fab695b218600b2c432a8ed70c0eb13307fe2c5d81d380ed007a103da4468856590bf4b14258a42c56162c4b15c89ea073d81e522344227c0e7c074088d12f772aeb58a98523839fc1e4f11a2aa4225692c4f03a981e9711a21c540e3e0390c468873581d601d6d11a23b2231200b3b21ac40e0d55be0ffc0ffe2a909623109340e2e039b03abc0eb4076443b423b69159755361ffc587a6c3f356c81f8c0fca072b0395c0e940e96076503ce81e760f5fb0d507fe07eb81ed01f9d61d60ffc0ffe2a9083f69ab641f9a0ffc0ffe2c3401f911cac0e5703a503a581d940f3a079d81ec00fb0ec220a1c87fe2ad9039781cbe074e074f01da40f4207a207b503ee80a7c576942e9031380b7c0c56289881ff81de6d78a05b722e280b9405cc05cb812640a1c87fe2c0b21a691a74a19d032c832f81f1e8cee032f145f82e02967646f521ac40d5c0da606d5036b80e0c06c0037401c30b05889da04eb81e250f208c1b252f2285863f410010ffc096e425b224fcb0388c1b03c4a26ac128c04084256025580f208f07428489cf84733297918fc86115a3984f48857c16910ffc05ac47cf210010a1c87fe052b15f101f1ed17e0b80b3c6c2cec8dea435881ab80d6006be06df01bb01bbc06c0037401c30159e3e3207d5a2bdcafb08cee4677a33cd0cb20cb6065f019601a76068c0543a29a8081084140252014c016f48bca2bf1a27680f128c1bafbd07fe2bef231fc183656c20f1308e651c5a31f968e60c9f0b6a84828473214390ffc576b03c4a306c47168c7e45050d1cc0c90050c050b012091e0e879044830275c5d4884aa731d050e43ff01588430e5643242a02a19aed60fab453381e25af4489d703c821198af5e08de46bda1ab81bac0ddb425d08e6445b026e809d286d646d7a357c1ace06c106eb8377c09048acf8e550400423923ffc5324896e432e0128809480cca0334019c008109871032c232e9113c8659065d810f10d24069104838242c159c2b7a0b4887fe037c237c91be686fa57bba1ab81abe06b10359145f80dfc06ee070d837681f1e8bba50ce9590c17140b9702d635dac0f128c1b07cf22b3c18fcc8541ee70fab828722769516c14390b4887fe2b5515c250ac2517e07c7a476909a2218710ce88360ac86575344eb0279c09e4096e425b21e253f041e420ffc56a8428e15cccae7286f846f9a1ab80d620708070d818b9ae8a560b1f57050e42d221ff8186e061803c8231f913ae0c1b04b7212d93f041e260ffc0b6e47cf321501f56d61eae53050e42d221ff816de060e02d621e2513b404b644ab918e8200a23990b488b8a030d016b10c5c8a56038421c251c2e8a8643570357c1ace053106ad837581bb60d8a06bf82b3c8e54476b4577a2bcd09048426046b02cec104e8418122f55d617bb93c6c2cec86b1035801af80dc256ff2a90a8b582872134409e80401447321ff8ad50862e6b10814641f3c8fab457b921501f1e970146f521ab80d8006c6037401c30adb88c1a02e10170018fc8b2e0bc605b540904be4904932158110ae45ba0800850e42d221ff8aa420b6e4b1e82e28186c238b43c8231fc183609d703c4adabc30e217222b61016b10d348d3a432c832f819dc065e484f0400428721ff81ffe0a5604a3825b919dc8cef4679a1964196c0cbe032c034181a760d3f034602de9150e8bce4535027d8700c1022147c0520028721ff81de684d103ff014f8160c561407d5b59a818bc87084384a1c291c2ed5d643570357c0d620d6702b0945f81ab606c006eb0376c0df0070c06c501c400dec0d7f07c7aa15c430e219d106c15a010c3455cd16dd08e642d221ff81f3c8acf23b5b1ca809048b1a02d0a2cac18fc85042adc8323d16dc855005c50245d0b5888d6052b399c8473214390b4887fe06071587850ae560a07c7a1588433a20d82b20818b90e10870a435701ac41bac0ddb037c01c300dec0acf239501209163405a14595831f918340c1b05b721e25171409da02d62251c12dc8cee4cdb495f8239214390ffc0c3703c82275c5324865c0334019c030e2134c490b82279089c8658465d211100cb20cbb023d233b80d24069104838242c67f6896e456702568602e0ade1f3d55d617bb9575031741b010d848d87435701ac41ace070806f983878aba018baac248499ac1d07fe062f35759a2fd58320ffc560a07c7b21507cf545f811ccd5d62363859d92e02af77278d818b90d620dea46f5a37bd0d6006be06df01ab81abe0d67036001b181b2e06e80386036281b7455e505b7258f4185e0b9e110e831f9148c858c06438d1ce530c2399183405c205c30170018fc8c9a03260326c148c96d502412f924788cc1df097307085466070aa99826172ae841ff815ee3e7a0c3406181cb00b6e8200a31790e108709438521ab81abe06b10360036fc1bac0ddb038601c400dec0acf2adc831f90c300b2b7ba908e642c6017b00b428c8f42cb0141024141439aa6c55ad4268839bea9ec3ffcaa42559045df81788178c0c7a063d839680e5c074c074d83cf80f6407e907bf23f591de48acb2acb02c18a1e055941f1d05201f55a857aac883ea9a54343be90a81f3aab168e6b03ac03ad81d8f33c2ab0c8c7703a803d1c0f6d33c21ffe558007bd01d081e560f4e99e15521056595508aad0889f0715039ec1cfe074807532bddc3b2231200b3b21ac40e0c070a0b2b2147813ce26bd51342868c16b4a642aa42555e4523838fc0e42074003ca03d6c0f6255250f7155212aad03d2c0fc533c2aaa4554b44f5038f80e7c0f27079b81e7aa92c21980e28071e039001ca47c062f7793a54cf047af14af51bd48dee435701ac80df00e0a93a555212a9fa2c183f15548449c554ee0ee407709cfb552112a11548499e08b060f710fff2a90816100e50072a074781d241d8c079c03d701f681f6c0fbe03de21f8515960b0617bb8764453b8852093ab0c5f47ff01880aa288c6e074781d841eb407d86234014390eec84d18943040042d221ff81ffc0fff2a61a203c09340936049b838ac1c5c0e6a039b03ab81d5e075a075ba1d880ec88ecb03b301da10ed40ed6040302d38195e0acb2a738bddc7c0642fd0ae6a143920840754426882778134e54ea457d875eaa5b83ae90ac5536e15ec547f075d2158885fa050e6a6fa13443aa41439a9b889de0ea9075447ff825ad175c0cee4677a19e119e48cf3432c832d80cb80cbb065f033780d500d0f06a701a3030e213e20313281491514860814b705a4462fa1ff81ffc54a942d502efc0c6c0e9707db83f39a93a3f1aa95ca8576886a1b010c7005f6059701ab881bcfc8a8d8e39ed0b80b2701477437aa0b488c5f43ff03ff8a9388b57063503a7c1f7e07e907eba3f2988d1473208e48c5f43ff03ff81ffe53ba44f5027ac13dc0e3b071f039e80e7c0758079303c9c1e568f37079d23cf80f428f47065782b2c5142547c04d38a77115ed51fa15ed30fa134e3dcd7f8705d229dd814f8a7e4cc3e079721588080288e6428721dc109a209de102b219700cd00cfe04d39509d1c0c8e074382238290d5c0d5f035881ac81ab606c003630371c0df0070c036f037381bfe0dee142b82a6c17ae541c2a2222df886b605544553231f908720b1a059d0226d09048440050d0af1828d2249a0a1c85a445b722e28a8500c7e56e101e690a642b6902a221a250d188659065f0196019d6069a0679816b112dc84b658098ba8c411c04b043132145890bc1631eedd50550df08df3435701ac40dcc06fe06e50386c1536106842f70172863f00bbb43be22df817dd486e0a1c85a445eb82ff90bdc05ca18fc02db90ef88b6f05bf02fb8a80253f9421c822790a2c0aff03cd214c9f2bc1b991b9e86ae035901c300e220c7e4503c93c8555a15510b180a9b463f2372d0d641c3a0a1caf771f0181dc109a209de04d394f5d124e051a051d0a15d0d8086c146c3a1ab81abe0d67070f838981c3c53be063f2748c1e5c856216429068a88c83cb90ac42056432e033f81a360d1f146a041a10bdc05ca05b722df863f0077c657da1c310d5c0dea05a334cc00b20079a42990aae82f5124f09e382ffa15f61e62080085a443ff03ff81ffe532d45238149014940e3f0390839f80e800eb603ca03d391eb60f5f43d901ed10f6c08070202016980b500caf056594e3515ec2569028722bfc0f548f5769ca94e5113bc1dca86181dca150e8689468ba1964197606a806a7452982872bddc9e363e0312b481dc909a209de024c859d98d8e06b1035801ad80d7c0dc6219902eb8a6c40f57699834d2d1bd4851e028c028dc09e206ae189da3c5d1b2e070c038914d0c18be8a87618a21a250c281d21032c831f90d5084c218be8afa0543b4d088628868943452345d0d188c27032c832d819760cbe0354033a81a9c0cf309f1031bd12dc86264304894ba998237a90d5c06c0038611dad2b9aca7098c30afb0f550a874344a34590d18c314432c81970197c0cde0675833ec0d5006680343033cc30e213e22140911885a322d1d0b2d4ae20ffc0ffe07ff94b31113e0e2a0735839ec1cfe074243a401d290e98074e43a8032bc1596531a442f8e6f8287239bd09a209de296b14c3da59a8bae02b114b9c15fe1d1a5eee4f1b1f0194b54175c04990b3b31b1c0d6206b6035f036b80dc206ec06ef0269c2b9ad2e6074522b3c7aea04b64254929c01d0e8562297381d1994f44a78039ca12a80e788466023832bad0bd405e8063f32a58d4fc14ca9684169109e209e6039e239d97b42096e425b2251c12b405ac5747034dd0cb806aa14598e8a857d8e8a882111198a5a28520a531434b296305445f482b9d8344d0cac743c1439a01252c5457b14a5d13bc52c02555050e47ff14ae913bc0eef43ff03bcd195f39f611cc8b0f02c40b3fa94bb4ace95ac1630163447e811cd07fe057d8f9e997da3ffc195e529a463d031ec0e5c0e9b07bf22b2ca1de8e06435701b0050ae52a107d5215f03e7423991c0c8e0a6871a1ab80d64059629b14cf0457d87cc93a6967683ff03ff8a4f68729072b239681cbcc468065781c610a1c85a4426882eb8a4f813124667219a1808e8659032e01a680d500678035304f889e0c12da124f33420a1c87fe07ff03ffca0125213293103f1c0fc88fcb072b83a581d940f3b03d801f641ef68f8b6932b42fc797a26937aa7050e47ff09a4e919c14390ffc0fff291d228fc0a440caf032a032ac0fd80e5f074f01da40f440f6a07dd83f3c1efe8f8f463f21c311c368e1e435701ac41ace0d7b03580361ca4865131a467433102c1014390ffc0ef34268948ed0ba461e69e2945620a1c87fe291903e3d1de684d1029f0867a8ce548b03098050e47ff814f833cb46721596521a0287214f8a43c519c426883bd81dcc071903b883bb80e703e97a157050e4779213468ce50d6c63f417489d5e147b0c2482eb88c4a87717d0307fe07ff03ffc0aac520a4723a395d1cbe8caf99df07fe07ff03ffca3ea0f7a07bda3df81efe87c1074301d700f2c0f4f02b2032bc3bcc85820c26014391ffe19e5a34708e643ff03ff8a2fc51ec447f03a591d3651cc1d3d040143ff03ff8a3a68a4e029403ca81ebc07b047b383da91ede0caf28eba269c17ae05821f0193c6c8c9ec1317d75050e4773251e809a3468e0ffc0ffe28e5a3b1c1d948ecf03b4a32be67841ff8a336d1be03f601e881f76517a428721ff8a26207fe02c10469e8ce42399195e51a64587816200b12063e03ee01f8011f651a944d382f5c62b49042437c21ab80dcc0dea055322a3859fc143928f63181a34751a443d04cf0a79c51a2a7794f58a8bd30cada33a184902c1519c98e5050ea779500783ff03ff81f8e07e447e583cec0fb2518642e9146410a433d660a1c8ffe1ee1217e817ee34e85be583bbd09a24ef29f1d050e47ff0f2f47aaa84d003c0a2fbc17af43360ffc0ffe056302b1c3f241ff8a1b850f5289fa28fc0a42052228a6232bc0ca80cab07d5a31f90e188e1b470f21ab80d620d6706bd81b880d600df306c39457c79e211a8a29f050e43ff017489c54514f4779a13440ffc3d9968a981e258ba43e7a0802c356045b869d4238414390ffc51319de5050e43ff03ff80fc88fa7689da17e817ee34e842e90df2c1dde84d19de507fe07ff144e09eb21f920a1cbd554268d0cf828721ff8a1dc2f77289283eada26084d11de75127024c81ff82cec86b103580371879e211a79de505d2029f4ef2a8890269c53b8af79288caa15da21a86c0431c017d87e2286ae81bd39ed0b80a37a90d5c4f1945eb82dfe88142cbc165c15cd44d3944051474285743602361d0d5c0d67070f8387818fc85ea249e04e0c5ff4239973da46c70b80a541c1bd48c7e435701b001b2e0a071eb4048283ff03ff81f9e8fc74657943b8134f0d3611cc8e0647053438d0d5c06b2059781b001bdc0482542b94d58703238290d5c06b20360037b850ae2d1a0a1c87fe07ff015c0a190899f0268943451f9e8fc74657cef783ff03bcd1ffc50ab1ddf05fe470321ab80e1834e87b8507fe07ff142f916540fc703f22f5550ba45007681d104283ff03ff8a1548bc605e383f3d1f8e8caf2856a1748a00e8536055da1ba1213286ae0497184d8abeac4e6779c32bdf3d41ff81ffc504103f223bcda0e85075429b142250a4406540655831f90e188e1a470da1ab81abe06b10371037a80dd206ee0376037cc151ea7a302d02153816dc8acf055da2e6a38e542082cec86b10358037180dd80ddea0ed2857449701b010d8286c2485e01ab81abe06b1037101bb80dd850580a950baea00f05d2282a22d6816fc4fb427f5817790a6c505f542ba24b80d8086c14361242f00d5c0d5f035881b880ddc06eca0b31676435881ac01b8c06ec06ef0152108028acf02bc21098a5053ed05eee4feb05b722ef9172c5046542ba1b050d848d5f035881bb80dd9410a2cec86b1037603778159f1c721ffc501a2814b40d81ddeb5de05b7237cd0d620e1b1a744f5986578f80c5eee0b6e429c82fa8172c502d429010688b3b21ac40dd80dde33513d5546578f80c5eee29dc45b7214800a320bea0b80a2fe91bd485ea03570f90486c417a0a02a85d21eaaa32be8085402d195e3e0328061403853b8852028630b7f0848cf1984d345819eaaa2eda803c216c88ca99460ffc0ffe07ff93c0c9f1c07ec072f83a780ed207a207b503eec1f9e07e447bfa3ead1f1e8ac6059502bfc9f682f770779b3c509fd2cfeb02ef22d685df41bf951412cc20ffc0f9e5eba825b9096c893f1ef0812640f1297014b3b227981bd48deb435881ab81abe06b0035f036981b5406ec06ef037ec0d8006c60386036280e200acf27df82db911cc850005ed1366c623a0482463f211907c920a1a124d0b8a029c93edc0af08c7e61ab01198140e42b60c90061c02fc343883ff028fc0a440654065590ca818fc870c470d2386d0d5c0d5f0358835ec1bd406ee035801bb01f3cbdea0779a100511cc87fe02d022c681f3c8acf02412f5d412dc84b65ef0811900f128578446f214e90d4c3ff81ffe4f64451b01484194e0caf065503f1c1f960e57074b03b281e7607b003ec83ded1f16bd55463f22b1c17ee05fa0386238691c368e1e43570357c0d620d6706cd81b440d600d870777ad7786f869a9f5ed2812d97aea3e6a1ffc0fff27ac03f1c1f960e57074b03b281e7607d907bda269dee1423991ffe4f394587816200b120ec707af01f700fc00f7a47d323e2915960aff059fa37a91bd68dee43570357c0d6406e8037c037381c141f9b05b7217a0154c8b7e2b9b4f37463b4cf0a79aa3a6e67843ffc9e500f7e072381d700f2c0f4f0773a1ee99df0a0ce42b20788cee1c2b2c99e08faa47c722ca8134e434d470521ac81bdc0499057f8b4682e50b6e837324f4def8c1b001b2e2857025c91b1e57c416910cb08cb7432f219640cb80cbe0677035280d540d3a025b24f881896862645c78ba8c2d6416910ac4219d10c389c70151485ac5ccd22dd80cb0bddd196f0fff1eed434d457f82ca8093221ae1c1508e643ff03ff81ffe4e2a1d82086bc9dca88fe074323a591d364eba1d3d07fe07ff03ffc9db88f4f47af01ec11ece4eba1ed5040043ff03ff81ffe4ec207e381f911f960e57076503cec0fb20f7b47c5a2b1c1ddece381aef137846f86ce4a029a030a8096c896e618a2af4847321ff81ffe4eb9424081e590f4007a24657cce8a73da32bc9cface3826f09392812dc893f274493ab518ec0c7799e10fff275403de81efc075c42530acb274f93a1d99e0851e051b817880bc82195869b08e64587816200b120f8a424c82f5c134e05a25f51237a91bd686f643570357c0d6206e806e7037fc38220aa645bf0bbb87ff933bc723c3ffc99e08b5b02d803df9159609a721a6ac7f17ddc1c121de40eee99e107fe07ff81fb01cbe076907dd83f3c1efe8f8f4779a10010a1c8c5f671c137849c404e4a025b225b989ba4e4b434d234d91a6e8659065b01970199c06740685835280cec06aa09f1031bd86b20c4b6034818991854060903210252d145c84020415012c1131c226a0933392219dcae769be905a443ff012d912dccd6f1047083881e0e878944f3014009c6a850903c82ba905f6c16b230e2a463461536af852321b691b6c86ae06af8356c0d8006c60369036280da937de0cb08cb7432f219640cb80cbe06a501aa81a7413e286a30651051b028ec147e0522032a032ac18fc870c470d2386d1c3c86ae06af81ac41ace06c406d3836380d600da606c3937d0096c896e66fea1961196e865e432c81970197c0d4a0355034ea1a8c1ff89bee869a432c8352899a63e7a0ffc208e26f78f07867927bb119760c2a06a70c4b847321ff8096c896e449f883880f12cd9b024122cbc0890092666cd10d58856c23990a1c87fe07ff03ffc0c900652061384888808e43140625a35291a9686a646a721964196c065c065d8196019960cde03400349c0d3406a10356033a80d0c0cf2266aa15849ae28a36051d814840a444d9703f60397c1d3c07a207dd83f3c0fc88f7f4779a3e3d195604b644b7231f9411c20e20386238691c3ccce70783a1e250d5c0d5f06b381e410d880d8e06c39366809048b1a302f0b2f02240231c49343ff81ffe0caf065503f1c1f960e57074b03b281e7607b003ec83ded1f16bd554777a31f90bf40bf7025b225b96bbc070c470d2386d1c3c84a9104706a7d0d5c0d5f03588359c0f028d9b036881ac01b0eee169ad489a703ff03bcd096c896e5047118e847321ff81ffc4d62424083ced0f404cf00f4507fe07ff03ffc9aa80f7a07bda3df81efe87c1072383a180eb80f4f10948ee7820021ff81ffc4cef269e03f1c0fc88fcb074b03b280f6007d91eaaa3bbd6bbc1a9f425b225b96f868b6f226e883880a68208f129707fe269c133fc0fd934820ffc05e4063d03a6c1f9e8ef261a6a12d912dc8e064703a38290932208e107101ab81abe06b2267381e210d8006ce036e0e97478fc23990ffc4cff074f03eec1de68f8f425b225b90932093f10470838899ce0f0743c4a1e410a1209e61742a54640db48db643570357c0d80070c0367031f90b180bdb02d12d9191c6533c111cc8b0f02c403bb91f1484b644b721264411c05a243c0237b917ae0bef20df049999a108e643ff03ff809000e5743970397d0933325208e4850e4283028b999b8047a5eb38242809a8089a491204e482d221ff8164c0460064ba15d10b8c2f9a113cb9ec089d06264625a30a9ffa414391ffe4c9403de01ef80f8007c107230391c1d0c075c03cb03d3c1dce84d1265d22bd8160c1dea03e123dd93c4684a60a1c8fff0ef3215840acc056403dd2867441b0213e109e21f0913ac09d704ed01e311e16cc954ec8a17f00df08df3435701ac41af606da03840386c99360f7750c42aee861b81198965a88de460d826ec98ac269d0c84100108e4850e45659265593e44c5144330219c0868086b023c81c500e2c071e039001cc00e6208eb038c2134498bc3e0317bb859d98d8e06b103580371886644c730733a13d219ac14390c4009de05d70573594e0072442b10226d199c8668432c819700d3406a8035304f8898be392e134e0bd795d70afb5bb3050e457b02c1815fe43534733a39391c96856204ef02eb8911886527d21050e661ca267c09a20738077b03b980ee20719075501dd80ef44c3d457b02c1862188ef742e90fa5d0aad0cae977429dc57bb8764477bc100511cccbf8440f81040086c086f047f81ca80e640e660205020680e32cc11188da225c0ba44c21039a276450bb806f859d78432844b814f808648d6a435b21ab80d62070c037b02d19168e858c0393231f97c7a0b2e1c95050e444b82bd80b040b06021921cd10e4c8d6b45d7027787aea0d5f1ef5012d912dc86ce036f037387bc20e375f4fa14000bd009a70989040165ed21d041e540f6f02060207816bc05b225f292fb115ed27da112e167654ee21ac40a3c06b60c750432844b92f7c2cec86b1035b014f82194225c0b040b060219328685ddc2399978c89ef04f9027cc0eb2079c03d203d280c740771625ea1748909c050e43d322778134e0799457dc6a6a5d781ce01dec0eaa03bb01de897722f7725dd03bdd09e81d912f2506208c4b050e457b02c1815fe08da22e423bdd1dd68eea42e9430aa5d0a1d241d8c0fbe25d4a2bda190cbddc974429dc428f12e8c2cac1f860c4112863b23128a080288e6444b92d690822045204530229c0ea20752040b0206c96da311b65ba823790a3c0a3704f302f5c97040432482121be11be686ae035881b201bd40e06070dcb7886b5235ad0d6c86ae06af81ac40e1806c9037b01c1095520b47654f8bfe844b835ed1afc86ae035901be01adc10420865050e444b82bd80b040b06046d010c91d4e8e8b45d7035ad13bc3d7522ed2357c12dc86d4049f814004df41439961085b60300818101814060602d7016c4967e8af602c102c1811b4046c0c2501fb90fa089de1eba9176112dc893f2288013812b9a94b20da908e6659101f2596584b2d259812cc42b9a8e06470521ab80d6406c006f74b25829f0bbb847321bf9965237fe09e8316e11cc8708438521ab80d6206c0037b02d19168e8b2f2a014b1342e912c600fdc84f4062da1c290d62434925848fae82872188013bc053e238dc652a26d2275809e809e603f721e29175c056210ce89ce5dbed21503e8527d494543e0317bb859d98d8e06b1035b01b280dc206ec06ef014fa57ac2fcc17dc105d8e5109a705eb8a802387d28b095e250c615ee05320a891d9125380143995a08fdb44ef4ad28200a2399112e0bfe42e506a7d16fc4728458d0163018fc864e064f02d191bd486ae036001b181b8e0482454d815510830043244633dc383e4323c632952a7513ac051e028c028dc13cc4aa9255812a990e188e1a4a83a1ab81abe0dea038102d190b300596255932a9d17ae0bfe42e506a7d16de3b7d07c3b175515ee3e1a20d085ca17e517015cf6837a90d5c0d97038611d70d504100508351aba95021f2a17ae0bfe42e506a7d16fe0b7e239421630355231fa94d64a7003e52867495120bd704d3ca95850b116f82d222ff90b941a9f45b782df80b58c72843e8a9c717c6e0af71f5f070c4a83a1ab81bd40b4642cb03ebd90a81f46134c0acf03e8b12b115ee0faf653c21c3151d8541e94e40bfe42e506a7d7c6e0b7e8e5105ea1ee8c1c78b80a37a90d5c0d97233dca6382872277894824a5c4b80a37a90d5c0d97025c8269e4dfc120966363e46214d0c7e4597110384d382f5c17fc85ca0d4fa2dbc16fe0b7e1dbe91ca11dfc858c07c330d5c15f645d55eba81400096c896e4d548759c8a640c7e45a323e1d0b2c541e134c39ed05eb82ff90b940bee0d4fa2dbc16fc3b7d239423e190b180afb063f317550e189507428001ab8142ea3aa0802889793e90401444b82bd80b040b06057f8236808d849f6624f916749430881702070fccd0864870046b38d6f828730d49865609de22eaa3e1d1f0c925c02800f5d4134e0bd7025b225b9127e4532077f327e50b940bfe47032381d1c1486ae06af81ac80d80070c06c501b703070291a353ec52002df04e184d3b10c82e93114840b81038219414390b488c5f42d4831ac0e580e5b074d03b381e7e0f6603f402d2c0ef084d122430f80c5eee1676636381ac40d600dc62199127510ba40bae224821fa90a3c595a93a207ea4ec895cd82872188013bc15cd44d3926e80f8c970146f521ab81b2e070c24e022fbc17fc85ea082a475c825c82f5c17fc85ca0c29b0598d4fc1588430e49b6457d8f9b8545215110a640a6707cda100108e48fff052b810210cb08cb7465d219640cb80cbb0663833380ce80cee0349019c00d22096e4c3882b38113cb95f021e2252d115e090b060b8adb82872317d89fe85d22494a31ac0e580e5b074d03b381e7e0f6603f401de109a2448602872f80c5eee16766363841083b2206b103f521ac00d7c09de24a781f190ac4218724b403e6d15f6493b42a221b011b0e853203570359c0fa88dea070f433c820021478146e09e6027883c3d1e3cc95b1213a33b90cf08659032e2182832c232dd0cb2065c0667033b80ce0096e4c38824fc113c84397ad7170146f5237ad0d5c0d5f036001c300e200f9b457d924ed0a3c0518051b91d7017fc85ca0c29a6a7d0b18423e0800c76b0238a11c17ac207d461ab03c790c2c0f0f460b831291a948d4e432c832ec0cb00cf2484f040042872169118bec61f2478218040c040c060603818d00e60073203a883b5c0f480f6e05a7818c40ef4af770b3b213443b2206b107eda1ac00d7c09de247901f212e028dea435701b001f3e8afb0625235291a968d4e432c832d8197606580693034bc19e44312425b2295c081084ac03c8a13c5eb0c933115f63e7e0800847242872169190ee88660433810d010d60479038a01c580e3c07200398823ac0e30af770b3b2134420841d9103588399d0d6006be06ff8383c13bc48a405a3a37a91bd686ae06af81b000e2048b542b10226d199c8668432c819700d340678025b225b9917489e60278838d93f041c7212b416b28ed6047047272392d15ef22aa0e488e4b457d8f5d4096cc8ac23b5811c19154393a0a3c0a378cff04715eb090d580e388e3644ad34ce847322c680b180e4b457d921f51bd486ae036001c3009048c7e450d019200b30488c03922614c7efa9103428f02e588ed63d61187d0ffe02b10226d199c866855a7b011d0cb2065c034c01a680d5006a60593a4f8a196c2d192e020590039221588569e226e080288e6428731d8890a6881f0208023fc0e540e66038ca1cd13b2284d102ee02ebc0df08df246f9a1ab81abe06b106f501b800dd20e1b05a322d1d0b180726463f22cac0c9c0e4f557da2bdd577521210eb20f2a07a501e993b2284f4037c21ab80db409a7260b08e66419a18101814075203f7213d018b6870843852385d0d5c06b106b381b000dec0d7f05a322d1d08e0891f2a0104014473320a5082204120229022981d4e846e61a81d919f018bddc2cec86b1035801af81b7c06ec06ef037fc0e0c070a240c21770176c05d8076dc6b78200a23990a1cc8004527014a00f5c0ee643dcb193d09a204f40238320111634058c07ab312b115ee47e90f590b4746f5a357c1b9cfade0802850e63de23b18102e0b5f075523b6d09a204f40238a11c1134e08e663ef22c680b180ebe63f303aed89588af703b02119009049507868708e64b80b1f451bd48af7035701d810d8086aa168e8dea46f5a1ab81abe06c006e381c301b9c47c763e781d818f7a410242fb413d8473211900a600482448702aad0bd4409b18fd08e6475da2a6c8f7c07604232014c00904890e154f2aee457b8ebe8287276440fc20ef742688269c8f0a07ca42b1086748f3a0b4746f5237ad0d5c0d5f03600371c1b9c0a9b23d12197041e689d604eb8f5843c9419a00ce01871044f210e531cc2c680b180acf03e8b12b115ee0faf63c821ab81bd40b4642cb02cacb7e423990d80070c0389012098ed68c7e42cb11ca90a30064c39e708e642ab05c051bd48deb43570357c0d80070c038901c400fa2c771458d0163009048c7e4c2982cbc143473ce8ece8af707d7b1dad0a300a378e2904014473211c57ab611c28cfec102451b828bc0bec54660a1c86202312a134413bc44a18eaf05e802f502db918fc8b2e8e1d0401447331ab58d5e471645b5816d818140c0b073301d480b5c05b1238da1f410af80fae61a4a1ac40d6006be06e3037788e380bd723908152114de0827639422c688e5404824360236190d5c06b20373037a81b960b46454d815d80aa8883708dd059602320af285a3a37a91bd686ae06af8371c1b9cc47e08028a5e05458209d11962bce0a6cf8ca17768afa06ffa3eb90d630d268e168afb1d170b2a238702eed0bd01e200c298bfe85cb02fa87e4a440e8db44708457d87269f01859d90d6206b0035f037fc7e660afb057d03d581f2c89a72378228dc17ae0bfe42e502eed16de05be1dbe83e1930a6858c359304014473211c508e0846404658541c104ebdf1022d020dc083c04824360236190d5c06b205eb837a81b9605544b808a9b8200a2ed80bb009a72360059d98d6e86b1049d0205c0d7806be05eb91b1c7c0cbd69051b8140008b811c61b3686ce43570357c0d80070c06f5900d8200a207c082007264821215f00df08df361a00e4f8200abddc2cec8b6e435882938149e0dc60a910afb0f330b7f095108e6634aa27bc13e40f4a031d0269c0f32bdea1eba812d912dc893f1ef083c2913cc130546db236dd1abe06b1036a0616d0b7c26fe080288e6633d21148114c0752047b811f008dc8d7b435f21ab80d6206c0038601bd8168c8b4742c61194818fc8b2e20a7411342e50614d211e2eee134ce7b60a7c4652233ab176113cd14420802c64f2328b19942cec86b1035801af81bfe3f3304d3918b48baa89e6023830d28238c1c991c94bdea1eba82ca8096c896e45a32f7841bd48e374357027980dd01314082e238e917de04aa0e35271c4999464f04d3c6498200a2938149e05280391112743d4d19150e4c8e4f62bc0e4a8b3b21ac40d6006be06ff8fccc8c5a0f8647c3b17557bd43d7504f301400096c896e4238211c58a6408b621ab23bf90d828d5f8a51407b42e50614d0bec0bf32190216300b7cf7620e700ef6077301dc40e3207767cf5050e457b01608160c0aff2305a267c09a20ef7439c03bd81dcc0771038c83aa80eec077a038c0fa5d0aad0c1e080084724287317d910cc0867021a011e40e280716038f01c800e600731038c30d4d1cce8e4e42b1014c813bd11b20b48c5c86190916f513ac051e04f3013c48bd287a405a783f6d499916768bca87a643ccb174c785517780f720734076d83a9c0fdc449f86a545d822ed1127c8bad17561d16c5d31cef07d062e9878a9f69c5d187c321e197bd43d758349459745f7915c4860e8726438d238e97aea04aa096d0ef7439c03bd81dcc0771038c83aa80eec077a224f90cadf4bc1439864245a743d201e990f328f3644ef1127c7bd43d750797a12d912dc84a9229903be9134c0bef0982a418d432c1b6a893e459d22cf81ee40e680edb075381fba1a94143913bd165a0c02073203a883b5c1edc432b0f913ed380f704014473314408b008452045303a391d168744446daf7a87aea09a705eb81af92230896e4358914c80e08073a45f78bfe8200b15c48aca841003932393d1c9489a71ef50f5d48226911844b722fbc8a641c6a08028826075f21d811d7689a71ef50f5d48226911844b7314c8827c2399134e3ed3218383e191f0ebdea1eba8446112dc84a9049f8f7840f0c8500229903bf98a948d5f06db01bd01bd645284523223d820ca850c0b3904014473235780d820d8a0367038687adabd690c1c010f809048a464413a11180db488c6035701ad00da00dbf042d22679173629de12ae095610472478d0d34865c032c81aa81a9413e2864b08e646db01bd0148c850c050b812090b390caa1b4e86d446d521ab81abe06b1036001c040e180db607038362c148c8bfe4c1c032785f9418100c0c05ae02d881f411776bdea1eba837f92230896e46af824fc7bc206d403c5214004dfc1439898e85b60300818100c0c063c0398839980ea40fbe03f4016c41dec84d1226da2bd8160c184a03f721f4113bc3d751ef50446112dc893f1ef081e2913cc15cd42800381d895a26fe080098ab808144d904d3b12f8473213d00fdc95cd4703238290d5c06b20360037b8168c8b47458d01209165e059603e4a86bc7d7423990a1cc4ab44f7827cc0f380f3f03d201dc509a215e844eb0147809e807a645d702f5c2b9a8e0746af81b38130c893f04b721e6515f6f5d61abe1b524e38926289488714074d0c46d15ec058204d3bfc3829f0269e249c1f8584728afb1f2f055602b12ba38b80a37a91bd686ae06af81ba00e180dce21ad8614c833d12410e400f666277050e462fb120d18d6072c072d83b380ef084d12234a2bd84710432b0f8d04004239214396276bf8244330219c08680479038b01cc009a24469457b02c1815fe43536049239390ac409de05d7014c81136a41f461540479f0195cd842d8cec2232c1479461c217c0e7043b2024c83bb80ffc0ee621a703ffc1dce877103ff03bd81de40719075501dd80ef407180779b10f976088acb0583019610cb48cb7432f23bdd0cb20cb6032e032f82794068906a501a500d540d3a86e30771075503ffc1dce87fe220c10d380ffc0ef3456583bd80a1c8ef203bb01de80e30167662080ec110d620658465ba19790d6006be032c81970197c04704238a35280d540d3a077530d581dbc979244edbbf183ff01478147e0ef6077901c601de68acb51ad07fe036021b091b0e86ae03588359c1af60dea070301c200d600df3070f10f9487f6851e077b03bc81de68acb50a907fe21f7055fc87ec3bce0c3031fa15960b4645a3a55f41dee858c063f2326831743ba91dec077a028730f910e3005141d8224f2a1abc1ffa1a7411c108e28eea438c010b810bc13ca057d90f511596157d21e5235290e300659032c3b048200a14390ffc0e5e0826b0d5d13b604ec03c4b0d503c842b2c168c8b474b8081c600b1807745d82231f90ac40658432d232dd0cbc8b2b032c832d80cb80cbe0775a1a240d2806aa069d436783ff03ffc0ba40ef60773a3bc81dcc0eee03b881c641d54077603bd01c601de6bb04465782b2c09320658432d232dd0cbc8659065b01970197c068906a501a500d540d3a21b88bddc2cec9d91035883bdd0d6006be09f110ddd0d808d8743570359c1bd40e1e0b8082d19168e877442c6015881dd48c7e457d82cac86ce3bae86ea43571dd5050e44eb013b07ac23b7e15ec0b06057f83bdd1dd68eea49f110da086561dd20ac405a4462fa14c80a828a5602d6230a8188c860802b4831bd0b2215c60bd4058c154d0afa030b0c4b857dbdea8200af1fc473422dc98cd0cac39250cac3e550cb4625c1be10d5c35ee195e3bce0bc40bc617fd1042519108cb435308e6436101bd8168e8b46458d2423863f21b01165643c60d5c06b106f50386c168e8b4642c602cac63f41ff8195c0caf1fb51d912cad05d905db8b6e88213cf183ff03ffc0acc0aca1eff05a46034901b84d3c30786c3a4aa51ace058c070f0c7e862fa312d0c4c8c2721350b0684730b6e437c237cd0d5c06b106dd81b981bd40e1b063f2163082faf76e0d12b2ae1a2f047247ff03ffc0adc856c42420b17858302eb83dc48f1527c00494233b41c5217e2cec4676028a1217e8160885a4085f03bb42bc842f875482002169185b88937075701d841d96076a028721d5109a20b0602872317d1db489de05d70446119dc8cf2432c832ec0d500d4e09f1018991896c2de461390b74637c2bfc75fc18203af41439859884d103bb01dc00ef00e6f038c1094884f30af2080084724407023b811de0e9f822742b403bc0100108e4c2c3215f2203811dc08ef84d7040042392202c08f0047984e3077603b842b99fe1b02410ee50ad60ee405821fe1b02410ef501ee0800850e42d2309dd0a480a4a071f839f81e4c0f5a03d883dac100e040402d3016a084a407b844ef016087f8685d20543a1a250d148d16468ba1a310cb20cb6032e032ec197c0cde0675833ec0d500cea033401a181a9c0cf30c3884f882230896e4625a18998502094b460b87aa8287309ec096093ee450702638869c1850138cffe284c0423d849d04726137909a508f00479039601cc00a7d044e08e488ee047783a5c1d3e05828227426342e902c180b043fc345d707eaa1101094884a08bd705ff238191c0e86ae06af81b000e180d8a036481b380e20285720f241f082c090239fe1d08f40b05090217ae0bfe5be5838191c0ebeb543570357c0b3c06c006c501b240d9c071083e13fc345eb90321f91c163016740b3e211bc1d1862fa31ba0d442f5c17fc8e064703a38290d5c0d5f03590356c0d8006c606cb81ba00df0070c0367037b809720c7e60d1228682206908d621941d320ea01fa917ae0bfe47032381d1c1486ae06af81ac81ab606c003630365c1b7e06e80386036280d9206ce0388037b850ae41f042c602ce883a2c1e4063f23e6d09720a1a20d12440d127e061204b7233c919760d4e02c10312920fa8c17054f83c3d0a00131211ccbeb5459782cb809048c7e5eb4a281810fc0c8f45c30422d9b4c1630167441d142240285c080286c606cb01b400dd011034493241d10ac0885705cfb7c4831023858287227791c2c239916340b3a1f578120921721099055daa1510a8cfc8a0bd01a9f77b705f605f502fbc83260c7e4386238691c36870e470f2ab210d5c0d5f035881ac81ace0bf306cd837a81b1c06e90358037cc1b340d8705b7212e450ae0b7f8345050e43f0a3e5d13bcc35e12dcbde1096d040144732f5a4130e8986421f01209145e08274597822380b448926454f8215c2af417a80b18415920c384e3582968e065f5aa1ab80ab806f8189a0b6ea0be0a15c82e49042454701be10d5c06e606f502a990ab8168a0d8086c2435701ac40dcc0df305b722df8218c855c154d285720b2816891bd48deb43570357c1b2e06f80367012e416dc8b7f540108e64597815700904850420af0fa985b742df8211e8aa64388a1ac86e7c1c311c368e1e556421ab80d620d6706f50387c1be60d8705b72a15c4720423e271a8a0707032381d7d6a86ae06af82cbc0ab806de06e701c4026aac0487bb704015fe1a2fcc0bb441210ec8a24e8093c0b062098031f930a6c0fd1c3d058c2095a1ab80d8028577c770dbb0373037a81c3e412202d122cfd1474062a191f055c7bb706f846f9abddd0d5c06b10315037a81c3e06c2070d8a15c18fc858c11c80c8f8200a239980f64102440f8219810dc0438071501cd17f869d9146f92357c0dd23fc74595105ca04ab031c1db640fb1f01906886b38361d42bc126415fe40c81f928fc8981a240de5f9881ab80d8c0e0e0386031f917ae0bfe4703afad51abe3eaf454f81b381434110345cb030f9177688c705bf903284934381881a6851a142ba1b051b0e8d5f06b3838981c3c1cf318fd0dea07033f2986cba36690d5c06b206f5038181b0cfcaa130e844809730b2f805b040145d781768811a1d91449d824f8102e040e205e101f05ff417a8160c08e6444b812642e02967646f521ac40d5c06b606bd01af81b5c06e1038301c280d8006e80386010c818fc8b2e027a0440508e2c09b053d01581091c08cf430c828584e7c23990c300464062da1209116c184617febe0345830399c1d4cff0e1dee8eaa0ec8a1be11be48df357bba1ab81abe06b10314038181c4c0e1b05ff217a818fc8b2e085ca286832842c19f01c18807f848590059782ca8165c3fd5203721748175c3f82473781c609e55019510be0e6f038c100b5fe1c317d189686264613be838473300608082871605eb900b417fca8c81134238191c0e8b3a03570357c0d80070c06c501b380dbc0dce03880120918fcbd69443f02818211610a64555a1708647c33390cd08659032e01aa00d4c7cf67ff2ff0e0800847242872317d7fde989d5ff6a309c0cb81eec067d01aa812dc8c6f5ad2227ec0c8208670435097b847322f5c17fc8e064703af80d0d5c0d5f02cf02ce80d800d8a036701b781b9c04825eb4a21f8140c0b7f084590a68200211c911cc850e4228011441cde874642688277880008c2a061387bb012dc893f05eb82ff91c0c8e0743570357c0d8006ce7d6d0ae64693a1a510cb20cb606a501aa4f9ecffac836c143918be86860355122b82d22317d0c10060a0a128c6f8f9d09c90c4ec7ce83d56627611cc85ea02c602ff91c0c8e0747052f80d0d5c0d5f0359016780d800d8a036f037380e200dee024128e406636108f670d040144732219810dc043807150ff0d7f8e8d5f06e70386818fc85ea02c63e9b837001ba455f68b97157d28d95da908e65fbe82ffd1c0c8e07470521ab81abe06b206ad81b000d8c0d9606cb81b400da40dab06df81ba00df00e0e038601c480d9c06fc06f70417020ca3f251f01afad550ae0482463f228680c900650483ea2a78153e054e02872fe007f0484d104ef02eb87f122ed4473583a297aea11184254841d07eae92b0582707160725af5d412dc893f1fa30b6145b7439bc0e30c4ee10be33b10737a8d99f93a15307e4a3f311f998fd990d5c0dea070302ff90bd00a9e05dda1689172c051a142ba1b051b0e8d5f06b3838981c3c43321ab606c003630365c1c1c070c03890a15c18fcbf5245cb0440d14343eaf1f5a90688287239bd0e78873944ef330485dda17a017fc8e075f01afad51abe0a9f1f57a1b3814343f3c0ca1050e438c2392d09a209de1eba8446109523b85025c89878200a2bfc187c88c704932223808900827425cac1285af82d985ddc1bf91bfe86ae035881b000dec0704142b81689153c2ffa7e44bea920b905ea02c60fad45ff4fc447e360bfe47032fad50d5c058c21b105e802f5031f90e188e1a43570357c0dfc06e90e088bbb831c0fc147c060bfe42f40fb8d0d5c06c003740a15c38223eee2ced3ef542f402ff91c0c8e0a5f5aa1ab80d640b1a036001ba01bdc3ed9455dac6c015d6440e7dc6beec4357041950dd006f64e0881ac41bfe2eee11ccbee3435701b001b7e06e802412286820fa440e0dfc0e0605dda2d98382286ea484ca1ac814340e2739e708e64360036fc0dd004824e08b1c98200a1439149c0a4f029402d780b640ee645dda13440dfc8dfe46ffab27c0d5c0d5f035881ea50dd0070c06e701c107d7485ea05f99067855322ff90b184e2a17ae2a9a7ad2120a1c0c8e0a435701ac80d800dee7d5508e6458d02a780904b13517fd28570b450bd70374252e05ff41be10d5c0dbb03733ddb98f921801147c41ca0802840a029802f5d4924100511cc8436021c0aaa828721dd10ac43e82451582898481885a4462fa14c80a88ab690344a312d0c4c865906150309c0d3406a87aaf0c0f18df271c48290774429f015886276899f10c3886755c9cbddc7c063e4d4386238790d5c0d6706f50361c50ae15074b8082d190b2c0bd707550f9497ccc29dc44cfbe4a8287216910ba4077442e503ba91dd68b6e457d815887c7a853205b7828ac144c2b6902a22312d0d128c2a6bc10bfa45ff217480ee8899f7c853df11f0d0f8fcae6ca6443ba42399091c088e2255040144732cc6c121ccbea7c7a3baa17f4a3e1210105d205ebbe3c857dbe3187553e348b80a37ad1abe06ce5401058c063f22b3deebc4108134ef8c216542bbe4e38870e17fc85ca05b722df87c4885f6063f21630154c855c08630a15df11cf8043ba42d1d154c8dea43570371c1536855c0c29a281cf1041439133e04d014ee22f5c17fc85ca024c8f8290eac8bee063f21630140e0b474d653e0685b721db90b7c0bee7bb50401449d012784c3438195140406a0b48a19d024c840687bea0bfe42e502db916de05ac538e22bec775417a0353e8b8a10e18eea8373237390d5c0d5f0360037ac50ae40360cb08cb7432f219640cb80cbe06a501aa81a74f5aa182e20e2434d234dd0cb2065c7add3dc608030c7e42c60281cd64c10051656064c0577a2bc910ae14f218fc8b9605cb82cac577cc43120848df3435881b0850ae0582207f0aa64555220e82984212c49343ff81f8c0fca072b01d280ec80f3a07af81ec00fb03b0803f329944650a32fb19768f5550ba40eef5ed583e697b1a3d981f1705a447ff02b1c78328f8b45a524cc87ff012a412ae3b850f030cee4679219641976069a03540353827c4f2ca2a10100665da3d5542e903ff81ddebd901aef09c71be1c169178328b4a49310ffe1eba8d778096cb7c342548256812ae078e43c0a2fbc0a120bd705ff238191c0e86ae06af8356c0d8006d0037c01b38770a2dba19dc8cf2432c832ec0d3406a806a73d6a86a51eaa85eb814004c542f5c4c544f896ecc2f5db23412e59fc411c90a1c8c4b5e5da352913ee4292080288e64238211c5119408c77ab308cb02320209d08b4120a18de8c0f0b593cbd132883ff87a529871466f219c10cb2065c0677032dc1a6e3d2e1ea3250b4777cf4d07900b4e8438621ab81c0c0ffe0777a3ff830da84b6504702f5c0f0285fe45f783e2d0ac4a64a1ffc09e60777a3c3930daa0e2096d0ffe02b082b1c1f16a9921ddf0ffe1e77a28fc0a303d1b42b082b1c79ae0f8b50ce827981dde8f0e539cbc199e6c83ff843500ffe0777ad778559037c3538e03e2d271a8e064703aef010d5c0d5f02f40356c0d8006d003670f400223084a904ab81e0517deee161ffc0cee4679219641976069a03540353827c406264625a30ac5174078e42780f0e8200ac469a684f2010ca20a3b1a7421c311c36870e470f21ab80d6206b206b38366c0dcc0df7070301ac01be60d9a06e58361c79ac8ffe05d70eef87ff3cb082d223ff865f63cc842b082b1c1f16a19d10c3881084e380a8a431322dd82d643ff81ddeb5de1e5f02db91f1685e802ff22fbc0972f2ba751ce8f20a42051e7901050e45172342d0d0c8659032e01a680d5006a603132a2e8625c2b1c433c3e2e080084014239223990b488ffe1e4122d6816de05e802ff2d9dd67f004c4449f82e1c129e094e0241210e430da096e5bb30209d1e1c848c0c38833b919de867842d6220fc08f48659065b019706fc48658065f819a00810889e422b029fc417c2db91714d3c6134ef1f6116e08b628d5050e47ff0cbb477e007815e0c22d6816de05e80777a277877c68e064703a1c111c1486ae06af81ac40d640d5b036001b181b2e06e8038601b380d7c06dc025c8f0641ffc085f05d70ec2c76fa0f8b4200a239968000a46427d0f129140c0a070241231f9166c05f61e2324221dbf4f0f5127e0a07063f2100511cc8a0604c3a1209087c0b360413a2318866c11c911cc850e462fa3ff830da096e4c38833b90cf08cf2432c81970197606a803430353827c40a2e45078282c141c0c6f43c7211e918fe0906063f212090bec0b3604638440d08e08612057b0c4b87ff3bdf85eb8f0390a1c8ffe0777a277810be34d505d70ef005fdc14391ffc0b6e437c237c91be686ae06af81ac40db40e06038101b080c008bfb42b082b1c17e48c9e07c5ad000148c8eef44ef0217c175c3b7d50ce888250f8c2bed461414391ffc098b0777a277877b48d5b46b321ab81ace0e0606fb0ec251ffc0b6f02f401801158e0f8b442f82eb9dbecab21be8414f810be0bae1dd80ef0017ae0ffe03002e6580ac20ac705b723e2d0df08df350ce887c576fa86ae0358824fc441206da03610d0004328291a1ffc0e064703a1ab81abe06f8036702db9171434db42b082b1c1f16a19d1079a866dd1e416911ffc0b5a05b7817a076fa0f8b456382fbc7616282403002eda81c0c8e0743570357c0d8006d0036701bf0770a84a9088c233b90cf08659032e0332c19bc069a0334061c40b5884015b3622e1c129e37e64413a2bd810ac340008e104014473241d0133c848244478d919129e209e080085a447ff81588433a21871079a87c50b58865c053309c710ce00a86457d861c4105c212b50d80a5b847323ff817f68e064703a1c111c1486ae06af81ac40d6406c006cb01b401b8e070c038901b381b9c06fc035b01b70766c3b4242b082b1c1f16a19d1079a87c50cb8093f0334019c06c8c1871024121139142e0440133d040144732225c7616099e4425810c908342bc65b2302a6d20e8120a0800840142d223ff8112e04a9042704461086484b44677219e119e48414020d020d868000509032c81970197605c445232196019bc069a0354019a01a9c0c0e06450102130e205ac49f1031f9242e0c4747c5a18481854065042cc8fa78505028bdbe64ec145b7418800cac265176030bd7732d0400442f010b8204423990a1c8ffe1cf3a17483b2285da037c237c91be68eef43570357c0d6204d103640366c0db406e607030387c0da20e26036101b301b940e1b1d66a249c144e1871466f219c109e80659032e033b8196e0d37025b225b9127e20e2104703c390f0289a605eb814006c8c0a46450b8482827a0e91d134e05a447ff0e9d116943ab142b082b1c17ec0f8b50ce8299873c4078142848e9285324865c0334084ad089c8658422001964133c8cee686d050e462fa3ff875003a8e07c5ae7b40f028957025b233b919de8678432c832d80cb80cde033d033ec0d50067c069f819a00d0c0bd705ff217b80bec0c7e463f831bd141e396942642e4544b7c15580ac4219d10c38299841e68a9b0543219700a540668044f210e417ae15520a1c8ffe04ed03c3968003a6c07c5a158814cc39e203c0a1425d25414391ffc3a4d025c8e97113b40f0e5a003a5d84732e9890bd40bf3063f21864142c0650452322cd91f14239917fc85f6063f2306dcb742f5d742410051ffc3a3c07c5a2b1c17ae0bfe42fb031f9140e04c444c3210700950b4005d090ffe02848e8fd0a1c8ffe04ed37e4828723ff80f1c89d71d0c0269c745607815d1e03e2d158ee7b60b48856210ce883cd0b58865c0334084ad113c8658421c8196417ae0cee04b7224fc4412262a0a1c8ffe0505812a8096c8cee433c219640cb80658033d033ec42560f8b4563841a10bdc04c8425d096f82d223ff81694095a025b233b919de8678432c832d80cb80658066f019e819f60d07033e034fc0cd00686109583e2d158e09a707ff0e7f473da1e060a1c8a0b1cfb025bc17ae04c842f70bfe820021691722a3969420422e2c088409cb445f10d385f79068820021511151484220415840882872e59513ac0a260513b9df844502f7c72ac113a0a1c8ffe0777a13b813ae09da03c723c3917ae05a447ff0e6510ac20ac707c5a8674430e20d81cdf0850d0e10870943570357c737886fc05b7818380b588a660543214a8129c171215ec271c675105a447ff037581bb606f805b722e28186c05ac59d40850d0e1486b103820e6580f02888a0227233390cd08659032e019601a5c399a510783ff81f4e857e423302958159e0a8642988af382002151115148a67425f09a605f58bfb9cc10269c2b9ab984470322e289e6411c90ffc065a465ba32d80cb8067e0351019c00be2b28a0c00b4db511b08e645ad01838134e060058d00ab201c0c8e07438221ab81abe06b1036001c400e143400062d2186418fc85020647a29190b1c050a09050400432c033ec285c1022714c050e47ff014f84d26e56a183431fa0cb08cb7432c81970199c883a08d004f41c7722e29ca8c33390cb20d1a03470a3502ac4100108e48ffe07ff83bbd0ba839101c9521584158e0f8b50ce8861c53248a66138e21970150c8cca0334019c0425699ae044f219611974882b032c832ec08788674067701a081a1c068104838242867f6a10212dd0ffe04d38ab2071560b6e42f4018010e0886b10385031790c5c8c1a02e103e6918fc861807d3a2bdc4e3838601f17047242872317d0ffc0fff706b0ffe057b016004e380fa747c5a14d0158e09a707ff0ab20271a8e06435701be016dc85e81c3022e1c70c88689468b21a310cb2065c065f0332c0d34066806798cfed12ae078145f7b66c87ff0e39915ec33a807c5a2b1c1ddeb5de6f87047242d223ff81ddeb8bf42b082b1c1f16a19d10c38a6490b58a0d8032e019a00ce0212b444f211390cb08cba4222019641976047a467701a480d2c069104838242c12dcaea302de02a1915148532056702b782bf4269c715638bb45ad34f087ff0df0d55900b6e42f4018010e0886b10385018b918bc8c1a07cd231f915ee06181f4f06f8548321ab80bd40e060c0104004287216911ffc0927024a024a814541871466f219c10cb2065c067701a24196e0d371c3e016b116de0eef5b57a17585d4804b644b72478d15ec078e50470109041c405bc110481e051e1c8a8644d3014240ac2349f18d02e8587ff02e281dde840042d223ff841b033fb44b72256812ae05c804ad883880f1c8781481c2269c1e1c850904170ba15150c856163410ffe029502a1d0ba83bbe70b804b65c222d038677410051ffc04a904ad0255c0f1c878142848269817de060047032381d0d5c0d5f06ad81b400d9c0dce06f301bf0133c888f1bf60827825b233b919de86784679a1964196c065c065f0196019960d06033401a30134ee0aa09420876044d2221c08f489fa025f212f11796864002630a2e94120ab200c008e064703a1c110d5c0d5f03588356c0d8006d00374038380d9c0dce06f301bf00e1404004200a3ff86fd80827441f810216fde37ff1c02817116bda8c0e0307013e81f348f0e422c04da87ff013d04390858007cd246487d3c100513160bef1b3622e186dde84b1042b021382164b400027a011c118b48c9a05750c3f87ff024fc128cdf4a129e043e02e22d91815568c1a163d0cee573b37e287872d001742c317d1ffc0cee467921964197606a806a70312d0c4c8c260607031bd0b88860904a70f0e82e221838787417a00bd40b6e55b10c7e828d336883862386d0d5c06b10703037cc208417fa09cc12d21ffc053e025d0269c17ae36af0c388dac06e64b7951bd521a69433a065907c5a33b80bec0bef04b72d9dc0ba42ac80ae6a31f9140ed7b60b488ffe02d62836016de096e45b7233b90cf08df3432c819700d620658070d884ac1f1685f605f7831f9140ed7ce080084724473216911ffc376602d62836016de096e45b7233b919de8678437c237cd0cb20cb6032e01ab80d620658065f819a01b3606c203660386c42560f8b42fb02fbc18fc8781425c8281c67f004c44241210e40918089a423d211080810852c1aef882f82002100511cc8ffe034d234e9433a0659065f03e2d19dc065e02fb02fbc12dc896b43c0a1748175c04a904ab012a80fcc840843c721958082804f203002ab201c0c8e07463f21ab81abe0a0706ad81b001b2e06d206d581be00d9c0827425c82db967f0094e0241226ac119c050a139d04014473216911ffc36e547032381d0e08b6df43570357c0d620d5b03600365c0da00dbf037401be00e180d770367037380e2006be038502db916de094e05bf82e18129e0b8702d62209d0d34a19d032c83e2d19dc096e44b5a2eb8095207e6432b0dbbc0f0284b9025501e3909e40c5e462d2186418fc8a070647acfe009888a9f02412117069b488ce1a000213c46dc2399111e107404cf2266d0904850c04bf031f90b1c2aae0b488bfe42ff219580ba435e3353f04004239223990b488ffe07032381d0d5c0d5f036001be00d9c0b6e5b2302dbc090485ac424601a691a6c869c469d2867408f48659065b032ec197c0f8b4667033b80d0406660340819786ce8896b44c582558095435ed4204226a809f405000787211584d7c24fdb524100119bc86705a73219640cb80cee069b8836023c68424096d05a45b220da600b588b6f05b721be10d5c0e0605ff217f90cac6a7e080088e647ff01a691a6c8d37469d286740cb20cb6032e032f81f168cce0677019980cbc367444c58d9dc17fc8e065af6a1ab80a000a06036003c390904894602460102112ac486214760caa0653b61487ff01e056cd8865603f322eb8223084a96a7b08e645ff238191c0e86ae06af8356c0d8006c60368036fc0dd0070c038901b386c8c0482424601120142e10745b260262914740a07063f22cd80ac086504493242c815dc29ea08028439021f02269104e883f11170a06043f098a82f70d8d50d348d36469ba1964196c065c06670342c0cfc0670067b01aa812ded8a20b488ffe02d62836016de05bc110482db96be68bef07c5a861c0ac42a2a1ffc069a469b234e9433a0659065b032f81f168cee0344835280d10065e02fb02fbc0f02b611451d832a818fc870c4f18870e8200211c90a1c8c5f47ff0d7ac096c8956180b81021150e882a04a3029ad11348f0e4443826380a00047a5af6818016be61d9103f324f8818968c270517213f8637c1be11be686ae03588366c0d986a821c0c9aa41c0f050e462fa174812d42ac80264231f9141e84c212dc8b6f0677250742d6422b87cd4100108e4850e42d22317d1ffc0b8a05ad0d3c50ba405cc05d782e5c0b9407e6526603e2d6b1818711ac7a62cd3e7434d7032e0339c19ec0cfa034301aa8097013e20625a18996b48096e4677233cd3dd88659065f01928192c0658034d01a30145c85ac44fd016e816ec047a44bd2c434150e8a8a422601021108e246e080085a447ff81288094205ac434d234e90cb20cbe0677034380d12065e025b2102108480a87452da15a415acc42a134e0bd71a9eb58682d2219c130daacac432e02ddcc49c100511cc8ffe1aaea194414760caa0653831f90e188e1a470da1c391c3c86ae06af81ac40d640d6706cd81ba40d600d9a06c3812e40988898659fc010f8127e04824413a25b9111c0cf24f76215811976059a06a7070187d3c2ff91c0c8e0743570357c1ab606c006cb81b400dd0070c0367012e46a96096e449f82619145e890a0a1c8ffe0677233c93dd88659065d819480d3406a806a70312d0c4ca8be1f3504724473214390b488c5f5a8882ff91c0c8e0743570357c0d8006d00367041d0090489060503021f81314893f04b7261b419dc8cef433c233c93dd8847a432c832d80cb80cbb0318019480a10069a0354034280d0c0d4e0517216b14cac27fe080288e647ff01944146c0a3b06550329c18fc870c470d2386d1c3c86ae06af81ac41ace0d9b036881ac01b0e107404cf21209111e087e0413a2629094c0f0e47cd2ba394674d355a77ccff5a4fc269c17ae05fe470321ab80e1834db46550329c63f4169119bc8670432c8197019dc0689069b816b141b024a512dd33fd699b08e6483ea124455f4c5cd313061c61ffc0bea07c5ad2ad433a83620d600dc634f306165d270ffe1a328d1c8693e07e645d70d2ac17fe8e064703a38290d5c0d5f035901b000da006ce036e0d2d81f168bd707ff086a1a1ac16911ffc219d02b1016b143e289471a0002f5c1e1c89e668570ffe05f502fac1f16878150ce81588111420f3432e019a00ce0a64e09e80ffe147b8a3f90bd4060047032381d0e088e0a43570357c0d6206b206ad81b000db006e806f3836281b9c070a0b1e81b700c5c8b9e030d030d81f4e8f9a457b892601f16b4000200a2399148cb473024122cdc1436b31b02b02223c413ccaa8473414391ffc09d604ef0275c13b407e643c723c3951fca14342f50ca18385414391ffc0af619fd218e00bd4060047032381d0e088e0a43570357c0d6206b206ad81b001b2e06d0036c01ba01bf40d8a0367037380e20070a036e0d0fd13ac09de04eb827680fcc878e4787230d81836316a1ffc342903f322eb849980f8b45f534358f7601745095212da1ffc34001a15a13c40f1caea119e6214390ca4061418970a46450533a78200a23991ffc265c027a03e2d17d4340005232d02109180a1702850124809200781425c81e390ac084aa053b0209d0828340c04b5a33b968168659066f1871849f89868200233b955e0445e080288e642412163866360c8f4413a313d50642399125e049609050a37051d28da906c04b692cd0ceb99fbc2f5cbfac23991ffc265c07c5a2fa817fe8e064703a1c110d5c0d5f035881b001b2e06d0037401c300d9c0e0b0385031f90c900bd719e60cf7167748a2f6693050e47ff01f9913bc0bae0f76025b9127e33d04505028bc0a34ce9e11cca2290241224bd899423991ffc09d6051b813c409e8078e43f322eb866081eec03c0a446112dc84a9049f841d053e6262a11cc8c2f062d2a9510c228b36024121404125e291a10be1c6210be1de20d5c35aa0db486dc435701ac80e180e0a255b0af64cb9050e47ff018011c0c8e0743570357c0d80070c06c501b781b9c053e134983ff81dde88e6428723ff813bc0bae19c28120967100c7e542e819200a18078e43c0a86a1982416386636087e214d047242872317d1ffc048c02850285c1434078e43c0a31f909540c7f088c233b90cf08659032e033780d5006860c38811e927c40c6f45172185013ee619a512e245e5590282415db0cba00c008e064703a1ab81abe0d5b03600365c1bac0ddb037c038381b1406ce06e701c4016dc8b6f19768ccd90a5c334c59a50cd1c63f43ff8651c3e9e11cc850c050d17f78473218e06684048242c7105e8200a23990a140a170249024780c3c04b90262210f8104e8a6f661f04014473214391ffc32f0597bacbec661c86380777a2778175c331a0413acc6c0904850a050b81e390f0284aa1982244610ca406140679248dc625c1639508423990a7433140241216382e98323e11cc850a0249024780c3c0acf0af5050e47ff031f950ba0648028601e390f0284ec0777a2eb8095411184677233c93dd88659065d830ad95643ff90d4411c511bc8426104f05a447ff03e2d433a05ac4a0e086a138e43ff81f4e8afa65d7050e47ff269387ff0cb88435e3e2e0bd005ea05b7231f90df08c9e56c1050e47ff018011c0c8e0743570357c1ab606c006cb81ba01bce06f806c501b381b9c071005b72ca0c11cc8ffe195403bbd175c32b802412cb1418fc850c2fed04014473218e00b1c0b3715080323d104e85c2084402c1c1556890e08e30ffe02850285c0f1c8781430b012a822308cee467921964197606a806a71f3d8249012402b0423991ffc05ee064f02fbc18fc8781425c8ca740904858e3fa30ffe028501e390c2c0eef425502eb82230a46306772c5cc0cb2067a067d825bc2644ca14648eb282450d02bd818fc85ea0c3ca6200300414391ffc09de1ddf0401447323ff8648e850a050b8124809200a1a03c721e0518fc861602f5018011c0c8e0743570357c1ab60d9706e381ba00df006ce06e701bf00e2004b905b7214b864aeb25a0553215510abc86440537017110838209e09888986454fb11e87ff02a6c1f168aa642aa222280c88043907cd21711129c0eef478726248182e2e7c113508e6590c82ffd1c0c8e07438221ab81abe06b106ad81b001b2e0dc703740379c0df00d8a0367037381b8c048245b7217a00a5c322342860327c09723226590d82a6c154c848a0aa904014413a21ec2624100518fc8b3702c702a9954200a9b4413a422014dc1526080288e6464f031f90bd4060047032381d0e0886ae06af81ac41ab606c006e381be01b140dce06e30120916dc858e1508014b862688827454da2adc0860152663ee89ea079b83cf98f9c22282654c7c90f480fbf03f4814f989dc23990a1c853e18d4a16d00bc40bc605e3831e818f607b207db02d6c0b60157d589c838191c0e8e0a43570357c0d6406c006df81ba01b1406de06e701b701bdc31c5052329fc963580aff024123ea963920f8e50d7a134477942cbc15768abf44470a7a8473228bc636e0faa58df8c6c8241423990a1c8a17024903c19636004d010d78f8e847322bfc63640b4642490482858d0a8408364239920ca0abf42480482847322c6809122aaa11ccb18b44f7813e00eb20794079501e70633cc6720db4a6bb0db9050e42688771824c829190db486dc435701ac80df00e0a030022ffd0bd00b6e43cca2e2817d40afb10e10f2f84732c4ed161e0588076383d78630615c5167f050e58c0213447774239915ec2e7442c202c3c0b10058907ad823ec15fe0fa650d78c5687c542eb8315418b3432e019a019f40cfe034301aa827c4047242872317d33460c4b431324fb9143c0a0e0507811e921a68c6f443b8131901e4100517ae15cd47032381d1c1486ae06af81ac81ab606b906cb81ba00df006ce06e7037b815548aa642d1210f814740827589e812e4210a898645f502e1c5b742fbc111e2afe5da88af653b90c7a063d855f550ae9c2d1c0d05e80297134e8ae6a28185cfc382a2b9a88e64703238290d5c06b2036001b701bdc0b4645a3a2c680904849213bd8a46829028c8854d8aa685c30c8f828101630955c269d4ee4534c104e8430029c02a590a5c2dba6220858214ee21478c75450c515ec09a75ce9087612f529dc42c12ed482872169161f6309b49f1219480d5086aa4f76019640cb8096e4349034dc412015b20800850e42d22317d0c140c170304016b10d348d37469d219640cb80cbe0667019d019dc0d0b0349035280ce006aa032f012d912dc987109f1031bd60528c4b464b0100808420a2e44a5a25dc44d4100108e4850e42d22317d0ffc0ffe07ff8161016140b0b02c302c380e50072a03a483b180f3807ae03ec21f681f6c0fba43ef03ef811d40476063381ef1195e0acb17d401264307430051846ac0940a2c309b4305016b10d348d36469d21964196c0cbe067701a481a940694035201978096c896e4625ac0a5185c88460212057282d2218991a948d4b46a721964196c0cbb034d0349819e405ac42b6216f04b7414390b48b005181283c6d09e230704677233bd19e48659065b032ec0d00069a0335034181a4c0d4e04d5016b10c14056c456da18990b780a5a022ca144826c410010b4884b644b72c1690cb2065806758349c0d340d4702d6282380c1405bc0258215b1108c04240693215c8196cbafe08008fff0663833380cd206921825815b115b6882e180ba1165084204a0021e089a8200216910ffc060a060b816b11a6c8d3a465b032f81a3c06940351019786052883f020102558108c04240210811640be40572022722ad80fa4901303e2211982cec8b2a035881af889541001602e0408420b0ada82002c03c096c896e42560c04d0cb2066903490c05c0ad88ada460b8105822cc10010b48882e02de13c482d2219600d342ea40b5905a44677233bd0cb20cb6034d034980b58860a052b056c85c50bfe919e48cbb06a70bff118562fb6460bae91878da13c57e9c10010b4884b644b72255c171e05c804ad83bfd134c2fdb432c81a245fc88aff03e922a1d0ae2882e034a21021196c196a2034103f14ee22db916f60bfe42a22158817de1f1208009006420b020b815b48d26465b01a28543c100119dc8cef432c832d819ac0d2706930bf140fa48c2a0573215c5108e118608028aff0233059d90d6206b0035f0237908e088aa020c82b69104e883f052b90068287230ac12b404b64677233c90cb20cbb03400341c1a9c04d40625a1444272414390b48892b17a421828182e2f5602d6250b45f2a895a025b233b919e48659065d8439519b608ab08d5040057b3a196419ac0d2717b98be14096c896e44ad8401908c408ab0417011a548522b6a08008cf24679a32ec197c0cdb0346011a508d48462456b8211c543ca77120848df3481fa1ac40d84a15e0b488c2a0573211780ae2900642e4022ac096c846a4679232ec66dc10010b48866c0677011a508d484b6445582e3c0b90095b020421969196c0cd7034a015c4231410010d348d3a432c832f80cd80cee032f011a508d488ab020422118307412da175c2f2a078dabd051856095a15dbae9197508ba455e7286590336033b808d289c7096d05a4432c01a680b58aea44677a33c9196c0cbb06930336c15b684694455822ec803413885e2e2eca04b7233b919de8cf2432c832d819760d4706930336c1a9c0adb4234aba45115625de185d05a445c50bc310cb20d271786a30a80ae2ae9142e42bb7978387d282d2233b81a9404b645c7ae918200214390b488cd6067d8bb4c5d228626430902e3c17160511025b233bd0cf08cf2465b0197019760d2603340336c0ad884694295011890840053e090b82269132c07c4421c83bfd16540bef04d3014245da89a9f45bd82ff91c0c8e0743570357c22068dce03880163043b2423e5ce8a7721a9c8d4f465d832f819e4066e025b211a512b6118a0b48aeb7175f016b10b78056c4349234990cb20cb606a38352d75c41a691a6c8659065b035280d480c2e5d2305a45757816b10d34a5dd432c822ac0cd811aa0b4885bc0252015b10d248d26432c832d8200c8cda022f0469974b040082d2216e1294410010b488d4a46a72196419760658034d033c80b58942d025b225b909588226182e2e8e031223129285450b60b488d4a46a7219641976069a0679016b1285aa8b609e077ae11cc84f00280029190988850a53e706b2036e0a468667219a10cb2065c035401a99476c4f890cb21aa254a42ae4168d216c816cc0b8a05ad096685abe2d8502392239918beae3d44f5827b81c7c0f46023a03cb90ac42e3e03b82b9411c0c8e0a435701ac80d80070c06f7031f9160c0f4b52a0a327d6dfc143917fe99a502f701df1111404ca467da19f919fc8659065b01970199c0d36022728360144e83ce58f2143a0a1cae1f42680134414560a2603ba25e290ac4077a038c81db9519019a545f5838191c1486ae035901b000e1806dc06f7031f95b84050c0775a14c856d22b791dd52e1b439501cc84c6c392a08e4850e462fa1ff851902e07458582c380fbc0c6703e221588160c07e1457f81f490eec94260299027792f3cb8010f90856210ce8861c494686205743050e42d22317d5bc88a270c38a33790ce08671432c81970197c0689069b835580b58ade64a0e0b2b148c68b76060782a2918de85620613abf9925b0905524ccb76d5bba856210ce8861c572624bf4829050e55fba49985830b7614a44a2fc625c19200be80bff47032381d0e088e0a43570357c0d6206b2036001b181b2e0dc7038901b380dbc0dce038501b701536b6fa11cca3e145958286884942bfc5b2eadb250e103e1d5b5a077456da012e45b603bfa0a182492148d0faf525e07ca90e103e1d17aeb69e13cc04f103ba23c69175c061648bb040156d1214c11074083e130f08e645532155116340b3a021c8120925600a1a078d218596cac3e1949783e5a0802850e50e103c691f0e8a0b16c38209d118c04ba04932110011349f9f2159041416b107748473298d017d428c805ffa38191c0e8e0a43570357c0d6406c006cb81b401b7e06e8037c01c300d9c0dee063f22cb80b44906502412286855fa8b9f083ea41e020e80a9f025c89781146e131208008bae08c69ff48200223990a1c85a44292029280a4c0721079303d681ed6080702020b4b10aac0bea05ffa38191c1486ae035901b000da006e8038601c481bdc0c7e432402cb85a0810650958012091e2e848c050d08e2c55fa87b845cf02e7c09d80560483a011001df684d003b9212a8222e446208e48fff03d4215880a8486894345234590cb20cb6032e033780cc80d260334061c449faad050a1d040042872169159688a470292029280a4c0721075b03c981eb40f6b040381010559028c8063f219205a082ce64268877282872317d0928092a049581458144e187148032337d0ce28659058302bfc196c0cbe0344835280f708f5743d52335c0d28069906ab0150918de904043040a35c230c11c91ffe2cd003d4215880f5485424344a1a291a2c8659065b0197019bc06640693019a0113c99ae021e2241c12162b6a0bec0b2e158322ffd55d68c9b07032381d1c1486ae06af81ac80d8c0d960369036ac1b7e06e8037c038380df80dee083ea2db90b44854e054f02c19608c100559228a4f029403c9c0f5c0f6e1650a948866f219c10ce28659032e032f81a940d3706ab05070d3a4544023d4b25c593c1ea659361ee6160c07b9564c886bc15fe1eb20a1c84d11dcd05f6059702ffd15768e06435706e882392317d587684f6071f01d601e8c0c6615640a32018fcac7f4a8505ee05f701df11114044e50cc84ca82872188058f689de0ee1050e563c213443b842f5c0c008e064703a38290d5c0d5f035901b181b2c06d206d5836fc1b8e06e8037c038380df80dee05b722dbc15fe079a562c0b1401fd407f407ef226ad09ac89e60280285d82fb02cb8560c85a25575a326c20fa854e58230a9b0797229dc0ac4053203b8250c80fe2a056558803f7d0cb807fc03fb2346c1fee28d407fb01fc10ff40ff21fdf0b0614a42100511ccac0442fb02cb817fe8e064703a38290d5c0d5f035901b000d8c0d960369036ac1b7e06e8037c038380d9c06fc06f70417020ca285702412168914342afd483ea2a7c0a9c0a9e1609a24e8093c261e58222dba129e261e15fe0c3e55530231c50ba892642240223812ce09ce44d5a1370136c171256be2bb403e4039281d7607ca54120a3201f0cabc415fc2bf6857f8f878287227783ba41dd1175c0aff07c3a2f5c0c008e064703a38290d5c0d5f03590356c0d7206c00363036ac1b8e06f806bb837381bdc0a9b05b72100511ccabc60413aaf080802aaeb42d124194143408c602c502499088c084b021483bf93c5e0f1a42788273950baabbf44db88db821f0297c2aa4143909a21dd21674059814f98aaa8200a2399112e048e044b210241096045c11b71f7e1a9d06f0541106f182b10aeb51dae0edb5579086bc15fe1d820a1caba5439901cd14c6e219d131b2507138e4a320571e219d10c3814390b48ab9945a783f6d0ef489de05d724cc95c983bdd41b02aee138e092e87d7c50704e380a8a5260a41482872134009a20a2b051302f5c0c008e06470521ab80d6406c0036e01db90ef40ef747752143017dc240c42990ada456e40a4644f3013c41dbc8edf460ba8d7847321400140c0ede42412305c0b3006244309110386a5235390cb20cbb034d0345c2838151217dc06f84a5c0bff82392317d16160586058701ca81d8c07de023b018c80fc287c442b101fc556860aff0fa505a44667219a10cb2065c034701a681a2c0aaf4a0e02a2914cc463e0a1c857002990acb512560a27051501dd930740544502b21a250cb80659068f833581a4e0aaf42b8a15c9110c061608c3050e52fb8143956060bff470321ab81b7e0dc706eb01be014ee0a9b02b402db91fbe87f043f922dbc0bd00feb47f721fe11fe68ff647fba1ff10eec89de03ff03ffc175c0fe6502b23fe90cb80ffb035002f2c7f3c2cb855fa8a1a55d705ee05f702ab91dfe868e44451ef182fb02cb952a4100511cc886e021c020681c948a7a157d095b10718a878287213447554196408846f06433a24bc506c271c8473242e450a80b6e4241217a02b884196080288e6428721044082404520453011f80e7c074003a481d44102c081b047b811f051c62a8715612ab2018fc85f605f701d110e7484d01403286bd52dc1c311c3686ae0358838181be69ade17fe8e064703a38290d5c0d5f035901ae40d800dbf06e381ba00df00e0e038601c481b9c06dc05b7231f90bd02a98428c0aa7c1d4eaaa5032822bfc09e230fa0a1c8b2e059581d111d1ca299435f050e457f018a41d1caa54439c21345400caa540932283b148d050e444b8327c0a18073a422481340160c0aff0753a3a3914f421af02b0074485c502d6854b80bff438221ac40d7c2a7c044b810c80932236e147c0518051b8982c17fe8e064703a38290d5c0d5f035901ba00df0070c038901b240d9c0dee063f28f841d1ca4bc03a222798165c04a802d12194120f00b9e055da2a7c4c54a96815fe3a3a0a1c8beb05f501ce90e8884d049790bff4a5c1103831c017a80b1829da0300238191c0e8704470521ab81abe06b103590356c0d800d9606cb81b400db00dc7037c037e81b1406ce036f037381c160710035b01af80db80dee15038a81116cc0b5a024caa2c84a3896e82d12a899146e0c8f462b827983084100511ccaa1f422902298102c081b4ff7040144732281c191e8a464249012095420082742980a2251536855c15062313d5044100510f60aab420f0917853b0174509640966143718170c2104014527014a1444c100553fe893a024f0281c4c342db9093205a244732a7c8140e0c8f42e10a22515568a9b4597821f82414100511cc8897022902298102c081b02190236d0a300a370647a1708170c2889454da2ae80ab80986425ca13c40968267a53b0849943470401544c88e694c7228f80a300a370b1fa1ac40d6c06be036503718533aa9c314e328a60538c8b6614aa0a7014aeca4691c5e0e6e2863040145270293c547c100511cc8412040b0206c08f8291945ad0225c17ae15cd47032381d1c1486ae06af81ac80d720d97036801c300d9c0dee0225031f9168e85f404f3012a01314898642a9012e5151e85d0133d040144732225c2bbc1431422902298102c081b0219046e8c38844e906c20f390d78eeb85cd01844316410050a1ca96a452382938149e0529039101d041e4e07ae07b701030103c0ee6547481344151e049904732225c2c7ea2684c2981ac40f5286b6035f03778433a0562021909d6d0c9c0c7e50d6150794b3a38bc1cdca33651c6293554a4aa5380932163f435881b281b8c2954113424068173605f4030022a3d18fc85510d3d870c8200a2399086c086f021c01028c62c100511cc84520453012650da4a51c4cba31fa0be80bff438221ac40d7c293d149f228e82bbca32251b6406a080288e6444b81148114c0816040d810c846fca33d0d620df305b7217a00c008e06470521ab80d64070c036e037b818fc8499524120d804ad04b68200a2399086c04380aa90b46464f829194ff4872103a0101a9468010050dc20dc606f982db90bd0052e13d1a1801152c884f0703238290d5c06b20386037b818fc8499520306f846f9a1ab80d6228c6440d28f305a322cac53dca3dc18fc870c470da1ab80d620e062e4105f4061782ffd32ec18ba2c7e86b106f982db90bd022960c0113e20c4906ae02cb184d836d0a468371237190d5c06b103600a15cb1fc35a90d6c86ae035881be00e18070409d90c7e8aef228bd35ac95a44c18a35a0c2c18925164263a519b0472462fa3ffc161c2a5e0d6204992c7f0c170c4d0499286306ae035881b0050ae59da14740a3e51170e0603840869c5ffc1264a58c4f2827c4118d43132169118be8608030528b682d22317d4cac0609109b85ac824c813d0bd14305cd3a42bd8514489d614508217c0eec077a020022178085c0408427a02bfc1dee8eeb54460eea944f2217c3b841ab80d80a15e0a1ca5f51443a1344144ca25a086c0438256b04de0951077a07752100115fe178a4775a4f2810bc042e438913cc1c0d13ca24b928575425285482f5016309a7410010a1c8c5f442f82178085c0408432c232dd0cb2065c06a5019c00d54187103bd0126415fe0b0611e283bad1dee8eea492e24f8809d809db076fa3b790a00285e463f817a80b180c6f43002309c1c0e8c4646af83039096c57351c0c8e0a435701ac80e1806dc262b08e644970126024141b011b0e86ae06b3838181c3c0bff4300217a00bd44f3a0df08df3435701ac40db40e06070d82ffd0c0085ea063f232780c9c0a46449710b98200a23991ffe0411020901148114c0454039f03a190e920e9a074d81d440ea40816040d823dc08f8260b140f2216c11b68d7b435f21ab80d6206f8038226b782c10a01417fe86004323017a016dc8df246f9a357c0d6206e0037701b081c360c7e42fb019380c981053429e015e81d1ca1af05830ea7838221ac40d6c06be4ff70b3a05970414d153621a642950aa6844ba60d8200a23991ffe27ba13d3814394fe4a7e80e33050e53f7a9fa077b49f184f98a7ea13f323d9ca18c14391d5484d1042fa7b28473214394d7a8bc602f2055f51c0c8704470521ab80d6206b2036001b400d7c0dee05a3a2d19122c04824248813381e0c84d013d92216d106c3ffc0f7807c003ae03cac1e9e9d3e0a1c8fff0565815980f7807c003ae03cac1e9e228042688217d37b43ffc177e0e5b074d03b381ecc07e813b087be87ff89ead1c5e0e6e03ae23b3c0ed889fe080288e647ff89e8908a408a6074323a6d0db414b8547c100511cc8fff13bda1040086c0438071f0391d0e54072e073302b2c4346163f4358837cc16dc85e80300238191c0e8e0a43570357c0d64070c06e7037b818fc855445a322cb81656052a07252393d434c8af70e4d0fff13b309dac4ee427704565815980f7807c04ded060107df276087ff89da40f780f7e03e019d083d703db93b049af51f6c07e94e990fff079383cad1e7c0f470565a6bd87ff89d311e9e8f6707b7a27f85a3237a90d5c070c063f25e300c9807b9457785070426c1eb230b831fa1ffe0f7e33a106b130f305a4429f09bd915962719135ea3bd94e7026ee539401f250ac4219d106c016b10a0015cd43c5257b1128e87c611cc85d41392a28182b9a8e064705257b10d5c06b2057d01b001bdc0fae4241216585a349c882afe8afb0fa1271c4db3065c0f548c4b838421c290d5c06b1036001bd9368c1588430e0a660a8908e645e3017902afa8e06470521ab80d6406c00368037b8168e8b465368824580b200f8e424121f390ac40596024883ea9099c0532057b83c194ddc888a05ef867450ab49871468f232d866fc3ffc1efc07c10ce828a010ac20564114107ba856589b344d7a8c0a077b29b790c5c8708438521ab80d6206c0037b09b440f92a4980fa1050e43f72612813bc24cc03e4a57351c0c8e0a435701ac80d800dee047322d1d168c8916471908e64abea38191c1486ae035901b001bdc0b4745a32245809048596059783ea949783e3a2034103f4d6f06ae035901be01c140b6e42f40600847323ff81ffe05b002d8816c816cc0b8a05ad09a95161e058803eca3de9159615c50b45050e47ff03ffc47008af6132783f181f940e56072b81d281d2c0764079d03d7c0fb00f7b534921344777c9944140e2679447323ff84cb80f8b45f502b1c43a20bff47032381d0d5c0d5f036001c300e240e0b063f230bc0ca08c5a459b08f88308c3ff80fcc8ffe132e03e2d17d40ac705ffa96681c0c8e0743570357c0d800d97036801ba00e1806ce063f219201dde850e44ef02eb844849eec049f896e8c2a870c87ff092f01f4e858007cd287083f341439283813e2060b0276c31343ff810be3bbe080288e647ff898b510cc0436021c038a81c5c0e3e03908391d0e540e5b039902b2c256a26340725298e04c6c885f0e330bd71555050e42688719925e02bfc727c2fa817fe8e06435701ba00e18106620b90401447323ffc4c14889f0229022980e280736039f01d001d0c8749074d01d44102c081b05658982c4c18089702c102bfc1d1ca4bc03a222fa817fe8704435881ad80d7c043211b7085f0e7122990a1d047242872317d1ffe25d4458582c380e500e8f03b083d680fb407de063381ef115960a0712cd097d909a21dda4be8885f0eed050e43ff02bfc160c07d243f0a1dd9307409de12f001f110ac40532102b219701a3e0d460557a2ab9111417ca0802a59111cd045e200d0400434d234e90cb20cbe03360197808d2845e08110fff12cf81ef80f800e4603a103adc1e560f4e12db81ee917d4056405ffa38191c1486ae035901b001b8e06e8038601c481bdc0a9a11c8031f9165c10750ca1050e514021344080085a447ff8158815fe0b0607bba1f091eeca4bc4299021782794042e0204219610cbc8659065f01a241a749542159621d111e20281c4b288d5b435821ab80d620e06070d92ad8200a23994ada8bea05ffa38191c0e8704470521ab81abe06b1035901b001b2e06d0037401be00e180712036701af81bdc0c7e4597019410b44906505cf041e009048560424702238104e84015114a20ec0834236e4a9ea569042f839bd2b44217c3b9410010b48885f03bd01c600ea80774442f010b80ac40408432c2197915fe0b06032c832f81dd68ef7477521a241a74053209e50463c2a0c11c9489e2422528b238ec1cf40eae079303d1808e80f2e42b109504160c3d2e0a1c85a444ef02eb840ac865c0665019a04a4e8516057f81e690a6405444344a345d0d188659065d832f80d340d4e0679816b10c4c8b7712dd040147ff812e8113c844e421e21100111415cd420a01df11c0c882745f581ab8096406d0133d04004239216911ffe24f74292029280a4c0e3f073f0201c0f50856202a121a250d148d16432c832d80cb80cde0332034980cd018710cd70227908788907048582b683d54100108e4a4e912492202810ce0434039801c910ac4089b520fa14c815fe393a080084724203011401d3e0e87527082c187534143913bc0bae0473228182b9a8e06435701b000e1807120241231f90b3005f4032828f840c2407464745214c89494169118be856210ce8861c1514a4c14301030181894a463408505a4504821f1925ea2c1876d492e9252416910ac4902215fc0fdb03e5292603e8c10010b489871466f219c10cb2065c067701a241a6e24a302d62836023c684b644b7210900b782a1e49448b061fb705a4524d03e190ac4219d10c3816b148163e5a49300b060f9505a442b108674430e05ac506c21ab8473216910a000a060ae6a38191c0e86ae06af81b000e18071207058120918fc85980324017d0484823e1032824ac00c242473076d03f6c0f948faf43e8a8699433a463e0800850e42d222778175c2463122ea24d81d748ebf44b7215880a640cf342a2232f8346414390a2c18714625a33790cb2352a48aca45943e427aa03eb47bb02230a45412dd0f864f540f96820028708231a0f1a521287868200a23990a1c84d0026881db9334a8beb050302f5c1c0c8e07438221ab81abe06b1036001b401b8e070c0389037380d7c0482454d831f90b30065045cf82669133c84c00247011180aa88827420f020d846dc3499196c336a12dc84b644a323b691f388e682cb048283b901d500ee0905a0b488cce4334219640cb8069a068b016b14806150a4804856202d221de81cde071810ce8861c0b58a40b057f8eeb82d2214c84806869a433a218710d3214c80b5885b90a890e6f03bd052080e300bff4703238290d5c06b206ad81b000da006e8038601c481bdc0a070473231f90ee88b2e11f00440d20ca0b9f0241241d03b7430bc18b491034308a16600a02120a16568682080288e6428728e2c165c12b00881a41940c240b9e030e012090ac0848c044701238104e8414077523bad1dbe8ef7427604674478a118d08ec92a18bdd184882d22317d0b540b5602f0017840c6c072c074b88ee43bc41ab86cbc143909a2085f476b04ac081108e6428728e200f8c8bea05ffa38191c1486ae035901b000da006e8038601c481bdc2390063f28e2c165c07ea49580440d20ca09de05d703c79173c0b9f02412158120e8044003c1212a8096c9858099308e64647014100b448b2f09050c7e4597030bc881c1588430e2384058307ea85d7015110a640aff0fa908e642872169118be8fff113328d44464685e002f08396c1d3407be513422b2c17d405f405cd0173817d621a30b1fa1f1918fc8782435881c312a0e84d00445036b80d5c0dea05a321640123e0596027501f511e3c8a0b02b1014c80994855a467fa32f8348411c911cc8c5f47ff82c2c0b0c072a03a481ef144d08acb02f702fa80be80b9a02e702fac43ae21a30b1fa1f1118fc8eff43f0a1ac40e1895074445036b80d5c0dea05a32247c0b2c04ea03e923e5d1e36857c030b015880a64055a42b8a347d0cb834aa080288e6428723ffc46108866021b021bc1c540e2e071f01c841c8e873205658875c43462298039a239290e3284d1042f81588175c219d0a5ba1f1916708c0d0e6c073e03a8a2a1913f010010a1c85a447ff88b3d09a222e9449b024dc09380eb74565889a143ae21a3114c017b817d60eda475d23aad13bc088a0264a61604b5c3ffc45a222a1439803a7c0f808acb11342875c4346229802fa03f6d0f908c7e43862541d0d5c0dea05a3216580fac856205d7213687ff889fc795c89fd1404100111cc85a447ff829281496052603a003d3944d08acb02f702fa80be80b9a02e702fac43ae21a30b1fa1ea118fc8efb43dc21ac40e1895074445036b80d5c0dea05a321640123e0596055b213a81eae87aa468fa3c5d0af8065c030b034a82b8c100511cc8fff113f08a3908a408a610da8e868268873885f502ffd1c0c8e0a435701ac80e180dee063f22cb85a3414391ffe227f072301d0833a0856102b3015900f74a28042688867441b086421ffe3b9e159650c610b621bc1135217d010be0fff0773a2b2c2ceca1a30358831f90d7c070c470f21ab81ace0dea06c3888345a343ffc33d08acb080d0bff87ff03ffc1f8c0fca072b0395c0e940e9603b203ce81ebe07d807bda88140a1c8ffe0777a134444348e064703a1c110d5c0d5f03588356c0d800d97036801ba00e1806ce0385088740fcc885f02d223ff8175c223845f503e2d0ac4219d10f8a88242d6423990b488ffe02800281c140c0bd70787231f90904a22907c5a1588433a1b5143e30401456382cd822068b9e05cf8158120e8088e025c8209d087c261e18bc862e4645212c82d223ff810be15cd42b082b1c1f16a19d02d628360441287de15ee3e6a0ce066ba11cc847142382243ca1c43ff8128e05001e1d0e1b18fd050e47ff024fc1dde84d1042f83ff843d015cd42b082b1c1f16a19d106c087c40fcca1dd470da1ac42c7a876a0a1c89de0c36883cd12dc9871032e033b9336c84ae08028e0743822357c0d6206c9035f087790834083b08e3050009510a07063f217d017ae2fee0bd40c8e155721d1062f218b919140b9a0617a1b2838421c290d5c06b1038601c100c008bff432312ac82e082e180c00997618bd125c08110afb02d228674430e056202d6250710d5c100511cc8fff0229022981d0c87520565858fd0d62865e18fc94b917ff19b61a1d0562433f06b206f70b46848f8470852b0a8a82320482845b8827857d8f9a8326062e90c3815880a64150a0b1805ea0ae20b47830e1103909b250711a6ea0d7432e019c0c38c33390cb233ee0d7c237a0d5c1b422966261a1b3c070404c32265c5fdc3ffc42d08a37051d028bc42808fff10c00ee7857b8f768344a34590cb2065c032c0337830e284ae0a1c8fff109e2276813ae0f0b43c6214080a02214343842385d0d5c0d670360036ac0e180d7f082c231f9118e06190274226dc46f43ffc4282a16344eb084f0773c14391ffe04990773a84f113b409d70785a1e31428687084384a1c291c2c8e1743570357c0d6206b206b381b000e180d8a06db835b81afe0a4642850285820b08c7e458d98fa8317230d8c77c3ffc0f848ee7428722778425298714338219701a6e83ce184c31be15f41ea84299061c50a8899a919bd0c7f18df052c08110acf15e70710191f0c2f18fd06680338134c823923ffc419c8af60ef3215840ac807ba506b8836041e6865c0334019c0113c844e49a6266b808880658465d211e90cb20cbb04850241c0874090b033a033b80d040d0e034481a480d020691025b225b941f885a447ff82d2814cc095a106e094b82d223ffc0b588b7702de02a190a640ace056f0f76820021691196e0678068b012d912dca0e702d62478d0b780424150d040045330256c150c882e0811040042d222518128e040844ad85ac8543226a814b6856a09b319be0b49069a469ba34e90cb2065c065f033380ce0065e26990fff105381f0940ec8a37028e028e830980fff105c215840ac807ba5021081590cb806aa10292140027c40f0b4304862687ff877993ef81f4b03dd282b417fe860045f5017d80c8c7eba1c0c9f5b435702cb80e180a0718fd208802d223ffc40ee856102b201ee940ac865c0334019c026988658432f21964197c0cee0344834e812dc85444545229980b7816b2105c2a1e080085a444ab825580b5884a4081105a447ff817580ba805ac434d234dd1a748659032e032f8199c0670032f04d300f74856405831de68310051e408e48fff04d3881010ac2056403dd2681440842056432e019a00ce006aa102922279089c934c49f1011100cb08626423d21964181e0609021d019d019dc094b12dd0d1602a22299814ce478e08e4850e462fa19a00ce00686035502279089c93e20637a111018968c96023d224285174352934061a9a1ffe1de64fe7a80ecf9fc19044bdc167816740b2e1015031f90e188e1b435701ac41c0c0df304d387e583f020bff430022fa8cd7c7e58134e1f8107ff82bfc3f2c0f7747bb27aa03f3c125c03dd22cbc20b09f9d06ad8365c0da40dc7037401be015340bd603002381d0e088e0a46af81ac40d640d8a036701b501c160710035f01b70148c9fd60200210051ffe0c8f460707f8c16dc8610445b07fb50a12077e4ff90209d0828040844ab12a18200a29d811940abe442588db87ff81e3109ac061604df23129127e0d4e44b7232ec6794100511cc8b860f8002629130c88274487012e5111e0abe44278215c46dc2fa817de0b6e425c82f3c191e8b86130d0fff024c82bfc3f2c0f7747bb27e043d5007ba4fdba7e643f3c05a242c502c6c191610584300238290d6406dc052321428142e7b363f5886ae036d03818148c8bff430022fa8193c0c7e4cd88e1b847321ae41b8e06e8038602a6818fc85f605ffa2afd1c1486b2036e1eef832c8cce836021ab81c0c63f20a720bea15770dee435903828c7e416911ffe0aff04f3013c41eee8f764785a1e310c2c0c170625235291a9c8659065d81a6819e404b644b722568da8c12641ffe1f7c3bcf0cbb067904b687ff818803d4e1f4445178679c3e941f6c4fa581ee9165c0b2f063f238791ace0d873e9308e647ff814f83e9607ba4fad87d7c18fc870c435701bc81bd41f450b4505f60faa82ff916f66a7e1c0e8e0a46af81ac81bcc0dee3e910b9705cb019411c4c8e2746af81ac80dc806ea054d0abb87ff9f3e83231ea285031058847321689191c0916163f050e47ff867941ffe1f3c1dcf07ba4f541e2189f10c4b8f99a2f58f51416911a948d4e432c832ec0d340cf231330401429f07b7d16741efb459702cbc18fc870c470d2386d0e1c8e1e43570357c0d6206b206b3835ec0d880d9b036d038180dac06d9037481ac01b4c0d9a06e58361c148c8a9a082c27bf817fc8b7b0d4fa1730172e0b96055f27c00104e842804258223c11b68a1b445b026ac274c21e808b4245e0b940bf305f79d1c87ff81ee93d500f7745958165818fc8e1a46af81bd0f2ec1964199c113a148c84900286108582d22317d19dc8cf2432c832ec0d3406a806a7016b127c40c6f4607862687ff82bfc1eee8f764f5401ee93d840c7e42fb07b2d0d5c06da06f5029190b448a160286016280f189e2f0efd040146df8371c0dd00a9a055fa70441576842a14f508e64386238691c36870e43570357c0d6206b206cd81bc81bd406e906f98372c0b448a9a058fa704409140b6e45bd82dfc4c5419700c4c86aa27c505623475050e47ff8125015fe1dec1eef050e47ff818e03cb80bfe47032381d1c1486ae06af81ac80d800d9706e381ba01bce06f806c501b381c160710036e037b815340ee742688281c148c9e844f118f7687ff879d00b448b1b082c2703c142e050a03dd21df90f1885620445012a8089c9147096d08e6459d01248211e0c8f482c22db9181c0b970f2ea2af908800610445b0245d0872089a4667219a10cb2065c035401a98d3a42bfc2ce414391ffe05ca0773a13443c040a0707ff87864353e8b7f0f102162816360f764f1201ee917de077e47ff82bfc1eee9e2f03c6278d4148c86da435701b000d8c0d9606d58383820b08c3b04638249909d4888e12cf050a082c21b011b0c86ae03591abd830b012a830cc84b64950a305c19de8a57022c02b7d196c349a0ac4787a1ffe1892057f8f7782d126b1c847c3ffc1eec8aff07bba6248d1d4239920848546037c237c91be686ae06af81ac40db40dea037481c080d840dca05232168915340b1b082c21240142e055e17e50b3a029f06a7d16fe0a0704732423d1c3e87104388a1ab81abe06b206cb8379c1b6c0d9f05232124815fe059c45f79aa088c60f7682800a46828723ffc13bc0b060f85050e47ff814f83b8689d605130289c34f88ee744ef01f093b228499037c237cd3b1e06ae035881b681bd406c2070d82d19168e9a8002c806940148c87ba44d3015880efc888a0ce8a14c8daec76d43b6e049907ff867412c7e86b106f98689117141a5b0d3987ba829001478ce8414391ffe05d20df183b9d09a21d294493814580a201871466f2337d0ce08671432c832d80cb80cbe067701a241a940d5a065b834dc1aac04b644b7224fc134e0fff0ec32763c3b2207c245039d5a82ed02ebc5b741be11be686ae0358837a80d840e1b05a3253d05a3c3ffc3aea07c242ed02ebc16dc86f846f9a1ab80d6206da06f501b081c360a4645a326a005a3c169118be86200ead218e018fe0bd60637a759c168c85900e9ba2e38171e325e1bd48deb46f7254650d5c0d5f03590365c0d9c0e0a04c322ff9132e12e60b488fff0c960751c23c685ac4e9b812b012ac0b6f05a321e310efc9a9f46f5214240b940b96035711038200216911ffe0b8a04ab8256c0b901a9f43bf2102116f6082e05ff22a1917de05620f75040042d223ffc23c685ac421202ddc0b780626454322be80ac40f77459507ba87ff870140f84850e426881264e8dc2cb80bec73ce16561cf342e502fcc17dc1c33353f0fff0db58269c391e07ba42b1068e81eee9cef45178281c140c1d0b42cb02cac28d041621ffc0fff05a3237a92a3286ae032401b000e2410584246073cd0bdc0bee03bf22228089c8cce432c834680d1c0698054b82c9c2acc2ff90ca08b7b05cb1a9f87ff87344168c8dea46f5a37bd0d5c0d5f06b381c040e1806ce06dd0291939b20c7e4286028580efc878c4445012a88a4c18e017ac0bfe42e506a7d17e48b7f04cb898687ff8165816561cb845eb02ff90b941a9f45bf816f835928b1b082c23dd90d8086c1457d81ab81abe1b2a036d01c080f188a4642848bf28200a3ffc18fc8e1a470da38791abe06b106b381bb80d6006ec06c384161120c0f76456782bec39260bfe45bd86a7d17140b9705cb02bcd08cc08cb03c62209d0828112842560478d2052865c0222197582e502fcc353e8b7f357708e647ff8155838588b2f059702ca81eee8afa0e27031f90e188e1a470da1c391c3c86ae06af81ac40d640d6706bd8366c0db40dea035d01ba40d600d9a06e58361c168e8a9a082c212200914091607bb2291924b81c6445f982fbc852c100108028fff05ff22dec353e8b97055f271491316088f02848209d0f1884140204229a809584a26080288970224a10a046f470c8388086ae036001c3034a00b4746f5a357c0e20108f0d4fa172817ac2ffa1b360dea05a3a2c6c1916105845ff236190b940bef035906a7d1b340b7f35410c8e028202d1d20b08dea435706c085a3237a91bd68def43570357c1ace06c006cb8371c0dd006f8038601b380e200dba054d0704416dc8b7b05ff217d818fc8a0705232703c34fe423e0b940b97157708e6450b8124009720abf42e502fcc16dc8b7f130d0c271897050e47ff81768175e0ee745b7213440df08df3435701ac40db40dea03610386c34fc0b4645a3a164029e81a800d28029190f7489a602b101df91114044e4ce8a19a114cc0a67032e11e387ff81478147c0518051b867491ffe06200773a143909a21b5045c5017300b940b9705cb06d6836d60bfe4de502d191bd486ae05eb110387ff86e300f748b2f059702ca81eee8afa05eb1bc0832c040882002100511cc8fff063f21c311c348e1b4387238790d5c0d5f035881ac81ace0d7b06cd837a80d7406d1037481ac01b340dcb06c382d1d15341058455f2122009140f76492e06e4c098484b944c58223c104e84140204229a809e212894256078c8200a225c12fe099a0224a10a0109611ba08028fff044b815580ac41a3a07bba2f580b2c0b2b063f238691c368d5f035881ae80da206ee035801bb01eec8acf057d82bcd09e208cb03c62209d0894041404cf044a109541dfa1ffe0e06470521ab80d6406c00386037b8168c8b474d2801ee90ac41a3a07bba1658165653da0b488fff0c38a19c130da89e6032e03c2d1a6e09470b59040047ff86a7d16fe0b7b02df0279809e20f0b43c626ce930e28cde4338261b50cb2065c04a3033b8196e0408425604b687ff86bf10c701ac9458d83dd915f61b154d9501ee9165e1058436021ab81c0c1ad017fd0fff044b8158834740f7742cb041610d8086ae035c0366c13148439043fa22790828066848942197012b404ac23c70fff05a3237a91bd68dee43570357c0d6406c003630365c0e0206ce07050416117fc848c0d67826190f748bf24266045dc124c84641eef0fff0d7782d191bd48dee435701ac80e180e0a063f22ff9357605f60f7508e647ff86b600f748b2f0597031f90e18870e470f21ab80d640d6706cd837a81c0c0d9a06c382d1d17fc905845f781228852c3ffc0ac41abb0d1d02ff91eee8e06459590d985f79ac585f782cbc09720b4644c3243686f5c2d1d191e8deb46af871086cd837a8168c8b4742c806a6d1b0c86b235790d9b06cd1aa0847323ffc0ac41a3a07bba6aa418fc870c470f21ab81ace0d9b06f50361c13148b4645a3a1228cdac193817dc0b4646f5237ad0d5c0d5f06cb81b380972261a17768b6e437f21ab837c4143918be8fff063f8322c16360bfe482c23dd90bdc059607bba15f013cc04f10785a1e31182e06160625235290cb206a80356031bd27c40506192f14f811cd0b1b20b1092e024c1058824c99d08357037a85a3c1005151e854a441b010c0413c4f88313414391ffe19e507ff8698130e28cde4338213d009e20659032e03b9d309807c243c6233b823c684ac22310fff0773a3ffc33a48bae349d0bea05ffa38191c1486ae035901b000e180dee05a322d1d165e0b2e29ed0fff02b1068d434740f774d2002d191bd48dee435701ac80e180e0a0c970c7e82c802cac18fc870c435703818cba414c815f41177422201648ce8c3ffc31f88e06470521ab80d6406c006f702d19168e8b1b07bb2416115f6048c02cb045dc7bbc3ffc16dc9a0645e7818011c0c8e0a435701ac80d800dee05a322d1d1636105847bb21230165e059603dd23ddd33ce19fe07ff813d01dce87c242be06248175c45de33fa66d2315419bf31670659032e0196019bc066826990fff33d10fff0703238290d5c06b2036001c301bdc0c7e45a32164016560b2e02cc03ddd0f749058448303dd933ce19e4442f8ee7828723ffc09a23b9e1ffe053202b102bdc33ba19d14cea0ee7823921110110c047a4814a337914ae06590344854287ff8624809e81f0a1ffe66f2334e19b4470323829333a06ae035901b000e1806dc06f7031f9168c8b47464f853d0134e291a228c66ba0ba805d60b59044e4667219641a34068e054b8aaf832c865882cb105884d3858fd0c0086b106f9817a45b7411c90ac4044e444f2111086841964344c2b3c577c6591333a63f2134c0beb17ff0d4a46a7219641976069a067918bc847323ffc1c0c8704470521ab80d6206b2036001c300d7c070a036e037b8168c8b474a7a0191016360c5e082c23dd90f84848c05978247c0b2c049203dd23ddd148c857c04cf83b9d31e418920238251e410b645de21a81c120cd0113a1ffe09a705ffa17b817d40beb0c7ca1ee90efc8cce42b1022280cb20d1a034702a5c2acc14391ffe0ee74b2b0134410be18f203e1261303258192e063f21c311c348e1e43570357c1ace0d7b036d037a80db206f406c382d19168e859004d382ffd0bdc0bea05f581ee90efc85620445064d820b0859607bba2be80a64054442ad21a250cb21a3a11cc88f6048b012200b388a46446f2119850dc17d0134e2ffe080288e647ff838190e088e0a435701ac40d640d5b036001c300d7c06dc06f7031f9168c8b47432401660165c0b2b064f853d020b087ba47bba2919120c048802b102be80a6409a60238a23791eec854443bf222e8084c1892068b22228104e9177432e01050928c269c17ac1802116c41261ffe0bea05f581ee90efc888a02b1044e828723ffc13bc597e0c5c8c5e430c8306c0c1c4db60ffc0fff0c6983de81efc0f7f472381d700f2c0f4f0c6f263746e34636d0d6209a72c7f0401435801af830ac0827421882a59083c11c62bd00401447321ff83118881f021b021bc08700e5f420505ea50d6206ca0c230269c2b9a8bd70c5b8381d09500d5f0367098782d2225b9096c84a204ab85ac82f4014b80c0092b10aa90400465b819e01a6e189d4a16825b9096c84a1313d0400466f219c13130986d432c81970174e04a10677032dc096c895b081105a4433c034dc285a122c0b5905a44338261b50cb804a2069b85ac82872125030e2918c43382464ca16c1005310c8a4e052783d781ece53f60ffc187f45b503f3d2afa9879435887048473261d030f286b1037b050d8b3b410050d6006be06e306158a6a41ff81d8e14310ed30472428721250125411ea19bc8670432c8197019dc0d370a16896e82872275c141604aa025b233b90cb20680068381350272443c0386436a80e0c0c1f137f0cfb432c8cee8ab38401835703818ae6c17d818fc870c4a83a1ab8165e0dea168d0fff0a3c87c285d707ee85d70ef28c22a38dd0a00577a3082183f078b22eb876f43b6d175c3aaa307a947b0fc517f444d38217cc1cc50983f0c2eb8c1bc6070473416910ba805d602d621a690cb20cee0c05823992b9a8bd70280038191c0e8e0a43570357c0d6406c006cb81c301b1406ce036e02919302c078442860285c18fc848242c6022d882fc2399131604b904c321311127e087e04b5a12090954050a0f2508e642872275c0f2495cd45eb814001c0c8e07470521ab81abe06b203600365c0d9c06dc0523214280a120482425c821f82624317d0eec0770038c03ba91dd68ef749e50507127c0069a469ba34e90cb2065c065f033380d240d4a033801aa80cbc13e209a601dd12b9a8e064703a38290d5c0d5f035901b000d8c070c0388037b82f8e0c7e463f814080b1805ea0637a5ef0647c239918be86480597031bd20ca060802412189125b206161dbf0c27060706248200a23990ffc0fff04d705ea108a408a6074323a792f588b060753a2eb839c423790d7c86b1038215cd87ff854782f12178a0b9285ce40ffc0fff0bcc83de81efe8e4703ae01e581e9e597e1dcc08e643ff05e4911fe04800b468e5f875501ff81de68ef7477701dc4b2b419380c98435e160c3bde11cc85a443ff03ffc2e788af6057f82c181fb48e67039a03d2c0f4c07e103f103f580fdc07c243e8a17500bac085f02d621a691a6e8d3a432c81970197c0cce0349019c00d54065e09a601f292b9a8e064703a38290d5c0d5f035901b000d8c06e8070701c301b9c0e0b0388037b82e96858c02f501689165e048242820323d0c2085c220bd08e6462fa31f90c900b2e02fb031bd20ca060c024124b642d7c8a1a0881a2e7861f43ffc2e4a1736463b818f02d461f060ffc0fff0b9721c881e540f4f47af057b47b541ff82cd0972244f5038f80eb00f3703d0a59587a5c1ff816ce15f81f9f15ca0af4171d830022ffd0bd058f60b4887fe0b5185a341cbc0e5f03b483ee81fb4903f0b5c817500bac085f02d621a691a6e8d3a432c81970197c0cce0349019c00cbc134c07c7a5bec168c8b47459782cb80b18150718fd0401447321ff81bd48deb437b21ab81abe06b106ad81b001b7e06e80386037380d7c070a062f218b9181c16cd063f232680c300c2f032603ead16dc85c002e103e7915ee16d5024125af914f488570204915c8200a2399163410cb0555a209d121c108808e308e643ff031fc19140c1a07cf258f416dc8b9e030d03ead15ee16be024122418b14c11c909180b2f023d24b602b04100511cc9577447b05a94168e8deb437b2543d1abe06b106bb837180e14062e4b5302db9173c1435151f052e2cff040142c6168c8200a239918140e6603f7255fd21ae87084384a1c291c2e86ae06af81ac41ace06c006bb81bd81afe0b47458d059d0241459c0ae6c5a10168c8deb4a87a59fd1abe041e06bb845c847321660123e0c7e49e995a886f5a1bd92a1e8d5f0358835dc1b8c045c42188a96836101bd881cc247c11bc8470420c845c870321c111c14901a435701ac40d64165e0e6907fe07ff83de81efc0f7f43e08391c0eb807960b2b07c2838601c281bdc0c5e431722d19168e8c9a2c5508e644d3858fd0d62070a062f259091c0c8e0a4b1ca1ab80d640a06064501b000e180dee0241231f90b302d1a0c008bff42f4963d837b051b05a3c37cc0e140b6e45cd062e870321c111c1486ae035881ac80e18070a036e037b818bc8a4645a322d1d193e064418fd047244732169118be87fe0ae5057782bc215e80afd01fb01cbc0fba07e783f690ba805d602d6234dd0cb806700355011e918de848c03240541c18fc858c05ed82d1d1bd48deb43570357c0d800d8a036f037380e2004824647a21f8122e8c1a0555a1168298457b516ce0fd645ad818e42afa8e0743822357c0d620e0b03850184462f457350e08901a435881c28abfc1ff80f4489a705eb84c150c0095c20db915d443ac81e70ae0c100511cc87fe021b021bc1cbe89a705eb81801296613120ffc15d003b483ee8ae0c56b02b98876c286309a7258515c147df157b847321ff8161e0fbb45a3a269ca7dc37b90c0086b21c1508e64abd223e8091808f60ad282d19168e8598048f816302b5086ae036001c302b5695ac063f255fd134e130e0e1509a729a307fe03f603f3c806c35d81af614bb28330472462fa1ff81bd48deb437b237b92a1e86ae06af81ac40d6406f80386035dc1b8c070a0705055fc2b000e5e07e783f6908f48c5e4317219c5197c0d560637a192018fc8c1a05b721171173c0a5e151f157d2af70604062f07ee82f102f185fd4269ca58c556d2aee89a729df0401447325590168e8dea437b2543d0d5c06b106ad81b000d7c0dc6024121168104e843002a52215c2384100511cc8b1a024121b010d8486ae035885288a0cc1ff80fd807a207e783f692a0e103f0a9b031f92a960b464806a32680d80862e435707088200a23991bd48deb437b2543d0d5c0d5f03588356c0d800e0b06e301c2809048c5e422d0209d0c22843002970a968200a23990b180bdb05a3a37a91bd686f64a87a1ab81abe06b106ad81b000e200dc602412323d08b40c1a0413a2db9086005380a95050e43ff0276c28681511234f0dea46f7a1ab81ace070c06dd031f9140e291a134e53fe110e265a08028dea437b21ab80d620d5b035f05284238c23990e188e1e43570359c1bd40d8729ad0b1a090514810a3d149f8547a4f00371437b90d640e0a25850492064f84161163631fa11cc8c8e048b031f90b3041620eb207a007a504c150db48db7436e236e90d5c06b103590359c0df00dc60705037bc0c008bff45a3a17a00aa20b6e45cd8a8f8360037b809048b1a168f082742188297854b423990bc4072e0300238191c0e8704470521ab81abe06b1035901b001aee06be06f702d19168e8b1a02412247c08e088de4218845c838621ab8703424fc17ae0987430021b391abe381e0802901a081f8180117fe85e802f502db90be80c7e43862386d0d5c06b109dd21ac008600431104f14320a13051e528f60bae0a0e23bc80ee20ef6038c83aa80e3013ca034d234dd1a74903f080d019640cb80cbe030022ffd199c0670032f017a026980b6e45f50774857b02bfc28748c170a1905098a3bc2eb877742eb877343ffc175c3b9e0800847242872317d175c0ba605d5050711dd6871809e51465837b051245a341209118c209e18fc8d8746b38e1e834d234d91a6e869c469d21964196c065c065d832f80ce806820685835280cc20676033801aa80d02065e03122309c0c2c0c6f44d5013f0145c944528490704070d8180128722ffe09b284580457810211294847a445f829a80882140e04af884a85d70eea86459437848f848283270c7e85878b47820f045c8a0e250a9175c1dc2134e0bd7080d06008221099682d222e9c175616b21a6e865c035504f89175c1dda23281aaa0d34869c432c832ec0d04068104d504d8832c869a82d222e98175416b2080288e646bb035ec0dc40dea0238a2a59168e841e0244045c82d222ea8279405ac434d234dd1a748659032e032f80ce40cf7033801aa80cbc040042392143918be8a0e050f0283c21a6847a4637a1108098c0b16043b8102109788416090d047242872317d145c89fa04fd811e918de888703248226912ec132a0a1c921918bf050e44eb02778144c0a27028a0287c13be04ec04ed818880c42077227a306ae0e1908b609050754038c039bc9e6c4ebc63f44f289da41ab80df02dba080085a445d302ea8085c085e02d6210211a748cbe0cbd0dc6435701ac40d80070c037b100d8371037a81c0c0a9645a3a154430042e9817544eba0c008bff42f4017d05b7416910ffc05ac434d234d91a6e8d3a432c832d80cb80cbe0667019a40d2406a206ad019c00d54065e098904d181cde13910779a3ff827268caf1ddf0ffe09c78eef823924c5862fc1c6409324e260c008bff42f5017d863f423991ffe131842c40164027043b9e17d42dba0ee20ee6077903bd80e700eaa03b803b7926980774459782cb8134e13694357038180c008bff42f4017a817d40c7e45b72386d0d6237ce08e488e6462fa1ff80d80070c0241231f9120c0501045b02c6818fe05ea023d231bd0c008c974703a4bd05f3423990d80070c0241231f9163405ea030024ac45534100108e48562090b811392638227a0ffc0ffe07ff81584089c889e499e21d090e948acb0e9d0472462fa4ca1262c0400423921ff81ffe132f03d083dfd158c131d1f1f0400423923ffc0ac80acb079584c743dd4100108e487fe07ff03ffc0fc88f3a03ec03ded158e0f8b490b811100810843a08f508ca104f0e6f098111a88585130c883f0c7e857f81198880c100108e48867021a089a835881c10961411c918be8586047502b6d0ad88a5708b308e644f7813e052343ffc0ee20ee743bb03bb81dec0719039c01c600ee00edf476f21264134e4bbe110e0d5f044d236280872245e11cc92d60961a1ab80d8006c6096c81209116c10654280837ad1bdc8d5f035901b501c160e0a0270a1801190e05c0183f12d008e5044009650472823924b0d0d5c06c0036304b15091808c702850249908f484400227222690a80090b04838adf847324b042414381817ae1802116c1065428082c681bd68dee46af81ac81b140e0a048ba1304300417a80b18060045552431c703c2858187405f40ca10bff42fa0c7e860f0c8f87ff0eef83602361d0d5c0d6706f5038780b448cab18fd040042392143924b80408453501108252e84940473927382d22467422ee1210092a121882d2248d80b58860a052b03129150e8d4e465d8d178287216910ffc11184677233c919e68659065d832f80d34069e0350835380d180a87452b016b1185405c94625a19485f3c100124b804084535022fc0882084a4330219850cc48cc6432c832d80cb80cbb066701a241a6c1251469581139150e8b26203f050e462fa1961196e918d432c81970184e48a20cb80d16069b919082392143918be8fff0665019a00d0c06aa02272226918de843c46530182013f606264517235291a9c891a032c832ec1a4e069a068b8407c543c32ec6a741a691a6c8659065b01a241a9406940543a31290ad22b9e094425ba18de8ca604fd8a2e86a501aa818de8ca623b704004210888b82872317d1a0e8684432c832d81a9406a90625a19488304110890ac1588110c113a0a1c87fe067b033f81a8c443a08e4850e42d22317d0ffc0fff05a5014d0185411f1432e019a00ce00cf6067f01a800d540d5708698226908f4896f02f30242c121404c944c7a2f780a220c6f43040c8682872317d1ffc0d160695034f80d4c0a8742e4a312d18948bde0653015a4875410010b488cb7033c034dc0810896e425205ac8304062683ff0ef382002100508e4850e462fa12b81416095e020421050104e8d5b46af21ac10d5c0d5f0358837a81b1c0e1b02d1224990b14058c0220031f90c9011b0023d210e8115c11a646672333d0cb20cb60354042b119cc0c6f44ff048682d2233790ce08659032e035281a6e117d189507fe05d70ef38200a105008740827444d2357908800d5f06c709268239214390b48892a08c6211e9174c0baa0338216b10cb834de0a680a57150f0a87452b05ac82690f0788be050e8239214390b48892a028b011e919bc8670432c819701a940d370625a18991854060a0b5906584851219640ca40d4a189705620299045ad110c044e42a2219a10cb8345a187413aa14f48b9e05cb90d78200211c90ac4053202a221a251a2c8659032e0196019bc06680204211e90874227a08028b4646f5237ad0dec86ae06af81ac40d8c06e80386035dc0d7c114504932212c2202846e44f3045c888c211390cf0865c0cd1050e462fa1ff81414050a050b828680a3007904783a31f908e084d0063f842201de68f8f4255015881114044e46672196419f606a804cb217c0637c2379221211c20800856205d70446119dc86784679a19640cb80cbe032c019a00d1804084227210882a242eb825b414390ffc0cee433c219640cb8067a067d81a8421a6096f04c7a1325141e17c60802841902360209d168c90f01ab7070c038910cc85a3211c10dec86b10d7d0560487aa2bfc08c80b464493237a90d5c1b1a21de8a7a446b836fd168c86ae1bd505604493229e91b1e86b10dc305714637a16510d528cb60d33040042d2219600d000d07034d0102109a805ac445d830ac4e54357c36741ab80e1831fa168c862e437b21ac4385411c90cd00670219f087708f5047a443b889a8447092683280c7e8832a21ec1bd68aab46af8dce83602361d0d5c0d6706f50387c1c3c05a2463f228e8847c23991ab690b60d6108e6437c237cd0d5c06b106f501b0884941005085804290ac10a2f050b013584df41ff80cf40cfb0350825bc0be2132a0a602aae0972131208f4865919bd0c5f432c232dd0cb2065c06a501aa81894860818df08e6437421ba50d5c0d5f06f501b0420ca120a0d5c0dea20ff0b7b02df0c8f85bf82e585b74100510f6083b122f040144258213c2b041005112e0abb455fa10a8224c17a05b7412645a34285852342afd1576888e05cf02bac53d417a0153c0b6e45cf0abb82240285c4cf416891c1486b21bdd06b207050bfe88358c7e82980aa6838621ab81c0c0bd717fd0abb45970c7e824c02c682d14239909f009f313350ca618df087e122f087e1557058c18fd04014473221b808702afe11cc8fff072383a182414143063f423991e5e0e4a03a2048283ab22fbc75dc10010ffc076803da04088200a225c11bc8471448ba2328083010ca176c05d816dd0562206306f846f9a1ab80d620dea03610386c806c100108e48ffe03b203ce81ebe07d820470c5f47ff02bd815fe0f5742b922b9d0c9416520800847247ff83adc1e560f4e023d210210ce0865c196f05a4453f029580ae88c2a0b590e06470521ab80d6406c00386037b8806c2bd815fe07d247cba15c914fc2b6a11cc8b4645a3a163016340c7e42cc04828200211c90cb00cde020423c981eb411ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18955 23050 == neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18955 23050 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 8 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scStep1C 10 (by decide))⟩⟩, ⟨(sz.scIncC 10 1 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125)) (b8 : f 8 = true) (b36 : f 36 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b86 : f 86 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 73, 153, 168, 173, 193, 212, 227, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 36 ||| neg 76 ||| pos 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b76 b84 b86 b96 b106 b113 b125

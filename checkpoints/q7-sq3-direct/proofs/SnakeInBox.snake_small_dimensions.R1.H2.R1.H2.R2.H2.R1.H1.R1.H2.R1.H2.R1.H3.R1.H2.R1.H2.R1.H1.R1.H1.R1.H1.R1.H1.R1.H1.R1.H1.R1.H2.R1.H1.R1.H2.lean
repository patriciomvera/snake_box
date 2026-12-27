import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 20342374506501))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 21442020368391) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96217938911367))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 26939175854093) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 101715094446217))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))) (.fork (leaf 57727112241189) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (leaf 130303739125901) (.fork (leaf 130304812884133) (leaf 130303739076749)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 25841409253391))) (.fork (leaf 61026049810471) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 105015642742935) (leaf 135802505322647)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 51132458688525) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109789777520525452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 117112149942421) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))) (.fork (leaf 16309379299) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (.fork (leaf 132507057856721) (leaf 132507057660081))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14362001427) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691))) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 14227824724) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10010bd88fff2cab16655b74c899a04cd813381d6c075c03bb03bbc1e76079e03d303d381ea40f5307ab21eb01eb40f476d9981e8914e45995461b16ea4611955f20ac2119d512184f08200217b11ffe59562dbea2b7c0ae00eca03b301df81dfe07a107cd01f381f6e07dc07dd81f781f7e87e103f101f69b6660fb36ccaa29c8186c5995469502c5d1b4e8daa46d5a34cc0d380d3b035601bd01b8e0de608ced74787ff96558b6d88a7f03b203bec1e7c07d207d381f501f568faf03e836db909916ccab6605b2c1f3d0fff2db383fe81fd40ff2b511066c6cd096d850ce80eda0785d74c833636558b6948c7b067303b880ee40f13078b03d6c0fb00ff607edb6ccc1fa4d995469516c7c4b808de2469981ab0233b6cca1276866c6cab16655b51085d405d503b580ed80f07078503d3c1f4c0fe707f703f59b6660fcb453911c91b32a8d2a02b0cd0bad985b1caccaa34aaa67c2b781f740fbe2b915995849da19b1b638854002a083b180ef80f3b07cd03e9c1f5c5b1f02645b1e85395995accaa34aac46417b10cd8d995466396ae0b5ee8be702fa02fa80c480c4a0313019d01db40f0b02f7033781e56da2044c7829cc0a200516051503d9d086c31f82d7fa185a0a156558b32a8d2a138229c4c63e40d330b64b1d0849da19b1b32a8d2a2d70a175017540ed6078381e981f6e07f603ca36865131e0a7302880145817a687b246e3a10dad43c17b1b32a8d2a2d6a22fac0bec0ee2078983cbdb432898f053981442d4ac1001b57e5acd2d63a20481dd4898fb33159954759a263c14e659954663c45baccab68650a200516053901320b1244155b32b5995475b03c69131e0a732ccaa331ebe0412480ba25a7f428802b680ad405160515168e4b50c5aa5475b01dd80f4c07ac0799a1e690990089aa8a75aa26ccaa331e8a2c1001b53c880f07715a8882f636655b5288beb07898132014e45995469515d192e0410010bd8da88456f815c015c40ae303bf017c8b32a8d2a2ba9944382645998834e327482f6219b10be80bea03120312c0ce9635e0bd8da7a45f503b681e1768820990093b4336369bd0ba80baa076b03c1c0f4c0fb703fb59e38200224edb32a8d2a2d1e81184b4c6880e04078221c08880ee29a6f040042f6368651026099b026702678133e07ac04038202c0be00be62ccaa276814e405142d25a2d4cb47e0f4a6d2622169150d6906ce2d68fc1e94da44442d09cfc2cd0b2b694314364429e15f490c2c308c09e159954695588782002102010240f13b46f1017539f9441accaa34a81dd485d12b9796655198e0d2a2abd366551a540b532c4f160e58bf610174a20a29d8ae880ef74783219580bc13a2a0bd8866c6d0ca17d00c480c4b033a5734accab67dd0f9c0fb703f0967f409905a0f03c8a29ce234c1744b32a8cc7069515cbcb0e8d995469501858202e9441429e029d81efc8f8e525a15d41478a1bd210b404c82ccaa34a8ae5e05148af5093b4336366551a5459ca42ea02ea80fec04c805e9a1b891b8e8d33034e034c81b960d720379166551a5563860f2885d12ccaa34a8ae5e59d4442d014500bd486e24372234cc1a760d32035248ecace816655198e0d2ab0fd599546638405d2882853c053b5285accca1320b32a8d2a2b97d9a7824f23369b32a8cc72bbe34b0ca5cc08fa029e151a92e9c550c222125104a850546e070d2386d0e1c8a96054b815301be60df6037e012b10cf8872403940393ea29424edb32a8d2a12e0237894bee1bca174e0ed703c203d380fa407dc03fa03fbc87436656b32a8cc70695575dacbf21248131e570e2b85962901ffe05382cc383fe80f100fbf07f503fcac4753674ae2a54732a3915c30a8e24cd2021b12292247d65541ffe59562caf83fe81ff6077003c403c481eac0f5707d581f581f7e07e007f503fac1fe40ff307ed21ff91e5c85d20264151bda8e8b2224753a1bf01bee166899b54d9d268283ec80ff00ffe03c603fdc1f8e07ae9a210b5eb2a70eb702644d7487ff9642d1a4c0d27034a034a80ab8056002b102b18a8fa570b2c5215c38b2768eee03bc03cfc0f420f4f03d401ea81eae8f5bb1090fff2c86964dda8e23fcab264d7152a39951c8ae1951c21ffe0ffa07fd81e201e2407d607df83fa81fd607fe6315058857ece546f437a237a91a660d3606dd81b880d64591726c43336c1e5c8b9f146d8fe287ff81738174c0fe247972fb2195fa8bcf25ac92d6990043ffc9e3c3fce1276866c47ff963e90a800541076301df01e760f3e07cd03e9c1f568fae2c7da1322c46d34147d9424ed0cd88fff2c702175017540ed6078381e981e9e0fb707f303fa90fec04c82a39a2f4d0dc48dc7469981a701a640dcb06b901bc80a293a7ab1aa8abf02f6219b1ae5e85f405f50189018960eda0785d7348264010011ffe58ca4204020481ddc0f0b03c423c4cb0ff5c5612768fff2c5ca3b881eb60ffa6a39297011bc486f2469981a700d580dc705eba2f591766527e0800d8b3440983ad81ea45893ae170fff2c51951f4b14858ac07df83fca66cd62990ef00f3f03d081ea00f556212a8e2570c99b30eb79ae905ec4663962750be80edaae9958912cd104006c4d2203ebae410010bd8d841456f82b8815c60bdf29990cc7b08344690f2306fe6ba9237faa36410da66fd5cbc0a2816fa55d90aead3f401b324968308c1a20d6728200a2f6909a004d102694e8c8663d75dac3ca3be80f3c07ce07d3579fac3a22e9c0f080f4e03ee579fabfc96178b0d8586f534f8fb384ed15d75af8e1e8a1e0e07a607db8b2591f9686e246e3a34cc0d380d3206e5836a86478462d833909da049da19b1b01e584442ea02ea8175607a6164b21b891b8c8dc766a4a34cc1a6c069c06d9036bc657885ec6c2289aad17fc06000b3957600bd904006baf160dc080085ec4597155e94968308c1a208267eb86c2d4c421d03ea080085ec4597155e94968308c1a208266c099c099e04cf8201c101605f005f303cd9ace40f4a42e60612d0dc48dc64699834d80d5806be2be0212480a780461047d14b98a586550c028a111092e9c079a5f9402a5a9d1410010bd88adf02b802b8815c6077e07db82f7c0be40f7e428a105f9086c0791429e053310ba21443456702b4c15b7571a080085ec451b02768aee457cf456f815c015c40ae305f701df84d3e0fb3525a15f440fb4984b4371237191b8e8d33069b01a700de80daf028a105f9086c079142e895f481f6cd7576baa02a3c199e866644ef575182df53f68323017608bb55e49af8c57c82bcfa1e890a28086f611f0780428a468c85a988438af7657c02bcfb1234775410010bd8899b02671124478d410010bd8c0fa2bd015ea51336099f03bb03d291e8ec88b5fd8a1a700dc48d8f0379034cc0de958420cd8d79f478321e099a840646195e21a701b8f3016173d227a0a28574626ac234c91a6e869e469981a701a7c06e206f581ba057235d1eaef6d57a4200217b1133604ce04cf0267c0eec08070405817c017cc24b418460d104ace4570707a523d1d0b98564c424954018200217b1aaf4899b026701dd80f44b08c061b557c849da17b10cd88baa05d581e981f6e2c9666a4a1b891b8e8d33034e036c81b9632bc464582fbd18340c170b4d04080597557a8597010011276880e04a7557a8336219d9194e418a892619b210b456e645eb17d60caccd060cd88ccf466721910fda417b10cd88bea03120312eb9a5349c667c37893f4103d215ae0acf138715cf8928aabad2cd11017539f839f90e848df306ff038680e280e62037f45788264014501276c8c465711f47ab93a26681d6e0eee079f01e841e9e0f5b86d10fff2b9181e201fd55c5214e55c761d960efe03d003e6c1f8d0e86a8e6570b2b87135d0a8e44cd203c603f1e688533483c643ffc1ff40edf07ab03eac1f7f0da21fff5202ae0e3d1e99a43f1e1ffe099a07ab333483d7410010bd88fff040982668133604ce04cf03ad80eb80eef03cf01e801e9c0f5307ab23d68100e080b02f802f98ace40f4a42ec02f5d0dc48dc646e5234cc1a6c0d3e06a701ab00d9006d206d9036dc0dd80ddf037a01be01a960d5f035f036381b5e06de06eb837bc1b3c163b0539024ed0cd8d5fc223283c69ad5606766b5c22aec0ab404f045e315b050ca80664048902d9d095d116212768a5703462244888b0895f02a40232d0b4912a61276866c47ff81450158ea7330345012a10ccc844c04f98258d18af59ce1276866c466d23ffc19b60cfa06438ca6c0ccc8ccf5825016c916ce8f334329032d90c2c07a2458582e78acee0a3e1100a3cd908ec8c5202cc02a580a78093e04878630414ac879a431a02a7c156e05a644efa2efc10b4567e2a1404014439e19f219b48adb0861a389d64148dfe031b4602855d82a3c1526545413bf0b63167d23ae6a2e1222d0dc48dc646e521a701a660d36069f01a980d500d8f06c981b440db80dbe0370837780d5806c106cb836c80dd80d5f035f01b281b5e0dd706f783678ac0485d8053915819ac1656102b259119478d412481276866c6b1481999190e067642f081450ac62d63942d801711121c8973049f0232d1134152a1276d63402542152911347ad21ffe044c02a420e8849da2b1d4e6604a84487011300b888b6212c7066c4653819900cec893b428a099edac2a0ac75100b586d127c044c23400aaa849da12a1a8a8097705b522cdc465c15681526545405b3a170222c419b10c8c0666451f2329e74fc19b10cac0666452ba321e446c19b1199e8cce4643c15887a3a16b0aaf60f1a4539157c90a200516051503ccd0f34889a04f9a232d0ab408b24e77093b4336355f10c2c0c3603d122bbc0ba20514133da2168ab1a85e02ad803cd911f4053c0c5e156fc158e8a9f24a015758894686665f78212e819f751560cd88ca7032b019900cec879c594d83ccd152c55c64861a1c411be60e1a20d4212310d1551a91c34870e46f981bf00ea40e5a49cf066c42ad156cd194e067642ed033fc15260b3e622c211880b8506660cd88666467f3ef08200a19b1146c559203ce229d83178559842ad02a3c151c06766a30311611a240c67047f82e190f349f1002bf02aac0b288af69d61093b428f228f911dc8664049f545d8336219580ccc8a574322488da2e28a0f018f4863c4629155f41e668c5e26a92316c822a0a76029e01e690f38cec11e6d089a13ed051409e10a7388cb54cf2abb23adc1ddd0da21ffe5572076f81e221b4555bd110c0eb286d109da2a35b5594a9cc4368446b03be81dfc078403c35563877181e2a1b455398aac08a729a4d0400449db0e8511ae046c046d020281e0c8a7226ac81e090b98554d428b028a81de4877a444d0116a69ad53b00a284d631f6d8ae4412540eea6a8b9547510b4273f0b34210f81be486fa46fba37e91be60df6037e037ec1c340e33071f81cb01d560e52038903a9c0e4c10c3080295130aa0c8ef6422d11dbd0ef4d4fb22da1512569a08ef74545837ad9bc8869c0655ce9ba97305104aa0c9017022d154303bd429d80a780ef7477b2c885a8788de242a9034cca81c06f469a152c32a00a85280a7808fa2a1f52f7a69aa22681de4d4fb05ebad3410b3406f66a71234ec1af427aa0dc48dc766a4a34cc0d3806f4195e335f488fa0ef7477b229d811f40a962a1ec442aa340fb6c12540eea44cb821fea68410011276888702224d3782f622f5969a08bc606f5337911a6c06c206d3036cc1bb406f02a6882d3d182e0cb6480c44aaa24c85ecaa355426849da1628a99284a604a703b8aa35c24ed0cd8d48c2a46a29c8186c54bd42a0015041f5c086f028a2bab8200217b10cd8d490431f031fc0c800ce6078982f7817c625c0582509b7c1bc48de34379237991bce8d33069b01a701a760d3e06990352c1ad40d8e06e3836ac1aae462c05eba96600b1c8b1b45db015d0081488ee04238c10d13c68abb05132c23a6bda3c1ca8f2b25aa90952261e7c0f4f07adcd6b87ff83fe80f100fab07f54d78aa39951c899a40fb2a8d70f3e07d5b33487d9410051ffe081b275487708371234cc1a640dcb2316241382e94f26a66907f8a6690ffea6690ff7a1b2cb96a67d4cdd8739b341039d41d0880bc276a6cdc14f011f424ea1c348e1e46f9837ec1be40e7e07330405e27fc19b10cec8ca77e57090e894706f446f7234cc1a7c06e20357046751d74413c59f519682004d106340439e81d1c074a13c381468a86550b211f421dd42b24442824f233690adc85580557819f18b7a84ac462f0994599aa5b8a152d110a11f50d6664428de246f1a34cc1a6c06c806e581bd01bde4d860a590bda45e70327c149485244607224c85ed22fd919b49a0c0cf907524ba6116ba9fb22d58202e8e7e43a021d0999d00df3037e037f81bfe0e0b0384038681c660e62073981c480dfc046a675f8868911ec047c1157066c4371237191b8e8d33069b01a701b9606f406f7819d99b0c06449d1f53f6462383b6c0f0c07d403ef03f9c1fec04c827b7a34aa78f48450a58652c42973116b4a79a0514026414f8808c253db29c6145141ede07ba03de03db80f340f7a43bd538d8282011843e9c53cb28a294f6ca2fb4f460800893b44438111011140ebf475d2232d0a8c09a72e3d53a9453b05104a7810d9214e40a6e1f1705ec4336218f80c800f6b43e2322311134045a06c724114465d4ef0a77a0ef2a74553b231b3040042f622b7c0ae00ae2057181df80be40fc74695143d8200217b11336099e079b21168113405460b8f08cb8fa98d6f0a7401f5929d134e58a73063661e660f6230c105340fac94e681e660f6229c687b6a9cb14e411efcd3941f1d0f3643ce211681134054602a84659a9c6865e93a801f321a550d9e17b4850410a514bdd0a680aca0567829d8a61250420baab4ca9103c0af6023e016510afc058605fb34cbd1be60e0e071b038ec0e4409d7027b086551434c50c4318831bc08ac045e467d01938122e21a2470da37d80e740e8705bda303d175e09a60264010011276d28529a92221c094c0eda077103afd0ec29ee41d75517d2964a17b10cd8d34129a5a17d299d54d1ca67a8d2a03d71f658200217b115c407e10f9da410c8cd4100108100f0b0fea0ef682f6219b1a66c8bea031203e1946a03e4e0bd8d33342fb1fada99823cd93dc61e729b3c7d961bfe0e1a038a039cc0e78861208028bda4207237c90df48df746f9837d80df80e3307430383c1c6e0e46073b81c781d4e09ba027b14c480b28857a05fb231ad0c7c2f6919b48586058f02fd9430e8c6f031b08034607c1005102c0b0e048d01651a5ca8e7e473fafbd91be60df60635818d81c340e77074d819883ecc868a08028bda4a2090d919abaa17a470d22058161c091a06f981651a5ca857a02b202fd918d6953e15ae6332093c8bda62d6885280b28857a05fb231ac13a452d24565086b17e0026ea445d837cc09588e1a047b21a2a6aea85750e1c8df3037e086f14aaa8bbb047b3ef4877903ccc1ed60f6207b3c92984f7d2b385ed22b6c15ac09970861a510431784364438825d2942f48df30587024680b28857a8b6d52b145ab45c98200b45d0a0fa8504277b214d015ae0aca0567829f814ec504210a505d55a4ca040e46f921be91bee8df306fb01bf01c3407140719838fc0e6c0e73074303a481d560e0f0717038dc1c8c0e77075781c480e3c0ea7026414a14a4e08ec6a4b1093b43362175017540ed6078381e981f6e0fe603fb01fe10a2807c147c9234a80bd486e246e3a34cc0d380d329d350400449db4961101c080f0443811101db40ee226ba234aa69ac127917b48af6023e13fcd0b288df302c313cc917ec8952048b8316e7dcc10011276849e45ed21450a2fa520c42040204808d808da078583c4c0f188ef7477b234a8a45689170497883bc0958845e02ca215e817ecceee0635812e1143ec5bd45d7813802c7a8bbf02f521b891b8c8d33069b01b201b9606f406f79361852d417b117b48cda50d133b0d41ce857e02c3081ed17eca1875009a115817ee0c5b0303018d81314867c45df833e81a1e8baf02f521b891a6606c806e58c9e017de84e414b55206469503fdc1ffc0fc703d749298200217b117b48cda68e9a2b7c0ae00ae207dd81f848af4a07b422b022cc08c451e310d133b0d9f4c20e748a0026290b0c067c62dea171817ec8cfa0327018c416ec919a45d7834cc1b5c2cea1276849e448b824bc41de04ac42ca225680af404a844df13bb80d588a0746998314a6b24127917b4d1b1448b824bc41de04ac42ca215c80af40bf66777031ac0970c5bd45d7858f5177e05ea4371237190dc88d33069b034ec1a6406ac06d781a903e7e51b30fa3c67e83d613d0479b410010bd88bda466d2868911be08f62761a755d12e420e742c302fd9430ea013462d81818142e063604d3026290cf88bbf0687a2ebc0bd486e246e32371d0dc88d33069b01a701a760d3206a701b200de80d8e06b901a903e4e090f1333a1338133e0f5203d603cd90f3887ae4fdc051e83be03cec1f340fb26228a34a83e8e96fa4e6b8d328200a2f6919b4883a040b02c3812344f9927c614569159e0ad302b202a6ca06c98bc0866135750cf88594470d22f280af40df305fb23ab8b1ec24ed0cd8d109429a029f814ec5145289c215000a820a8607d923db90f8c8d2a02640144808b40ac7480c2a114366424ed0cd885d405d503b581e0e07a607db81fe10a280f72469501320fa0c13200bd8866c68891448d0be80bea062503c2c0f748f93428901168204686c14361234cc1a6c06a2034d07d1c233417b10cd8d0ef45f5817d818fc0640078983ff90f788f964695013840aa0444e452bb3b00fa3c1001127688870222022280ebc8761480c21448fa2c2f6931784d0008661357531984eac42b73166c0b288e1a470da15e81be60df605fb238ec1cac0e7603a201c680e4009ee191b9405d0c282e5e0a680a7e053b1438d1a54055c02af015881f8e07ae03c60d8f6686410010bd8d0bf42b802b8817dc077e07bf23dbd1f1c8512022d013840aa018de4bb9924f41a6606a203660232d3236844c054791260169c8db3436d236d91a6c069c069f035681bd406a8036216c3a85e81dea7f7410011276d0b44204011b011b40ef74c60a1168c65524a5080085ec44cf0267c0f38845a2852a406112e40d86434e01aa01b26090f31830400424f217b117b4a0cb02ca215e817ecd08246f981c081c1c0710073b022fc0958842c447b0185043448b96470da2dac1bec0e2a025c22248a106899e03ce2145008b408cb4f06101882889862824f23868434488f618f41d57a7f6141e0a0f28a7b7d5f5041a0d50cda456781590153650364866135750cf88917070d22f281be60e0e038b40db824f22f6919b4d042282322548122e504d457b011f09fe6a1a246f981c391c3c8e0e038b03a3c0ea406fc06fd822f8200a074a0733045000b28867c42c31ac68200a10391be48df746f981bf04c9e755e0802cec3281e9404020751c8a7f8429d812364ea822cdceac86f927f691be60a7e053b03868a064868a093c8acf054d05d3825641005093ccff0280801039653a8df2437d237dd656c8df306fb01bf01c660e3f0731039cc1c6e0e8a038f03a9c09d409ee0cf3225b8a02e857a21f10bda466d22fd9137c05860280a317a7fa4127917b48cda457b13fcd1be60710071b038ec0e8807520256213a813dc100502290824d136e0bf642c305f700b2890144731a37d80e4042154c4a031bd052c2f691cc420548b830e7e4f4dcfc983cd136787bd41005093c8620061f0405d1cfc874043a1333511be606fc06ff02b3c1c340e3f0731039cc0e980712038f01bf813dc040e457b011f043448917025621148140c9894063901940164c8b8f16f50401473f21d050e848df306fd837f81bfe0e1a038a039cc0e78074c073901bf84340103a08f809b710d1317051c368df306fb038380e2c0e36071d81c880e40164b44eb886550a0285c6050b898a8200a2f690af40af605fb2103918d606fa62dea37d8197e0bca07578692a7c513e309f289f18453f214a85ed22ca90b28857a27b722fd9155e08bb43594cd44567a0c0824f23369187c1017473f239fd0e80ccd446f9837d80df80acf0705838681c660e3f071701c481d4e21a244df023d808a804ac4503a22ec228082521ea73c8a093c8bda466d33d491be60e0b070d038cc1c7e21a266aea26f811ec0acf025621150418007114713a281d17ec8df606ff031bc18bc09d2074503aa9052c127917b487100391039d81cf60e7e03a201d4809588bf6480282a6818d609d2276bb0e45084d3cf468824cd203d74eef853793c7c9dec8acf053b13cc91be60e1a10d133c9d478a1ab20802849e46f901c401cfc075207570103909588af602294ef4847fcf2187ff81ff914fc199699f54d9e9e3d4f1d278e23d4e1b3d33483fe43d6a1b3c10011276849e42f623ffc9252899b02670267c1eac879c44ed014509dec8acf053f0c23009e0861610a513be80950895a025621c410e248df3037e037fc1c340714073981cf00e993b7611660551052b25f78c6fc5104202e8016202e10051049a8015159482220a29343208028bda4229010390df486fe46fb037f81cee0742080b82fd92eaaa0ef06358863d09fc18ea08028df7039c01d00081c90174341049e45ed233690e200722073b039ec1cfc074403a9012b117ec9005033e22a6813a40c5e1084a18e9159441fa11ec047c653b051183ed4d9c0d350401424f22f69123409170207212b115ec047c044f01071137686060603071705bd41039139e1fbd48224ea18f8c13350202e5d8299a41dd2319890054200a3a9d471086fc041794cba74ea159824e42a3c33b47d1e07bcfb91287e12729d2c17b23e8e0d7206e70ae45428c35c81b1e0dce05f7a135889568a5309e10dce03790ae44665d3a251a5536769a922f5a9d0e8a729b3b4d9d4336338dd9ca28cdb26f5339f81e36853c9bbb051427309399c9cdc98dc4699234dd1a66069c06f1037ac199ec47d26be83cdd0a743cea0bd8c47b194b03cdd17de853a06558f3a86e5a1ba11a660d3e034f063718f04ae45185e0dcb437321ba11a660d36069f035480de0069e0c6e1121412568cb64240cdfb8336339349a924de444854e49078da14507e4138ee0cd8853c053b03cdd1e748654033b21bd11bd68d33034e037881b9c2b91644305ec60cb86370572338b20bd8cdeb078db37a90ca44e2920cb8ae440a283f200c6e111ec64c6329617df066c466d938950cfd36d20bd8cdff4699834c80d580dcb06ef81bd031b82b91223d906e81e6ece100667a379983ce0d3b065b235cc0a28c61a127685ec4321032189afa0bef479d2306c0a28444d139f138081256955917a7444d129db37f824b41b885ebc2a7c11be4dec14c5093b55c8a30bc0dcc8dce4374234d80d380d3e03780356c0d3c0cb64254263719704c9e8525537789a924de426f2a1a701ab67ad61b9d35120de88deb469981a701bc40dce9a874dd4079bb065c9ab0ab910699234dd64aa0d33034e4af6828a137281e8cacdd631a021680f48cd0e07a5a2e6e6dad36d89b72cdbf42e882e780f488f4b464382ec80bc0331065794db4432109e10190e0f4b66d707a4a6d283d2d173d36d610b5042e9b6032bc434e0356c1b8e7ada0c844d0f447d029291c9c8e4f46f9837d80e200e1b0861ccc883362329c0bc00676437a234cc0dc42f5a7e4135629a343d7a1a6c364a9af68d260695136599ad63d1a0800893b47ff935d09b10ccc5446b8236c1dfc078403c301e210f18c63c90550fff26ab07e882f6219b188fa0cab032a02fbd0cec85da0547c4ac82f633554336535d89ab6cd6c26b5935d2662c3ffc9ae41e221ffe4d361dbf4d5b66b5935b099a44d3603c64cc585394d69875b83bba662c10011276cd5344438111269ac36b859dc372d1b9c8d33034e01b881bd6d3861736174e99910ece03c0436782ec4d51828a07d1e085d33483f5432ac0ca9122210de91ce0ba3160217ae86e246e3a34cc0d380dcb03790ae460c4c1b891b8e8d33034e0372c0de42b91199d06f446f5a34cc0d380de206e7134e95722c8e20bd88dce20ab32bc85394d35a6690ee7828a0232d0d448d474352234cc0d380d3b06e581bd00de432bc43720ae4488a8333a0bc023b805eb2ae440dc48dc7469981a700de806f2195e312306674331c9a0a899a075b83bb81e7c07a107a781ea81eb604c892534cd80f4946066683488b9f904c5e82f421b895afc8d330699462c9348462c82644cd286f9837d80e200e1b9991072c472d237cc0df8071003874cc887ff933481dbe078807ab03efc0fc00fff267483cb914fc4ced241187e8a2ed317410e84c5dc2883449499bf0e7e43a021d091be606fc06ff01c200e2406fe8a230538028a412b87ff933647ed519f1fe8d1c903f4414508c541f472663c69a94640bda873f25d308abc1a6099868ade076583bf80f400f9b07dd03ef81f8d24a63fba127a0ac0056291813f202316472d85ed2336998d485fa062383138189e0628033d033d81db60ede03c303c3c1ea607d403ef03f9c1fec0bf205f9833bc9938856a0567814f814fc0a7a03cb332741f9e8620031d23a4d1bec421503da2289a524c162a648d32690c4131ae9914cc9303cb22e980ba40fcf633187eca64803f3d10dd32220b9c05d003f821fb1981a462a989d4c87262607969fe88fcf8249131d4914a07ec663c018e91d24874a46f981bf01be40710074d01c381d3f16ca0a200516234a87b4842d131c10a200516230187b4831d23a491be60df20b3411c907e7d22710b140620262ea2e9c1dae078407a701f480fb807f407f7c9298fa3a1e285ed23369983c8c7b0320833cc1dc60ee603c503c5c1eb40faf03f103fb80ff5312a0a7018dc51cb34411f904c259a208fc8059fa48aa261281e6114fc0ba6118ab17b50e9c875146f9837f81be40710070f859a0984010c322be024e90938997503f923e5d11be08ff03f72178051b685d80371306201a66257d46dfcb7494210554843c4984b455f41c5853f059a0f7d410011276cad725f5a1020102408d6046b811b011b6094a04a583ac81df40f0b078993010783419b11aa486aa469981a700de80dc70b1091b5c5ebc17807db64bfd25f7a14d014fc092a1dd505ec42ec0a36d0dc48dc64699834d81b7e0dcb036f01711170e8b66460d4be183c1217402bf834bf92450400449db2f71110e04440253025381db40ee225f00ed385770bef828a0232d0d449e9789414bd043d303edc0a282c96437121b911a660d3b069901a903e8f23b297868a7f03b203bec1e760f9a03e8b11740f208a7e05d30aa4595ff1146080085ec65d02266c099c075c077781e781ea407ac02f802f981e94cba2442d010d81e348a7e05d30145097540fff1846013c18c9c30de14dc0a6b079b21e718be845d923023180449d414508cfac25e0bd8866c65ad92dc8973485f49397051425c921f380fb087e68a4441575a208588630e52e1095b04b8b43b903c581fb6c5dd1e5f4b8825c3a1d990fcc3bfd0fcc87e50f22c5dd0fb54b8147f1a8b2546dc10010bd8cb7642b802b8815c6040602f903ed982fc8560247f462a1a20c8ec8583832c85c5d2d740a2805ec433632dad0c480c4b918905ec4336214e082568c7e063f83f8d4b6248ec516481a8951b48d3305db306e828a014e20bf4216a5a9c238c49541001083c092605bf8102908202d9a080085ec658da2b7c0ae00ae2057181d981dfe07ce07dd81f8417be05f207db32cd00f228a7e05d3122940fb492214b10a47c90de88dea42b302b480ad80d33069b463082f00fd8096488d33037102f5917a49eb546938157028068dea4241022cc1a6c06b231bf066c47ff836c81b7e06ec05a724701170c845a47bd05ec433632bd518fc0c7f078b01f601fc6cb04449daa1091a64869a469ba34cc1a6c069c037101b801ab62dec025422ed946d43cbd14fc0ba6245283f6d3e8ec6321a65040045e9259190904097b4495220edf5d41b88f5b410d83e8e8d32469981b8895c64aed453f48d0a575a3c39f9052b947e40876e07d503cad90223f5e51b60fdf7e410ba682450d32434d234dd1a660d36034e036b81b660d5b1611229885d345c782df0173895988a7f076383be80f3c07ce07d303ea80fb124a6942a851002b6015a80a2c0a2a2107810059556881a044303ac80eb8076403b301db00edc0772075f23aed8c06885a021b010b83e8e875a4b5a834c9914a1621069983b490dc4d3be0802849e654e2235808dc08de03ac03bbc1df60eff078503c381e2c48d6449b4a588200224ed8b844942252c12a1894f68887022202228080809460759a1d79119c85380351234cc1a9c06c1080c0244cc35c1001127688d7023603ba90ef485380493a1aa90d380d474cbb093b42f6219b19490b36c42ea02ea80f4c0fb707f301fd80f288f7243d9218a80a70164243512351d0d488d33034e034ec0d820dcb06b909d810dc80bef42f527bad182c0c1202ae013e028441001086c042e043301e441e340eea075981e391e3c840a4699211681a6606a28cff04368c074a4303c883c681e5e0f2b9137040042f623ffc0a704a182519928c517d60bde05f181ef11ed6c10d22572351d0d385b420bd885f48209040042f623ffc93a28adf057102f7c0be40f6f47b12590911340d4646a3a79151a6c069c0b90836bc1ae40dd31b1ea2ced186e09f213cd0f3350fc26e30b21410010bd8c9fe44098266c1d6c075c03bb03bbc1e7607a607a901eb00be045ad078d214e00a2804361345234cc0de81621898349f5476501d980efc0eff07cd116b40f22853888cf0400449db24c50a680a77053f029e893c888d702360252812960f0b078983ba9086c3edb124f495e24a1017b10cd8c9d6467303b880ee40f1605ef02f8c0f88c997428a456da4d01271c939e49ce07958145091488c221db5137e939085ec43362189018960514918905149157093b43362175017540bab076b03f9819be0ce203ca21f051f2485142475017a90ab8055e02f623ffc934e89ef2480234cc0d440d6f06eb0233908ccbc36444b089a90bf8315e0f649f4419b6259091134062a20889eea85af126450f2887c14473812590d54869c06e3ac9682f6219b10c7c0c7f0797b15cc3e2417b10cd8c96b24c2218f80c800f2f43e223f6d0bb008e71faca15796fa525ec1fae0f2743e421f0192fa05148a1b055c244d162182ec125b90bd8c96d42f702f881e568f9353638239c7eb2849642b128cb9fabc1faa452014522d74100112768887044583b681dc40eb3475fa1d850ed088e702ec0a3664ae52511086c3ace0bd8866c45ebafe6c0dc48dc64699834d81b6e06f4037c036bc0dbc163b02cf3062016ce8cfb05f7a19d90aa406320657a74495d716b6a4a09234188ba1e42086c1e521276866c45db223f849da1b891b948d33069f035380d5818de46cf1224112e608b7121f420f2494222181d64076403b601db80ee44365454d093b6490a23581294094b20ce91168775417b10cd8c90846730339c1dc40f1605ef02f8c833a0f2f429c01450086c0fff10f121a891a8e8d33034e034c80d540d7206e9830dd8ef523851dac0f0a20ce81e510a28043624752c968200217b11ffe0d3206bb036c80dd809ea2476235191a6c0daf06eb912a5112c040a422c0af140b50beab169d040064710466820021b890dc897064699834ec1a6406a4206e08cea4671236091b88758078748d9a0ce83acc1e5648d5454d0efb20ce8790a3018ef3842d1233c833a0eb303c8010b8f6245e2c775c14e00bd8866c622e923090c480c4b076d01450086c2d5b114e893b828a010da45cc15700abc16214eb48d8f41bdc96318cfd0400449db22ad110e0444023221a890d488d33069d81bd00dc81621115bc4eca452450d86dda1b791a660d3606e33fca85af1d3f869381a500ab8055e02b10d8f516bc5bcd2003044a8e43222a8e5c1e3a080086f446f5b153d1a66069c0471035481abc0d377871093b4c8db14262e44154833b429ba2c1437ae326419b113b44883433a033a81db40f0b8d95093b43363210914fe0541054303b180ec8077c077d83cec1f3407d207d703ebc1f3c87d04437810010a2844515fe8818580c38363743c8300781cfc8e7f43a021d050e848a7e02e9037cc1bec06fc06fd837f828828e1a038a039380e580e7303a703aac1c6e0e46075781c480e3c0ea70393039c80dfc10c31ad7117e01edc87be55e2829b859062da60815483a45d383b5c0f080f4e03ee03fbc90461f9a080085ec64152266c099c0eb603bb01e980f5807a24437814508d16b097430b01581fecd20851d8e0efa03e703e980fb00f9f566ea7af231651ca490200fb307e983b3c0fc88fcb076701e001fa422a6442d010d81e4c8a7e02e911c8d9f9410011276c7bc4288015b00ad0056a028b028a810de47ee44090235c09480eb2078981e280f04b0e618b7a3ba90c2c061e1b1ba17481cfc925146f9838cc1c9c3f6822fe83bd914dd1dbe8fd88eca8f63066c63e8231ec19cc0ee203b903f6d0f788f6b60868c5bd6f908616030f0d8dd8e74c735073f229b81e5e8df303e22174824a28e3307270326c11f517e60800893b63922221c0888088a03af23ae908c886a246a3234cc1a6c06c1035f0d37d156c0aba0507a276c4f9c11840a28086f239911ecc8f5e8c7b077181e2a39243b280efc0fb703f0bfea8200224ed093cc769446b8129012960f1303c12c5bd5bb630e6030b018700c3c36374775239f91cfe874043a0a1d0914fc05d206f9837d80df80dfb06ff051051c3407140719838fc1c9c072c073981d381d560e370723039481d5e0712038f03a9c0e4c0e72037f0430c6b5c45f804f7094c00ef48a33077b229b88edac76f5adba1590153445f609590ef242a33219877ba7d65637a8a8b6b6f066c6399a33981dc40fdb5842a18580c383637473f239fd0e80874143a1237cc1bec06fc06fd837f81c340714072701cb01ce6074e0755838dc1c8c0eaf038901c781d4e0726073901bf88e6a0f2f453f01748218612515ad701ef18bf007c44537099750d448d47469981a701a6501f20a7025b17e8b3f2d8e490886075901d980ee51c92144d180e5ac0acfd02b10ae320cac23580eb00eff078b01e0510defd1a2882d8de14fc51068e2e8c7b077181e281eb40faf03f103fb80ff446631fa7093b433631a290c2c06211b1ba1d010df80ea7237ea253c1d8c077c079d83e681f4e0fae033803e7910de051405730ae250b1c856013708daa82f6219b18de6863e063f83f4910de0ae616aba45c42c751ba9174e0ed703c203d380fb807f403f331ae9fa3410011276c6d542040204812960f0b03c0221bc0a282ddb1fcd8d3c51b4e8daa469981a700de80dc769df0bd645d9105e8200224ed8d9a88870445825381db446581d9d066c6364219d01f9c886f81c705142362b197c7e5d1add0a680a7e235e83ecc0f440f26421b41dea35611ae56982462a8c592d7059ac8f1aa355210010bd8c6ac2355a266c099c086f04f1235bd7e6635ca10deffaa10deb5c21f660f9f03c083b3c0f444698231507d1c8d34855c02af015806c7a3cbd42f00fd8233f503a481e0119a0a2c0f6361b2c603a301a7d1d1a648d37469981a700dc40deb0b10bf9e8437b19c8437b0d6a33d83ecc0f440fce07cf03f2c1d9c078007e9118ae31441168465c2268465d07ec200415811844fcbc200419b113b44675233a233a81e1719a21dc4fcb68cbe466d43bf03e680fc246490437c64b849db19a9129518da8ccc8f3b04378145186b5198410de44517e8d462a2316c61683362339e31b43c1c0f4c0fb703fb1191564b4207c23b4d8f4465c176015cc0b3a46d7236bd1a660d36037a037182c428ade1ba4bcb61ba716217f5b0400632385ec86d3a7a5c8d6c2b7c0ae016320dc48dc7469981a701a640dcb06d50b0508c58fe120bb00ae6189b22d992c4291831b7705140437b16fa315118b166ec34cc0dc4a36e1b7606e01bb111d39f588400993c84008fa3a34dd59f6fe56080087a2028a118790ab8055e02b0058853ad2363d8c2740e90233223390bb0163e044b02f5d640312d6832e3fa1161bc60d8233237b908b00d3e020521ab969542b9843c4858e42b108add830cc50f0dc53fad58e33fbca2ec849c9f6ac44e8755067c823d023dc09180916653b08fa064d8a4b856d89c38861cfda0525cd6e90ac8d72e122c14c216a6aeb61c348e1f46f9837f81cfc075203a8a8948200a127917b48cda432083e29462a874e43a8a37cc1bfc0df203880387c2cd010c38b9b0b5e8b410dfe037f16689418999f82b302b480ad810c351c78dd881c4ec5d010d9289485ed230ec187e2fda0938893a423d023dc9215160595d42a3825443cc90ba03c9e15ae0adb133310059165bfd286ff838681ce6073c40190cda46f9237dd1be606fc074903a9d04ac2fd918d6857619b4891b8b3f10c30f83115f0198c335a0bb116b214fd06761276a1e24fd788a1c0d448d464699834d80d580d5f0254223aa28741a614224631c126c867c454dc20b866d262f0319814410ba50660521980e1a470da1c391be60df6037e038ec0e4807280747839680e9409ee0c63819f115360c5e0c0c421582a3158b844fb2b4995b059a0288218bc5051049e453b24a587ff905f87dfc2d4c0802857810d58d02459343f6d11ce049646a9a34d80dbc9cb243c4840047ff81a891a8ec558069981a701f2c8d3206b90374c186e09e64279226ac3e84840a428b013888a9a1ef21ffe06a246a3a34cc0d380d3206b90374c186ea1460de8962789fb049e45ed229dc197c0aab2298a1d391d3c8e9f46f9837d80df80710039201ca01cfc07521295a1ce81cb40a331911013a014c68bf6448f819300af4d40a17b4c51343352c8890c980ea64753a37d80df80e52072581d0014660bf642740a628200224ed0de88deb46f7234cc0d380d3e0351034dc0d5c04664b1f0233943ae12a2227ca1d47f850a2b0b38c50786998db7854731ad92b5c106866d21c880ea4d62209c2045c3215254602352234d0802849e444f811402064103a16ac16712eab0400449da37a91bd68dee469b01a701a7c06b2069b81ab8095084810493a637d08e408b608150400449db137c898288d702360249d1aa486aa469981a700de80dc769a10400449da19b1110e0444044582018080804644351235191a8e85140699834d80d3806d206d901bd00da00daf06b908a9c167485da033b22f180b508b4e43190b0b8200217b188a0899b02f8099ed0a281ee046b921a701a8e163e448f0400449da8ef8095085ea4457071e0371459083d343d7e18a61a06191628fa1fff12960bd88fff02cf258fc59d418d016162d3e17ac86e24699a679833621a890d488d33069d81bd00dc88ec618342c2e1276866c45e382f189ffcfc814214176819f6167288ca84367e2f44632243210da23b417b10cd88ca70655019d9190c2fbe086d11ea83deab9146e721ba10d380d3e06ad81a79f5e417b1649019b2636d07a20a28446020aa1037a237c1001127688d7078981e31092c8514889b40f9607a0ff60473440d5034e40fd876501df8086c051482fd0436028a09df876d03c2c88b23fde1dc40f13208b8ffe8763010da228c14520aa410d9f8c410da22ac24ed0d5828e73ae50514822f066c45eba49e05eb414515f6495ac4549071a0a2903be1aa48d5646aba99c91a660d3b069f0372c1ae60de715c8c1bb87ff90fa088528df246fba37e91be606fc06fd839380e58074e075381c9887d48d26080283fe81dbe078807ab03eac1f7e0fea07f943688200a127919b496680a2085d381274979d0866038691c36870e46f9837d80df807240394039d81c540e4f039d0396887d48ace21fd110000cf88d1b068d10ff51724891a048b8246c081c84ac428d029190a48883302db3eb9866d21a081a0c2dee19b48d1b068d0b978200a2f6919b4857a057b02fd9081c891a21f5814680a488c9e05b7819f11a362e4e0cc2c80a87a835ba8757058621f1059a02882093a5397439885ed237c90dfc9fda46f9837f8163e0e1a073981d08126c8bf645c78327c5bd50f0c86c043644b34221d8087c0df253742544c1be62bad195b039880e8c3ef202c9215e93a3c1005871c14410fed024e9317810cc080b838691c36870e42ca237cc1bec06fc057b01c901cec0e7b072783968081c856e448d43a087ff83fe81dbe078807ab03eac1f7e0fea07f901ff91a550da2093c8cda45e710e440cf88c9e18ec045e45cbc100517b48586058702fd9081c8c9f302d0cda4348834785cbc2f6919b49668443b011000b22059006f921be91bee8dfa437f237cc1bec06fc06fd837f81c340e4e0396038dc1d140712075381c980e84093650eea246c0a340524464f0327c0cf88bf642ac01a401a3c5caa0990051411842fc80fa3c51043fb418bc080b963882200991c7d6a06220fed062f04942a0a21316056604cb82648099410c351c781c410e22871247132389d1be60df6037e037ec1bfc0e0b070d038cc1c7e0e4e073101cd81ce6073c074583a481c1e0e370723039481cee0e8a03a403abc1bee0e4b071f03aa8853e0937442d059a0469e093b61912129012940f0b078981e310f008d2a028a3185828a03ffc863042f1218683fe81eac0fab07f90b5c03f4410011276880e04078221c08880eda077103b9d1d9c8a7269bf04004200a2f69856c8bf302fc10bc485e007a207e703e781f9607ea47e9029c87d54861603080307c14cc051a052322698083026880fb9210391074875a1f35091e0bd8866c617522fa80ce80cea8041093b433630b7d0a800541079d83eb857d88fb2430b029c95d5c3369179c42bb07ff01fe00f5c0b2e2162819f12c7a8c6a05df82d5c18eea2c910f1231480d44a33f469981168365c06c106ef81be030ba5a2608028c9e0525a10607ed0840e422a031784a86a66c3d910d2a05390c5fd7e3240f481ed040145ed30a9417ec8c9f0525a1491083009b60605030180a34840e427b018e97d92084f3b450bda466d23138189e0bf20623063a85ed233691234091b024c0ca750a34081e145c029190a4889a6026e0136813660c9e028a109f5188e0c4f031403b6c0f0c0f5303ea01f781fce0ff605f981ff113ae0d2a050d8738c7bb42f6919b48bf6427b019f1197e427444379088211ac17b10cd8c2404635058f5177e0b8e02e40863c16ee84ea05d7830ad0c2c1017212f22fac0bec0672067383b881e2708e20800893b6121109408496840804090252c1e16078c43bd23bdd1a540a7283f10400449da221c1dce8a723ee542472122a1e981ea4c23e1f6e0fbb81c9066c611a219d208143ec914e487b21ffe0ffa076f81e201eac0fab07df83fca11a43ffc8468c2181ff50b2e25ff040056b810880845607ea47b1a29c88226a68843f50fff02c307c200b28901710c783da90ffc8f7745390116a089c2f691ffe0b8e05c7858f40d2487e8460f05948b1ea2cb8171c4bfe0802871a0390028190a028833137d0e1a5b7ba37cc1cfcd8de0802849e447b011f00958855602b721cb11cb48df3037e037c83f7a870e020722138b27502f0233429e814fc3c7e09c2322f09e5093b42a80406109c20ac745470982cfdc506e9648641d206e5a333d1a660d6f83af2b9183a5093b46f12379d1a660d3e069901ab01aae41d912570a7a053b83dfd1f1ea526786d0481197004a882f62279909e486011939418c82f6219b149be31b606672333d1916064405f7a306c194c24c80ced184b4200237191b8e96601172834d80d383f6006a581aa9f67d0630279417b10cd8b2430667a333919540ca705f7a32180cec86f446f5a37b91a66069c069f035481a6efaf61c340e73039e024e9218684ca04c901c49653a86fc039c172c9165beb8923002c6d0b01036a16a48a0f47c10dcb4f5d0dce82f62b3f47e402d1405eba2f5948588d3306d3ad0d82f62333d7c2e333a49649c8e15dc0c8e16d505ec45730163115fc0aff131c82fbd17f4c12a080085ec456f02b7c0ae00eff03d081f381f6e07dc07dd81f8482b207915184234981a54055c02af058851f8eb63d037a237b914fc0d33069f0369c0dc406ae0adc816301f66862005d30a30c67e41f6a2aa48c22194e19da6882119a19142fbe1a55048e0800893b44070203c110e0444076d03b881dce8eb34695010d8118e86a246a3a34cc0d380dcb81e54139209921df81f340fbb03f081e451ede84367781040042f6213381e760f1a421b0fc5d0f0504a80f180f3247fb83ff81f64043612d8c1068695104990f20843657d941234775210da08f50479086c1f47479583cbdf90410011276bf07608ba235c1de4b37f092d239a206f40f8866d218d9418500ad93a50440200c1168f7042ca916568b0e2c690f6b56a787bca06a8ff6081e840f9434e40f78aa91037a06fc28a80a2c05ec43362189018940626817d21f5206f903dc79941744b5b4356ca32429ce06fc29c9f0ec3ff914e497021bc494670de50d7203793e1d916c3f9e849da8789459206a245ebafcd45eb41a890d488d33069d81b912e141f86070417b10be840d31f9d3fea1f6722a4441f0d524a3386aa822c21d6845f098a8200217b108148bef591e2cc186e5a8e606e7417b10cd88fff05f382fa8188e0c4a0625818980edc0f0e03d503ea81f7c07f407f921fe87fa2401e0795a276a059c3d9d81761eea5a5487ea5a9e37c84351235191a660d36134d21af8b64c12790a28319c430b100816c6e861c034c029f81cfc8e7f43a021d051be60df6037e037ec1c7e0e4e0396038dc1c8c0eaf038901c781d4e07260861901dc47341469132a22c6d0d448d4646a3a34cc1a6c069c035f101f115740a6b053703e4d1f0cc07e11c7a1558155604ac43dd2256934d501e4152c3d9e0800ac8316a3040a82002a3a5fba4127919b4855c02af0158059062d3920272159080bc0f67427b0c8418042054c054b81ee90cf884ac431b028793aa4274a44c38c71c4ebc100180a807ba5a9d83f7d5a740afe020522c6d22de34ca0800abc50205234c91a6606a24cbb040051c7b00a5807c07ba44f70af1408148d32469981a881ade08ce44f322248134c14020800893b424f22abc4ac404ac44ad012a1805a040a4699234cc0d440d6f0467227991124c7465a8c88ae034e0351c2334127919b48f675908300840f7485580555b56496a7abcc87fba34a96acc10010bd8866c47ff8144015b4400442fa02fa80c480c4a0313019d019d40ff24515014580f748f6756a78b5546f90840a4351222bc1a66c7de8000899a079f01e856b84ff59145c0a2a028b0ffdd0cd88ceb03d303edd6b8424ed0cd8bfeb42a001504150c0f3b07cd01ec11edcabd055e0bf7c9ff3210010bd88adf02b830ce9fa40ff810ab8055e02b00a3016e1410010bd8ad7044cd813386192861604f1235bd28ce35ca1ffe0f5607d583efd6b842e7df5643ffc09243fc807d583efc1fd40ff266fd06ac037a1eb59fe0226681e7c07a107a781ea9fcfc3369173442827f5287a607db83f996afc10010bd8bfab1fd6a16391636869c02c0816081a6e0dce594b0bd745eb22ec81766c8021ab60dc75b5d0da75e6b0daa8200217b17f1e8adf02b803e681f76058c46d3afccc6d5414e1fc9c2f5d17ac8bc67ed30dcb46e7234cc0d3806e206f5b4ef869ba40196dc4fdcd5bb4856213302b8c9fbb23cec1f360fa71fc2a15800ac42da615f621859fa2c14e132e410010bd8858e458da2bac15d4040a45830bef869921a791a660d3e06d381ba1a704fd491a4c98fa0b00102a7edc256b12cc2ae2d7e661aaa0ab80d27034a015780ac4fcea178e591a64c810061aa486aa469981a700de80dc70b10a5c2835621ab91a660d3e0371037b82c422f5a17aea56b663b0f86079b01f0145ca22f330973f4e04ed0fd200a28c5be0c2c05381fa4a3d480a28c25e0a7096d20f400fbe028a2d7082002ae7413cc84f258cea35591a760dab058da1639108eb5c60cd886764eb481bd11a66ae2e176c0bc73f630d33034e01ab00de8f4a610d404300815093b425334f78336219d9178c9a521276849e454582a5c13e684ac4227025c8254434c91a6e8d33034e01b881ab60deb5a010fb77dd70f137dc50400449da35bd1ae48d73469981a701a7606ac06e383558592c3f045f82a125911ae55761dd407947d9b3f0317ad0bd7564b034a80f188c3a080287114389238991bec06fc06fd839181bee0e3e4a97074058df9d638383038acb6fc327c193c18c20bd88cce43332970017f4324e1e0e07a607f301fd80ff0ac9652710fcb87258394cfddc1001127688d7023603c2c1dd4849446a921aa91a66069c037a0371da70c349c0d28055c02af015806c7aa31a4c6825e208150f2b079781e391d66d10a15568d520ab8055e02b0015882c429d69037a237b91a660d3e06a901ab81256bd03092d081f081508fb097136f71b7822b49b7f41d0928828dfe037f234f843382178205451043fa21fda2c8936f76de1060c0c69093b44ed0fa0d1454051603dc23d8d5a9e37c843512351d0d488d33034e034ec0d5806c106d90377c0de806f8193a01b902c423e8d45490d8f5154c103d0951093b4336219d9154e363d42a4012a1478808b20c96b1fe82002f4a01e4cbe6d42ae015782c4299df1b1e875a41bdc8d3e03570f9c9119c8466420921fa84efa10017cdc2d2a08151f2408013e5f43562356d1a66069c06b781b881bc40dce05eb2f8740fd48a7e02f03cbd9f2da34cc0d4406e228c50400469901a841a9c0d63035b036280d900dbf06e581bd07a52869c035001a981ad60d7206c7836f81bbc06f21f0e81fa914fc3cbd5f11af4c508043e3105eba1b911a7606a40afd810010bd8bdd905f7a7c9d135404d60f9221f38200224ed5b56095e05eb212a111dc86e4448502d7c1a760b87435201084233410017b260f8f45190f74c7c2c102a0bd8ab91110f2caf1199c84f24300b20b8200217b10cd88cc71e5eaf7f013be89e64f75810880840084705f7a2fe817f6052007bfac2cc0fc88b6a56d582ec817660b8b433b21a298ff410010bd8bdea56d582f590dc88d3b03520f7ac7be00bef42ff29b682f622728161404f246098b8b9ef084008200217b117ae86e4469d81a907bc00bef5eeca20fc233417b10c020602026b02da81efeb0b30fc905ec44e502c2809e48c1302f00b8b82002336908043d9903f52f2f57b423db7441501048135c09ab026a03dfd1ec6b0b3054b01f917b700b6a43210192119f4067c4557032e86ec4c2064b767a7a127685ec43362277d13cc9eeb04e5a2fbd17f40bfb029003dfd616607e445b5296ec17640bb3033b212a10aa808b212f7093b44872178812e60bd64372234ec0d48119a0bd8ab91110f2333909e489ae641704005ea2010293d6a8dc646e5234d81a7c0def06cf0f60c0fd48a7e1ec02f2f512167abe5722221e44d7273e82f62331c14fc3cbd5eab81460318207b85ebaa26b863b42fbe127685ec4336227993dd60bef42fe02fe817f63d6542ad015480aa2067642542c68c340c19b119b48ac7429622a2c0cb00676467d01a000cf88b6a02ac01f910ba4ddae127685ec44d58f0d913be9eeb05f7a2fe80a42852042ad02a38151e0a53025428f104d288b8b45a59774849da17b1138e09df4279217f857220bef43f52182818260a7e1e5ea12181716adab18d002f5d608c12a20800840a42088f4b10bc47a7a127684a844af22a586e39eb59e7f01fa91a54256b1e80a34cc1a9c06ac06e581bd057223d1a435521a7184341001125684965e818f444081488271e852c8bd10f41001127684800211012a109e4895e3c1d0400449da1008104e0913510f225d987c4100179d024ee63c0a5525330ab918200224ed198e3cbc07c7a29dc797a85be1e658f3990ab8055e0b10a75a40de88dee4699834f81aa406ae0495a12595052277209510400449da95ac79b0092b424b2a394505209070205211c0104e04a85985bcd386a921aa91a66069c03562db08356235691a660d3606b7835b813be9eeb13970400598d895ac79848d3306a9024ad092c8907662306ac037a093610d54869c5b5f3c1d1f953cb007e52121012568d524355234cc0d3806ac037a0371c2c42b6b60800893b42df0f0c514f40f7f5e310f2010abc0a8e05478f2551a660d32035608f100950848105eb2371d0d3806aa06b90249d08e40a3a0ea0840a8200217b11aa40d6f03630f0d9790c09274483012043b18040a44d58277d44b49a2a08008472051d0277d138e256b081504005b2a2677c3ad23c6b4699835480d8c06cc1e34a2b1d08e416214205237a9138e0d3604efa8d691b24051c566106f40b10b26c82002249d120c040a44d58277d14a4147a1276866c42ad015700aa405511e28812a111c4049652a921aa91a66069c037a0371c207a19da080085ec4356235691ab68d33069b01a701aa40d6f0363036481a6e0d8b1e1b288f44d42a68a460b0304c1356040a44830249d0a38296a124ea5064a5b05ec44f3213c950a284d66baf0cda5e0ea2af80a700a6e05358e9651e4c8f7f47c7a1590173e0cbe05570ac410cf8b637464b839f94504334e0a283a59454f815900acc3b091b1b8f04d2ecc8b9f781b3c0b472d21bf01d3e116d569d82e6875203c9a77acbc081de007b8824f23369155e05580555812b10cf88f8f43160192877d607e45df7237d81c940e4f03ab014681a1e8baf04b589a241efebbe607932cc6d17343a785a7639c81e4d0b9a05dd845b51a1ea0f31d3d0b9f16a08b4ed3df4b6e31b7b8dbac0e9c8e9e47b1a37cc1bec36da03920393c6ad23dfe17b48cda45fb218207626bbbf079322e7c5a822d3b5b7b81d391be60df21cef8ef000f7085580635819f10c74862e46952c374cbb093b42f62e7200fc88b9a0a300cca86dc6176c08b6a1d391d3c8e9f46f9837d80df80e0e071d81c901cac0744074783ab80e340e4f039d01d581cdc3b325db129a8517f405fe1db701ee113dc3b8204efa35bd0d708d724cefa34cc1a6c069c02af01ab00d820ddf037a01be01abe06be0377037bc1b360dc71da103d8d0a9010422dcb0401424f2336909c004e107c7a2ab80aac067c42562325817760d0f4637842210b10040e423008d4c113c11a208008aab1aa28d4d01f1e8f6347bfa151833c49d690d5d2271d988ced751556354507c7aeba07b1c1ee113dc3b3c46b7a1ae11ae499df4699834d80d38055e035601b041bbe06f4037c0357c0d7c06ee06f78366c1b8e3b4207b1a2a486358845c2dcb0cda5aaba326c6ab4067c462f34cf866d2279909e4a76a04d3013841ec68f8f4280a2ab904a410010bd8bb2203dc299750d448d47469981a701a640dcb06b902fbd653285ec42ff3b1e85558d5141f1e851a757d0cda45e7099751a8e869c06b90277d16ae84e11ab5899f07c7cec3d739007e445cd34ba87932b5040c788c6b161b87a683dc439f91cfe874043a0a1d091be60df6037e037ec1bfc0704038401c281c3407140719838fc1c9c072c0397039cc0e9c0eab0717038dc1c8c0e77075781c480e3c0726073901bf9d6d424ed4ec0a7535abb01a7033be8f7f46ad81520193635341aad012a112e42ace75523ab1430b018780c383ab707932eb4473c81f92173435fa07c7a1468757c89ef1aa281ee109c204f246b7a35c91a66069c0c6f2351c115e08b21a7d88ce87b1adb681efe8c9b02922291d08fc137a173e3a275b53ad6b80f7089ee6ee7263603f22e7201e4c8b9f1d13a8b486da23dfe73be0f265d52898d9d48424ed0cd88616030f0ea4c1ec6a760434e0356c1b360dc706f585884158e8a9202a4019d9448012a213de3a791d478e7203f242e686a8a35fa03dc23e3d09c204f246b7a34cc1aec06c10c6f227a80a10845603188234911a6a58f58f20940c13fe947e093c8cda46390e7200fc88b9a1aa28d7e80f7089ee07c7a1384140c8501427921140113e0d6f46b92677d095889be469981a700abc0ab2064d81ab00de80d9b06e38d33833e4e9250e20871246f981bf00e9c07401b1b85d995a760b9a079321f91131e0538021b39c89ceea18580c3c061c1b1ba39f91cfe874043a0a1d091be60df6037e037ec1bfc0e0b070d038cc1c7e0e4e039601d381d560e37072901c780e4c06fe02640e89910b43a284861b8ad9c56a2e7cf834e7a00fc88b9a1d0b83c9969d610c311c7ad9086ca4362f0545814681efeb5bc73e105381d09815b91516df120802849e466d22b487404b5f4464d813d919a6865c065f019f10a340c5e1922a291d6472d78a1efe8a331cf7087890bd886a246a32351d6c7a8d33069b01a701b140dcb06c7035c809e4a23d73c707b85bbab5c282af02a3c3f5e1f72426b0828cf7c42d7873c00f26429c08b95cf1494345f7c55482be42f5a173eda9e173e234d3e0d393c03f2213207336b9d4442d0e2b5173e1efa3e9b39c0455d014e014d60f2647c7a2e7c21862b104cbbadbdc45a4dd6e45ca39ab42af02f5d17ac8bb20b3382f18b234e680736c0f2645cf8430c5a76b6f71b782dd891516dd6e0800a2e51cd5a157817ae8bd652b5896ed1a662deb16f0040a83362e68417ae8bd645d9096ed2cce0d330b2321b30a374157117848b49173e330f51728554915bc3dfd14dc398c45cf83c9911ce04361172812591aa486aa469981a700d580d4751870cda5b7b8e5f51cfc8df3039601d300e9c1efe066ba19451a14056e5b7f0e2b5ca4445b50e9c8e9f46f981bf01c760722039201ca01cbe0e6f073b03ab81cb40b5b1cb5a21683df4e2b6093c8cda5ca422a2c15a4395503dc2e5601ec68a9a054d812b10cf8865c05e5017291724963d048f0b1284d3867d4729c3e3e6a760f63427b0269c717eb94e1b9e8f8f865f0d9084a568f26427009b1c4efc15b96dfc0f26447388b942aa40bd745eb2125917640bb30b13a3c485af02e6828c011280c25044f96974b6f71b7181d391d3c8e9f46f9837d80df80e0e038b038d81c760722039201ca01cce0e76075701c681c9e0e5e073581ce81d0e0e8e03ab039681cdc38ac07bfa28cc14dc04c81c578e3ac0adca5461c80a14107208063a5c81031481ec6a54944d38151808ac220d08cd0bce1a808b5785e73847849da12790cd887b844f70df64716c0f63532ea1a896c7a8d33054702a3c0d5806f40254219d912e40688025622599b1b42a2c15a404004200a127917b48cda5c578e31d6a760a9a054d81ee113dc37d90256219f16b8499df0eb482f280cb8163d034922fd918de1dd205fb89a853dd689a604d58303d0a04840a420d275487b1a13d8716cb8bf5bfd83c992c9ca34d6c230bda4cef867896f42a528027009a8514368bf7203307b85bec867d433c48f8f4270032f91b34216867e404361e4d0c9b1c528e29c1e4c90c36a01098f021b38a1829c029ac1e4cb0b31f1f386742ad0157071348ad21c050877479342f6919b48bce02b7295187118b8461c2c019f113dc384405aba2fd918be682e0802893b424f219b119b48f635c3481ee15a9e0550055382a986f908f8f435121a91197c0d33069d81ab00de806e40254219d912b40bb7067d012b10bd4867c425f059ed3b428a66442b9b2885ed22f39c3042f69179c382445690951870a6b8581c2e82fd943602d5e18d634be5375211f809d07d1a19b48bce1c23019f10c6ce11e17b48cda45e701ee113dc384307b1ae11017ecb846033e231a869d42d5e179c324716af0c5b4cbd093b424f219b119b4ad4f1be421a890d48b63d4699834ec0abc0a9202a401ab00de806e411e2012a10cec85ea44b901a20175e04ac433e25c896a580b2e0ee7218b057dc127917b48cda42b72d4d06a548a8b054b82a580a9807b84cef875a409588f63433e29da91794065c063502fd96a4a0bf7028d09a854eb67bae093c8cda5bfdad4d0152e054c1a9521ee10958867c42a802f280cb80c6a1a928f8f87bfa28cc6fb285041a9d83d8d09ec09a71bf8a16a9a9042f6919b4b7ea42fc031ac0c7486860c610bda45fb2de6d17ee268a5350a34cc3dd68d76037a01ae113d60d36035f01bb85aac8c5663ab093b424f21ee16eea855005530182019760f8f51b32298d09c0091f11ad212b11a66095a3b1b04004467211990894ae4a0c2c0621030f018706c6e8538073f239fd0e80874146f9837d80df80dfb0705838cc1c7e0e4e039601d381d560e37072903abc0e24071e075381c986f320f7f5bcd8de850a220a261b2a87b89ae10677c0f7089e65a9d8269c7b1c2adc0ab8de5e6a6809ee6be9093b433623dfd1466377542820d4ec1ec689a713b0227990d380d6f435c235cd1ab606bc06bf0366c1bd60d33069b034ec13d60d8a06c7035585aaca2740254215440aa81cea467d867683dc2d7d5bae42a7c0ac835ba07bfad6dc14dc35c242a30f6391c78dd88226487524755237cc1bfc072c0713a38983a723a7d1be606fc0388039691c4c15407c7cb5042ecc372f43a723a7d1be606fc039201ca01cde0e7603a903ab81cb4364205ad8d5d01f1e8f7f5ade014506e7a19df0eb4875b86db4046647b1adb746a761ee217b485501aec01ee16a760f6344d3894a04ea689df5350a138017ee10194dd50401424f22f69179c0cd7466b245b56df628bc465f032ec0ea48ea64753a1d516b780f8f45fb237cc1bec06fc06fd8301c18160e0b073501cd80e780e4606fb81cd06388234d028a0dc0d0aa007b845aba8725105c04b602072229d13f68d52179c1d6e04672224843922d5e0acc10c351c7976685ed2335d19ac8c9a210f0e1a470fa37cc1bfc0e7e03a901d448b6c5bd40938891a08ab845ac8b6c1005093c863a48df82858140cb46b025a21d1871fa1c811be60df603a903a788b6c100109c208af43dd040042a30269c33be1d690eb707c9c0814844a119d0400473f239fd0e80874143a1237cc1bec06fc06fd837f80e280e33071f81d300e9c0e57073b81c480e3c0ea7073901bf83dfc0cd7466b22d6c0c840651465f032ec19f40f8f5b3583d8d0a8c09a70cef875a4357499f00f93a885830b018840c3c061c1b1ba39f91cfe874043a0a1d091be60df6037e037ec1bfc0e1a038a038cc1c7e0e4e0396039481cae0e77075781c480e3c0ea70393039c80dfc10c305ad87c190a283661454f815906cfc0f7f453736708200a12796cec040e42130d61d126c8aaf20570401441781060126c8a46448d851a87bfad9ac1ec6854604d3ac388200ad99813dc35871a35840e8200a1279155e25621ac084ac91c7a2a2c6c8435741ade03e3d1efeb65442a80d7600f70a7531a9d8f638cef875a5428c23e8152e36475b1ba39f90e808df3037e038680e58071243bb049e4c2504eb02ecc1195126d0cbe048d8298d126c8522146706a24352234cc1a7606f4036719d98a8a8bda866d21d391d3c8df306fb01d480e40625617b4b611430f0187017ec8e7e473fa1d010e8287424a20a37cc1bec06fc06fd837f81c3407140396039cc1d560e37072303abc0e24071e0753839c80dfc10c36b5d184a089f2b5042ecc074e474f23a7d21860df306fb01bf01c1c0e3b03910399c0ea40eae038d039ac1d0e0756072d039b9aafc3369155c0cbe033e23258669c32f99384127919b48c9b0669a1970197c067c428d0c91c0a9832454523a15b90964047e12a3011503128137a08fc09a602562103913cc9f7244b9020e81ade8d3369f705516ba7069e4272034f80dd02fbe1ade8d72469981a701a8e0466446721161a7dc1005193608fa10ee824d90b5c042605bd220c8207410013ad219df04f3213c91356a39a14d60a6e1ef70c9b047d0c760669c100568d6040e44df010980a028936462f823d8eabc127919b4b5a402b721560155e067c425622eec11ecd5e20802849e466d215904390040e4417820c8126cb59102d702de916ee86680342077240cf884ac431b252f824f233696a8a0917048d813d8095889d702a709d2833e410051234084f05c9a2e59197cc8de6af609365abc2109812dc24e6081d049e4479812d0f62c100543a412e20a8c19df4ea7049e466d21590152e054c1a95212b10cf88917230505dc064b272d824f233690adcab1002ac02abc0a34067c4256211e9922c2f386974b54505aba13d9a904127915640aae43fb0401424f233690ac8354a033e22ac8095884500cf32205868d6046008d10c5e0c0c062510a02889f137d049e466d2d4ed0ac805580557819f109588c96062f16e2824f233690adc8a9a054d812b144f419f219b48c9b1a97015b96a54854c3e0f049e42b221ff8fa8811f85bdc127919b4856e454b81531275c1005123e0b975272a214c8a04100517b48cda5a87a31bc3ba435014635818d817ec867c42be015300bb80c0f50e4a20cc4dd42f6919b4863a462d018b817ec867c465d815600d24a5494ea902f2822f47738256486c45ed4326c43ba88fa185981590fa34100112768d32035628c78200224ed110e044404a703b69a74c163915d4b3020cd88bd745eb22ec88cb48d34a20c317c31d41450119686a24352234cc1a7606f4037205885a6849665660417b10a2808cb43512351d52b28d33034e02b9c1b960d7206d502fbd57183101163723110cd934c30cd9093b4336233e80cec8bc602f522ebc176c0d0f425422a2d135c33e8153683ca1e3484380f45049251d7254f52aaa1590155687f26664046104ed013200a2833a61a042d239174e0ed703c203d380fa407dc03fa03fbc6950319c0fcd16680795214e069308df3073f0d26967900fde4aa908eb9460ea2b644571706999e8cb107b9c1d3819ae8c9b03e1287890d448d47469981a701a64c99a68e08efa14af0a3244f340ef2463d218f1113416424629018c43b5a86a246a321d391a660d3606f981b040d7c0752080d840841dec877a422d0ce21204630b31def344c42c50d1a514fe0ec763390401441725318200224ed52bc28c913cd031e90c788c5203188448d0e9c8df303a90408467aa88870222022281d74875e446521a891a8c8d33069b01b040d7c0a1342ad27979a1da59a01f3c0fd207e703b381f960f9f14af03d8d2c8486a24352234cc1a7606ac037a32bd9a120a57851922bb613cd05a6818f4863c4891a1d391d3c8df306fb01d480e740e7a074707748682e0f9e07e903f381d9ccdf6093c895707cfad0651be60e7e141323a591bf60e32072d9604871781cb0b0241005093c8bda466d22f38658c895213ed233b80c608bbe030205f2146a67a8e161c103a67a833f619c8accfc671c0492063d218f152bc28c9145a8ce2018a41dad599203e781f9c0ece66ed058a19f8a3be8671084923a7f0400449dacf55101c080f0443811101d8e0eda077102018094008ca54af09e681a8c8eba463d218f11a6c0c520ed6a352c0d7c179d080d83acd11e4c39a57d8c67219b48cf7076b81e101e9c07d203ee01fd01fde067819e30b5c03f343a4966501d2a08028bda541e018f150808df3073101d3851208b2b45952335d19ac8e7f43a0a2bd80c240c9b06fb037ec081c8e5203a403a6c0e4c0857042b02c3818dc8cc6451982aac2984100510b4086f021b0ce450fcc8f2a541e018f150808df3070d039880e9c0b2b45952335d15ec05ba0207221590d14ce38516a1d3f1e4d049e466d2151015140957067933588200224ed11ae046c077d03ba952bc0ef2424a255acb214554931f4a5785192279a063d218f118a41dad43a7237cc0ea410210ed20cd9c66d83363478d2cd643d1424ed0cd885d405d589c183d9410010bd88570057110c799b02cd64440c3d8e0f1c8f1e444d0590908b406a24c841f528f58a69b8200a2f691f3eb33f1413218f11cfc8e7f46f9837d81cc4074e072903a6c16568b2a466b22bd80c24040e45870215c10acccae1b160d8f39c9279a54178f9f85ed231e90c788c6b0891a2fd91d3c8c070302037d80e7475f61be486fe46f9837f81d24074e03a117c982980cc68384238491be606fc073f03a7c89f419b119ce0ee207e923cbd131e0438633906e259340dc782ae015782c429d69037a237b91a660d3e06a901ab926c411c8205445b85e9c3ffc1e5c8f2643c9316f849dacb8865de32fe469981ab01ac604a856ed03f29090405e2022e097b8200235480dc431c94495a100865eaa82916b00fca849da12a11ab48d3606a788eb8489c100112768aa6025421ab11a6606a206b78c725104e041104efa2838463c13840aa0cb76080084965297092b82002cb451a660d4a06a9035bc0d98049644efa2b1d1474082711e5093b4356036280d9004a84240863050a30a5261923228dc4efca3242ed8a09a365c1e9a435121a911a660d3b035601b91680437380de4cade132e05d11951046a95c88ccf86fba8bd124ec10050ba232a202352234d08a032a94429810a0117420cb16550401424f21039653aa49d426002b5cf8841c211c248df3037e037c9415c100521de127a15240c560d0309e64279226b94734ca311bc48de646f3a34cc1a760d3e0699035cc1aaec77a0bd88ccf4667219080c020c8b0329027994ce40f3759178125912568f3a446f823fc0a74267414951fb31c9d04314cb305ec43362372c0de8c8fa1b9c2b914ec10dcb4699a6d68200a298914c6842a13ad0ac74eb481b311b368d33034e01ab00d5493620830137a0bd8866c45ed832980ceca771437a237ad1bdc8d33034e034f81aa40d3745d305ec433621ab11ab686ae469981a701a7c0de206e7037b8199c8ccf4322323f831731e182a8323382a60325c2924379d64808d3e1aaf28294efd0c8b033b232985f7c17b118640c2e17df1dc93e130caa199d049e466d21a4409882ace158e9d6906cda5b81436419b11ade8d734699834ec0de80de60667a33390ca80cab033b2321936fcc77066d417b10cd88ccf46672322c0c8806540655a7438200224ed11ae08da077923bd9134e09e64cd9051e82f6219b10c48062618f60f67860d8bef866d21c451c4e8df606ff03abc1d5406920cf909d314cd1fb00dc5093b58fd066c849da1ab01ac6097b095105e102f113ff94262d568200234c80d82040a42710a12835f235f91a6c069c06f1837793b5c3e193c742d56538789e684f7212b11c7c8dfb1c4d0c5f02288995c63bc153131fc35481ade04f258ce89e68697034ac33e413901964296a0adc85244297051a8336219d9191e055239d509a6140f0d5206b7837886392849644f3228ec667c35281aa487be19741a4a0d380dce5719049e466d22f3812de0d0e0bbd06fc038f04f682a801384158e99df027921b3149c0ae321b968dce4374234cc0d380d3e06a90356c0d3c93621766258e1276866c53b029e4c0d38067646ad8366c154e9cd21276895e02580416849da12f012ec212a574210020bd8866c58b7a34980d30318d45f5817d80c7c0672078982f7817c60ffe4539306f82f6219b1630a85f405f5019d01e16b566183613ca62fe8a7203fc03f1c0f1807ae5a41040042f62c5d915be057007db83f1d0b188c3647593173478381e996b04c5c50eecc23e5a40a4940f190400449dac35908100812046b0235c08d808da046d8252c1d640efa03c203c2c0f0c0f1303c502028127e04a2187303ba95bb605ec43362c4d80f04b139189922f6c0c342b97587da2b9c0b1c8d33034e0a5640dac86b606e581bd01b2c0d9b06e3834f817ae86ba02ed0279909e4964213958676829a029c861ee1e32456e85d805730414c6e3419b14928078c453f0c49957188dcb46e7234cc0d3806e206f5a31182f62c4651b4e8daa469981a701b2e0dcb037a0371c17de8bd758798bd682f6216391636857e1882234cc0d900dcb05f7a16040c1c0c1a0783213c914b40d72477ba1a7062008dc705df8bd6835101b884b72233a0c1c13ca173e0cbe048d82e5d4506335a0bd88d7206d52b948f068bd68535829b81deeb0b31ded066c523022bfc178c0daa54b6219d90d3809c6027201a001b360aaa158f05ec429c012591aa48d564699834ec1b960d7306d58ae3013cc84f242c722c6d0c04b66a080085ec5864a2b7c0ae00fb707dd81f840b188da7469981bd02c4251a6610a875c077781e780f4c0f4e07a903d4c0f580f5a1847ac25d0a6805600535814e014dc079c478d23cd961662b1f1e8f0401424f21748193608fa0a300335d0e9c8e9e43a8a37cc1bec0dfe0388039bc1c9e073a070f8430c126c8916048d81230095885ae020722a5c3ea22dea43f08d6f46b9234cc0d3806ac037a0371d63341eb914e421f846b7a35c91a66069c035601bd01b8eb40261008c7b07f701fe9693429f8669417b10cd8ac9c431f031f818fe06400339033980ee40f1603ec03fbc1fec0bde03370c0e9836cc10d82f4bdfc49dc10011276b048182988e6808148896046721a890d488d33069d81ab00dc8261509510400461b0333d4dbe0de246f3234cc1a760d3206d58b4bc2054c135115c04664352234ec0dc89856127684a8422c1693915ba45d16abc2ed817ae86e4469d81a90b1f41001186c0ccf536f813c91bcc8847069d836ac58dc34a80ab8055e02b003ff95f888a2a028b01ef11ed6ad4f15e62c000603688970467235191a8e86a4469b01a701a760daf06d501b905c64857405db0163117a485a016750400449dac028081488af023325a4c0d448d474352212a11a66069c069d836c81b5406e45c6d0400420101128119c8d46469b0352c1b1c06de16abae6e8200224ed5fc0040a426a0b7ad08940d33046721ab01b640d4646a3a1a911a6c069c069d81af80d540d720372013f1092c892b53078277d08e005060254225d817a48b330b51093b4457813885bc0ad58023325a4c1a660d4646a3a1a91095086c1069b01a701a7608970285236bc0d540d7203720125913be895e027c01679168c2f4a165c2ea742490bd185f76893b56f0234cc0d588a060800afae453d01f115be884720205234c91a6e8d33034e035481ab6a0e60800aeac440f015d05bcc0fdb57c222ebc5f488d335bd7093b424f22f690d580dbf0254225c85bd80fe345cd06128227c9766074f212b11bec0e4f072f01ce85f182df403e22326c11f6be1e17b488df023901f11193624d245bda303857dc24ed5eee0fe357be234cc0d580dbf16f604a886a90369c0dc4092b56f6858c8200a2e682250184a089f251802d34176603a723a791d3e87504207237cc1bec06fc06fd81c081c1c0716071d81c880e480728072b039bc1cec0e7b03a203a3c0ea40e16038d0393c1cbc073a073d03a1c0eac0e5a073703828179c0461022102d5c52bc063c427b1e8984ad02ed85d560fdb579e8bab511360470134784968200220e80804049e45e7016005da08d3303640b7cc1fc68b9a178d03e5914ee0cbe089406128227caf190bb301d391d3e84ac46f981bf04592091f072f839d81cdc0bd245ab82efc5d5c18f2120c14b20802849e45ed233692250184a089f251802ecc074e474f23a7d081c84ac52a3037cc1bec06fc071d81c901cbe0e7603a903ab80e400e4f039d039e81c240e5a1776a106815f4083205fb211a11976098704c301300172e963d02b7245e0c1ec3369179c2ed9024b2b7d01aa687c4469b0326c08fc0d5f05bda258d177c889202270343822560f6b5336063a866d22f3811be08e203e22326c16f68bbe4687279d8200235481ade0da70371012591256858c45e92a36811be08e2047f81088120c057205df83f8d0f8889df47cb22e6814f409a6065f06c483e9a9128112b81d390c748df3072f839d822f02e5e0800a5b108152de2447181b79321a125a0800893b4797a29f85cc08402040f0ba21127c095a05db0226c5c048d3306a701b201b7e2e9156aba11d01b7c991912c7040147eda17483a7e9460020722138084c2e005bfd0bce173503f6d0ba41d3f4a3008d34112c08ce4351235191a660d3606df8352c1b1c2e6e07b5aa5795c000b5747f1a39b93094113e437e0e9f84f7813503c168a3e11df093b42ec0b55d1b7686de4699834d80d580dc6146084a89719088980800893b469901ab01b7e040a4254220e812e408ae0233235191a6c0d4b06c701b785aae0fdb42e90b91c1fc6858204850b8a8200a12791fb688ee0e9fa518030940a3f020725d98227c87c4420c012b11d3c8c9b0b9224d282c002f1c0b18a4ec17a50400449da3ffc127c0bb61701234cc1a6406a106a701b200814ae080226058f91a8c8d474352234d80d380d3b06a58357c1b1c0daf06eb8b5190dc8096345e9211e1146c0a3e4277078e414ae0c57161122cf9162c28da05a3ae018573016c90dbc8d36036a016002c641a88b1f4122042542bf80bc02e1a093c8fe34487861280a58176607cb212b1197c05565b4f28bd092d04004699036fc0814890702c10b8a82e08bd282412827820021a881aa408ce420884968473012590b6891701aa70bb304718b67820021a881aa40466441f892b82b02dc2829c0b5f85b4c2dc205eba2f592b3e2dcd56cca34cc1ade2d9f5330a55282002b3b40814a5524aaea34cc1aac8dcb069d8ae301ae6b3e20ab8055e0b10a677c0de88deb469981a701b4e0dce5b3f0d32469ba34cc0d3806e206f582f5d59f42f5a0de80dc75b5b0deb05eba2f591276866c42f081788aaa450912c4434c90d3c8d33069f035bc1b4e06e802f62ae30572e04f2458da18385f7c10011276866c43560372c0de82b8c0b1082f5d17acad89025422edc12c40676468bad828200224ed0cd8893e04bd08f110d000ac74cef8366d58fc279a080086e246e3a34cc0d380d3206e5835c81b542b8c02c72b51813cc882a0815040056380b58558282c9643712371d0dc88d33034e034ec1a640daa03520af482054b4902004b48158282c9643712938168a4b0890898411e4734b24a090061ae15cca64e134e89b20a2c0f67426a01128119c971d13ed093b4699234dd1a66069c03510356c119c94b108cd040046b9036a809e4884716370e9243a5237cc0df80752074f82e7c8b6cb28c200410010d588d5b469981a701ade0da7069b813c94e482c6e08008a72061b016391054279a127688ce42332224d473c100158e02c330205234dd59f68e6a59fa2b8c168a0b4690d58ad1759db2d00568521bd10ae80d3306d3858e82f621b891b8e8d33034e034c81b54253c02c722b9c5f7c10015a0086f446f5a34cc0d380d6f06d3834dc59f0102a1276866c4b10a37886e728e050d387b42127691a10cd9040042f62163916368b060423813c913c48560030108e045f7c10010bd886ac46ada34cc0d380d6f06d3834dc1b9c040a55c60163916368b060423abf482002b2cc592c2ccb166a87ad50d58acd21ab70400437a237ad1a66069c06d3834dc1b9c040a55c62715965f07ad50de88deb469981a701b4e0dce15c60b3010aec163a0bd8ab8c571b05ec43562356d1a66069c06d3837385718058e5230015d85f7c10010bd886e246e3a34cc0d380d3206e5836a85718058e458da91800b000bef42bb040a82c002c6d52d88da74210034cc1b642d3e590a8d32469981a880dc421e2449da19b10ba80baa17a504004336219d01fee8d2a0539030d84ca8946916418351d1636a71408152c35563b2c7082002b1ec119c9f7246a3a20a80d380daa0b1d040042090209813cca4d60b1d225b46a3234d81b5e089602ba263d96322b05057188dcb46e7234cc0d3806e206ad837ac2c4225fe17af0400449da19b158aa85d405d502f491b8e86e4434e034ec1b5406a402c722098467410010bd8ac4342b00995128d206a246a3aa56516368d33034e015d810540dcb06b902fbd0c1c278a0800ac3e54aca209810547dca080088ce532a210480ab8055e0cef89e6835127a5d32741001585c102a58402bd546998372c0de8b0020bd8866c5606ab05058408c4a062587ee50d448d3306d92c02851f89af822602ed82cf424ed57188dcb46e728a551a66069c035101b881bd608ce4b10a56c849da19b10ba80baa07f302f494d44ae3257aa8d3306d90372c0de805ec43362afc858008c4a0625811600b002d3e080085ec4b108995128d20d4754aca2c6d0d3808470583035c817de860213c5093b433622ea81756045802c00b4e849da19b1129e0a7f02a0015040a840a8603b201df01df60f3b07cd01f481f4e07d407d703ebc0942094703380338c165cacbe080086a206d38119908422c6e1454051607b721ec10800abc502052a3a5089406be482288ce8271022bc08cc9e0c141f040055c62372d0dd08d33069f01a881af6069e02332a3a55c949e685192063c54ad162486950ae45158e9cd71b9721a41cc506fe480528e1869502b1d0d988d9b469981a701b960d7203790ae4110f424ad092c84220413840a86b9a1ae91a760d3e06ab01b592cbc17b11ade0da704f3218082c7422bc205460fc2f6417b14d788601199f246017df29510bd90d5206d3a59782002176015cc2b6954bb8add11a660da706dd81b881bb6058c42c722f490b04061a05bf0102916cc85b24475864882f62372c56dc0bef430d0adb02c7418604a788daa434e0371d46dc17b156908d330699036dc1b96163b15a982fbd0c30253c436a21b591a6c0d3e036f01bb80d740b6642d922799147619220bd8861a02c721b510dac8d36069f01b780d7405b2430089e68200217b11b4e0dae06dd81b880b18858e45e9218280c340bef46e7a1ba11a760d3e06dd01a782c76058002d002d99081484111675286e0bd90461157f214d00ac00a6b0539014e014dc07c647d921e410f7c8698158ea2e98552285d811648bd7820023e7952d416420467211990f608896028b02a58562007d154bba1fa824f232f812360b9f066b21d391d3e875146f981bf01bfc0710072d0387c2186093642b7211e932c4a5f80fa2840142f622f69531c0f9e550f0a83954fc2ab1441d07ee50d448d47469981a700d420d4e036081b201b640dcb0355035c817de86080f75a30bc182c060a06090304c134c0fb242840295c0b9c288407b721f1914540cbe0555833590e9c8e9e474fa37cc1bec06fc06f901c900e500e6f073b039f81d0e0e6e03a50103917ec8af7022c0212916a488ff024422efc14c6849642e5228cd11be0b5b464d0895ceadc10010bd8aa8f020522258119c86a246a32351d1a660d36034e035381b6e0dcb036f01bb80d540d720b1d82fbd3dd68c2f04d5820a8104e0fb24324055c80b6805ce144201f4128c0a3b20bd88d32434d21a791a660d36069f01b301b2406e80563a2fbd1a540c16060983ec914aea7e6080085ec45fb817f80bf80bfa061982fec1f6485ce14420a8c454be08ce444b010291a64869a469d234cc1a6c0d3b06a5035481ade06c606dd8353c1b7422370b1da99482002100517b486a246a32351d1a660d36034e034c81a9c0d3f06a581af81b1c0daf0355035c80814a68e511b8277d103c0896028b01380167c841642ec01f4111de984a0a30024ad17ec913e42072244d161e0cbb03a7213841be60f6e43a2031ac615c10013f728d4646a3a34d80d380d8e06b9088dc13be87be427001080084409c70271061ac0f8ca9bb1edd0d26056b82b6c200aa21c43a923a9d1d548b9e06f981bf01bfc0e1a06fb8389c2cd07c1a53b029f40467222583f72040042f6210291a64869e4699834f81ade06cc0374013c9158e8bef4695013901f6487c653410173851080cbe53b705ec43512351d0d488d33034e034ec1a9c0dcb0355035c80d9c0bef427922b1d09c809ca069501f1912260fb2453b832f8125605ce066b21e4145967bea0800a9b414dc010293f728d4646a3a1a911a6c069c069d836381ae406ce111b813c9158e87be427001080138e04e20211034a80f8c8f6e4c3583ec914ee0cbe055589bd83c8426b8112c7dca08cc842009e5040042f6234c90d348d3a4699834d81a7606a206a5035481ade06c60366036ec1a9e0dba04672119909e489e6511b82b1d2c7608960210018040c040d2a07d9217385108299242ec05b283e8223c828c0157251d9040042f62a5a8119c8466444b0116008148d32434f234cc1a7c0da703740a5bd0c309182529e0f9e54b50233908cc88961475217b11a64869e4699834f81b4e06e814b682fbd0c3496660c308ee609e4a4d6163705ec43512351d52b28d33034e02b9c1a640dcb06d502fbd0c3094f25192279a031e240513d3876b60bd886a246a3a34cc0d380dcb06d5016390c34061817df29194351235191a8e86a44699834d80d380d3b069901ad80d820db706df8372c1bbe0daf0355035c80d9c06e40563a34981a540fb25442010010bd885e0146d81f410b5805d00afe0a3b112568496448381210081488270208810503dd609df44f322fbd196609cb42fe02e1908b40b3b42d08a138200217b1119c8466444b08b2408b0040a469921a691a74869e4699834d81a760d3e06a5035481ade06c60366036cc0dc00dba037402b1d1a4c0d2a07d92a21051b628da43e8216b00b3405d00afe0a3b1092c88f2511b82fbd49468b07060b91c083c8259a0e9fc87e820041350089427ce116612a209c4102a080084964495a2398b13437c91bee8df3037e03a481d4e58920bb005e017a5093b425303b681dc407684773a588514fc0a7a037a23acd1d7e8d330473a52c942c271dc6a94a2cc66d418184df498d42054233908940897446705d811df0bd285e38bd287a901eb033be87e244dc28fe17b4863c463d2184516641005106e08f7148d0cda5453a39f90e808df3037e03a480e9c0ea7031e231e919ae8cd64683907585ed2a2411be60752144e23a7d0ea086fc06fd81d281ccc485219ae8cd648538a25d3aa618f217b48b2b54448b2a85ed2336919aea88719ad0bda473101d3816568b2a466ba335918160c2717ed0c9a064b912c8475840a82f6229f814ee0a7a03c821f190f7ca8681436235491aa68d564699834d81a7606c806e5836381ae622371428a2fbd18260c1614af0400424b224ad08e494b60bd88d32434d21a791a660d36069f035bc0d8c0d920374088dc17de84e402792304c52bc3ffc50a28c3746e921ba91a660d3b4a430400427922799138e09ab08150d7b435f234cc1a6c0d3203560354d26c434cc360c29f8506274fe0800885b50750df2073f0448d2ce6a0a21d24a1d3505f04320815093b453f029dc1e5e8f964495a2388090212a22bf859a245fa19f21d24874a46f981bf01cfc0732505104821257162a080305e20b89049e45ed233690c788c7a4891a1d391d3c8e9f43a8237cc1bec06fc06fd81c400e480728072b0397c1cde0e76073d83a3c0ea40e16038d0393c0e740e8e038c039681ccc27e253ee8581c2ce216680b020774820281021025629fdd19dc0690031821810ee74100517b48cda45e7019f10bcc0c6e4685818b00c220c26030908d4c081c84de021309348172e0a3302d7014c93cf42f69165492760b1c01848589c2f690af00c5a4ced049e45ed233692bf8279a031e231e93b5a874e474f23a7d0ea08df306fb01bf01bf607100392039581cde0e76073f03a3c0ea40e16038d0393c0e740e5a0733012b1202810210ee9019f118dc981803430342c0c220c260309078440b248b2a457b088e42cd004de13d2815b94b10097f4f45049e42ab013100a340b970523816b83b0416f20adc852442ab051a884885db1238e963e0800893b4443822284fbc17b10de88deb469981a701ade0dce13b0213c913cc875e44e316f6871b039d81d5c9da2195405e002f6219b10cfc0c864d490400449da37891bce8d33069f034c80d580d57025421259125684702c4d066c433b21bd11a660ddb06f10324c667c279913549d9e179460e6080085ec44f3213c909a809c60271274b869b835c81b9c09e644d52749820021005134c04d405252102908fc083a081d040042f62279909e484d404d501390138e26ca17df0636143705ec536b8bef87198393809bc292e178c1a3217de867646e721a706f5c21d8a89c17b10dc4a6b61b8f093b4371237291a660d3e0356036782e3e12a21276866c44bd0155035782f4e307c393e0c5c343e0bb02d9e0bd88bef426b01528158e8aa702a909cb8423840a82f6219b1199c8ccf46450321c17de8dcb46e7234cc0d3806e206f5849dc5e9c160058dc211cfb841350089409e644fb25c7035c41c4123ee07124713a1bf01bfc0740075526eb844d08ba0b21428a80f74a69a42a40225c13ee86be469b035180d700d9a0463a13c9141c2b1e12360b9e12c4229991be60e52470d037d80df407110b341f49880b9624871d81c890c2c37c90dfc8df306ff03a480e84101718f5069c06e3a2b782f6235bd1ae68d33069d8372c1bcc25c017df26c00801040042f6235481ade24d05357824ad092c89e645f7a1088104e06e84205234f834f435bd1ae68d33069d834c80d580d5645bd09e64279213501394102a0bd88fa707d705be90d988d9b469981a701b960d72037902fbd4d5813ca0bd88de212682306c667424ed0bd8866c42ea02ea81fcc07f605e9a2fbd49c01b8a0bd88fff44f10fb707dd81f8447263f1e28d298c2127686ac0360812a1154c08b21427066c437a01be00d1819da0d3834de2fa2354e1276866c4543013e83d843ffd13f43268292434c90d3c8d33069f035bc0dd099ea1a64869a4699834d81aa40d4f49a70aae0cf9051443f10514443d0db706df816b02e242fd90c24164a1c9c9fb30a650d5246ab234cc1a760dcb06b9a21e85ed22819140e89ee44db10198fa39eaf8753a1bf01bee166808e6120588030dce86e5a95a46e7426d8280c116823343cec0a28086f4439086b08150556095908d2474ba37f8709c51a41636a5b80b1d0501450b056e838f09ee835121a911a660d3b035601b902c1c2f5a1d24874a46f981bf01be40710038708d3cb26c1770b9149599318417b10cd8862406258b3b82f6219b118fe2d6a1734612a112612a208008496530781044232497940b18a5fc5305096f00800893b531022af808cc88ce42088224c09508973025e1ea1930f098502324100112768411044981259095086aa434e0371c178e2f5a4c1e86aa434e0371c16942f5a127684964495a11c012e612a2080086ac469981a881aa406e205eb297fd157c04964208a44f85a5046686a38371ca30c96f01276a5f146a921aa91a66069c03560371c17ae964c17ad0400429c095ac12568846020523d480f58184b4371234cc0d5855be4b78057412e425dc8200224ed092c892b526c020fd101c100112768bd745eb22cd8176c08ce423222af80978256b025421ab11a660d520495a20fc08148f5203d6184b83712371d1a66069c035601aa8ab7c2f5d4b762f5a0bd8866c431f031f8333414e115242ecc17648f12166c2f5e0800a39a0233296804674960d0ac425ac4699234dd1a66069c06ad95f682002967d0d548d56434e034ec1a8e0dab0233223391636858e4210a56d824b224ad2bf68d47434e036a92cbc2b9c2c7496541636a57a0b1d0da746d5234cc0d3806ac06e3a550873f21d011be606fc074903a9c200a31de0e48072805332299d0a7428ce4acc22a412b582c6d0b1ca5754af505ec463d81fe85f7c1001092c892b420a0211820541aa90d380dc705eb2100116940580023222098205412c05ebc34c91a6e8d33034e0356d2a9436a92ad4069c06e38bd685ed2336918b60c5e05fb239f90e808df3037e01cb01d4e10050862067c824f21c4042bc953e1aa406e2125a8bd78200a37c81c7607220207213d8ea9438ec0e4404f6143d049e44c98265825641c411c4c8df306fd838fc1c7c09ee140d23a00801093b4279235c91ae6869c069d8366c1aac0ac742570496820c0500926a0401826106928238024182054354824b41c900e500a3314c50a2604d39eeb86b7a35cd1a660d3b069901ab01aac93620802849e466d220b8119e04500220a2bec095888fe0213045000cf88a9b0895815b90a028aaf13dd04e004e3013900f708f8f465f02aac53142a38176c089b12c70401424f2336919360cd3432e032f80cf8851a02a6014910adc8a47423f023ec09bc8441425623178084c084b0427813108a242cbc5a7412b10cf8865c05e506928802856e820c0a07871b01ca013ac299a0dc4a41346998dcb86f12379d1a660d3e069901ab01aae04965112092b835d234f836b421384eb4244c495c2a5c11f6292e08008d52035a035bc092c84f244f1a209d25b410010de88deb46f7234cc0d380d3e06a901ad01ade0d37035701259125684f244f1a209c44480a26135f155d17ad0de2521886f283362176017ae86e246e3a34cc0d3806f4037903339199e8ca606438676824e25f3881841780160e2e1a17b48cda46270313c63b437c91bee86fe46f981bf01bfc0e92075381d0880a41001127685ec4336291cd101c080f04438111008c886a246a32351d0d488d33069b01a701a760dcb037a01bb81b5406f2037208e7017ae8bd645f7a17600bb40c2e033b2344d227410010bd8a43a42040204848d8246917ad05ec522f82f5d0dc48dc7469981a701b960daa11ce02fbd185c0aff163705ec43362176848908ae7059b0915d185c90fa0bd8a44d058da2bfc17de8dcb469981a8816941192482a333a1b54a3ac434e02af81a8e233a0cd8a44202c72369d1a6606f4232d05ec4336230b818640bef46e721a701bd6465a080085ec51c0890a915be057002c62369d1b548d33034e0371c17ae8bd645db017691e2417b14816241305eba2f590bb00bb602ed08f111a660da706ed8378847380bef46170163916368574060d08ead19948a6f1927040042f621b891b8e8d33034e034c81b548e8e127685ec433623ffc0be00be6061b08f7417ac86e246e32371d0dc88d33069b01a701a7606ac06d901bb01b5e0dd706d501bc80d48058e458da590845928abe028903339199ea3e011f1011910b4408b3025422ed8242a167a166408c60b51066c47ff8344831a424ed479a0bd743712371d0dc88d33034e034ec0d580daa035202c6d178e0b4a110004a885db0176847888d3303510369c47808b360b1d0d3346e9093b433621ab00de8467e1276949908c9093b446721199089804bc095105811637066c46e5a37391a66069c0371037ac17ae8bd642ed105e85eba50605eb48dcc336410010bd88b06060d01029199c8d3246998de291ce02fbd185c0b1b42c722c180ae8102a15ce0c320b1d0d32469ba34cc0d3806a203710356ca31410010bd88adf02b8128a873f21d011be606fc039601c48218615ba0ea48eaa46f9837f81c340e2708618936849da19b11b968dce469981a700dc40d5b06f582f5d17ac8bb602ed119f8371184b86d3a36a91b568d33034e034ec0de80dc706f302f5d17ac8cce42ed1277853b88d7d3094113e4519a1d391be61c9214ee0a624c25044f945041ca21ffe0d6f06e90277d09e484d6186f21bf080304014417820c85bdc2268ea64100510f686f608028872021e040e85e7042440c78a344474fa1bf118942f3846288e7e46f981cd85abc1001459221e24351235191a8e8d33069b01a701a640d7606e581bd00d7c0daf06d5027ac2c42232703db2226813ec9f68026a22d482f622f690cd88cda462d8317817ec867c430401a2017de8676430d02b9c0bb40b1a42ce216802f5429f866bc336914fc41be1cdc2d5e17ae8bd642ed11968695015881e648fb207ff03fdcf58c8b24c25c1001454808ce444b010291a648d37469981a701ab6573a17b487524753a37cc0df80e9203a00406431e437dd3b4a40160ab8055e02b1058853ad206f446f7234cc1a7c0d52035722de86a3241382cf42f5d0dc48dc7469981a701a6406ac035501001127684964495a238c11cc888211668756119c88960226223384d50828c205439f90e808df3037e01d381d4e7d36180e2fda2cd08a7e236d0400449da1b890dc88d33069d834c80d5806a4046721199112c044c04598116009508f3b07cd040a82ec0bd7849da1b890dc88dca4699834ec1a7c06ac035203678119c844c025421e410a705bea44b017b20a2887e63d5e2f5e0d489e95069d9d8e90fc235c90d380d47449521e24351234cc0d580db20254222cc178e5b1e0800893b46e5a37390dd08d33034e034f80d440d5b034f01199095088ae08150bc70459817a92d5e11921cec8df30e9d04a8445b01200eb9435bc1ba41eeb061b89e685e5018d8b3a42fbd186e8dcb46998dd2854702388158e8927428f214a05194354d1a6c363a0a8c13ea0aa82b1e0800893b42f6219b10ba80bab03d30116008148d324699835bc1b3e0dae112c059c844b08ce85fd0294829048814577c2f3814f40c9b066ba3a791bec0e4f039d039e81496912b05bda2a5c5df4233908cc844c049da878911661fb243f11fb01adf067645e30bd682f20bd682ed07a4425441358446e89df45278a32829f057f0b03c17b109ac0a3e45fd09e68200224ed0cd886764eb481bd11bdc840a4699834f80d4406ae0fdd0466869981a890f14100112768472047101029090012a20bd89fae13cd077c07cd01e412df486cc46cda1b391a66069c069d834c80d5406a4024b257ec495c1a891a8c8d33069b035d80d7c09eb09f51e902c85060205fd89e682322256c47941768340c113023242aac155e04ac428d023ec2924116020547a410f1410010bd884ce43c10a72029c0f3282f6213c913be85fe135f08f2092d040a44d589df849da19b10a80054107d9234a80bd48ac746e5234f86cf4119908b07b3e080085ec44cd89df824f214f011f4056e449b22a5c8cac22b8112c102a08b07abe32f03a9e1be637ca105c09364213040e831b015600c74856e474b237ec72dc165859fc100519b4884e042587b2114348636027b22a6c33e421381096286a0874103a19b4871003a90430c2c9c867c4387215600df80e5a0add0dfe1d551019466d231680c7486362dd105884185049e423e08689122e04ac445302ee825c437cc1cfc58c2126e8ad609350af6023e016511656849a50c204c11171e0b7a45bba2eec3284287d1436845e427b2245c18b68336093c8bda450da28790c28045e44c38245c5cbc7f2013ae04f61437049e45ed211f009348b8f097fa2de916ee860604b71cef8200a63303ffe0401424f22f6919b48df2038801d48081c90c30b2722bd808f81194070da1c390b288df6037e016180e740e5a05fb27dbd0c6c111c0cf90aaf09590cda45e7038680e8c0e92106e024dd2c9c849c431d218c10b70071144c9033b81bec0e77039f017985c9c2f6919b48e624731a39993e308df306fb037ec15ac0ad7056502b3c14ec0df2070701c400e2c0e36071d81c881cec0e7e074d01d481d5c070003ab0387842468b0e048d0832d117620c208a002fd90cf8862c3e470401424f2103915ec047c024d2245c08bc04ac508b213d94110045208390a1a4d099d4f8b5b239893e308df3056b839f8bac439891be60e7e03a904014b1841005093c8bda466d22f380af40bf64635830ad143e8cbf0214022ec0cf885e602562317817268bbb031d22dbc2e363a4e1bec1d5a0cec8d0f45e3174f85ed21618163c0b8f05fb2804d0c0c2dea18ae2cfa093c8bda42ca215e80b700bf645cb22e4d18d6061404c38a1f866d238681d24164e449ba18e90e228e2742dc031781bec0dfe073b83aa841482e5a0c74983c0935049e4731239991be60dfb038803878095888f6093509d206359f6d824f233691cfc8e7f43a0237cc1bec06fc0705838681c660e3f0731039dc0e240ea7024d2165111ec057a02dc012b108a809be05c9a281d1794825218568cbf0cf905ec43362116008cc86a24699836c81b9606f405f7a19d90b080bc603190b52831d2317833e42f69083887004380a37d80df80e63039081651140e858620a10bda466d226dc17ec8586063585f700c748c5e04fd019f13a9e8bca2c7b0401466d237fc1c3407140719839880e6c0e73039e03a181d24074c0755880f140c2040e423e02bd8136e049a42ca22e3c16f48b774342065085ed21be91bee86fe46fb01bf01bfc0e2e038903a9c0e842052457b026dc2c801652093c8bda466d226f90bf00c5b030307f210c620636033e2343d175e0bbb02562755d122e0a1704c522efc16a4902f0bd50401424f233691ffe200c020721be91bee86fe46fb01bf01bfc0e0f072303abc0e240ea703a10804d0c100c6b031d231780cf886880b1ea2efc1794045e02562287911ec04fe025c22ebc0bd486e24699836c80dd8063416a50bda466d22fd93f908c5b0fef1d5b8327067c823e02bd80838849a42ca21148171e4bfe080298bc0a20863302ec09ff346f9838681ce6073c0b27243d90e2484ca037e037dc0e70172c081d040145ed233691be4071003a9010392186164e457b046501c36859446fb016181d0e0bf644db8316c181e863a43271f07849d2127111ec46561be48df746f981bf01c3407122c9d089a02a307ba8465c1c711c74961e46f9837ec09940df2038803878f8342f691be48df7437f237cc0df80dfe074903a9c0e8410052f9f07240394028cc298422b825441160233419b10ab40a8f052da195033b437cc394435bd09508d330d591f9f08011eeb3ed305ec4336218f80c800f6b43e227d08113405460f75028f92c8486c64e3b9f47844b011303f021f98422c010293bfe7b3e0800893b433625c182d260466425421a89178e0d3302f5234c81ac60db2037a016680bb4040a42d422d390cec8846068b18df849da17b1085c1f47423101a692e0c1693069b012a11b4c0db305e3817a90b345c26119c9b8c13cd1b8b09e5063a431610eb82162287d1c0e86fc1c8f0c3317df0c56054909f782dc0b9687c5a1e301ffc07b643e62151833e0089a0b212232d3e8e88b33b190400449da11b01de48ef644d39f358fa11f2a8699996c8200a20d8106e292e08b45c6619b48cd7466b2325c844c14f02f167c462d1610020a3414923c18232e0f8289a70f651e391ed705ea422d170682f6219b10c480c4b0b39040042f622b7c15c40f62444d0b3a8200224ed11ae08da03bd23bc91dec8ef74c60a15183b20147a0f789d9e42708f968200210b813be842008cd049e466d219f10cc4064e0687a2eec09588917024d22db85cb439891ccc8df306fd837c80e200e1e08619f0686f9237dd1be606fc070d01c48218612720a9c343e3da4336a0c6c19f20802849e424e224e9122e091a0256223cc2074336919ae8cd64325108983a724494b7ac10010bd89ecf43512351d1a66069c06990372c1ae4040a45f7a26ac3da817b20d448d464699834d81aec06be3dab05463dc30546044d067c0465c17b11ffe043602332351d0d380d7206e98279913be8c16186f09eb13e709e6460b09df83470347c5c9437acb10c1001127688ce423322258089808b32013040144258213850fc26f8503c1001086c0866079781e441e560f1a0205234c91a6e8d33034e01b881ab60deb0b109eb3845988cb85eba55605eb415802a9858860800893b437121b911a660d3b069901ab00d48040a42542224c46741039161c164a17ac84944b700dc7846725abc5eb445203a7437cc7314233908cc88962fd50d33037a16218352259b81a7606e417ad05540ced06a24352234cc1a7606f4037205884c25c10010bd89e6145d383b5c0f080f4e03e901f700fe80fef079523d99086c0538044d059090d448d4646a3a34cc1a6c069c0699035d81b9606f4035f035c808149621026a0277d13cc8c1605f7a18a813ec89eb4505996c866d277483bfc067c4f1c278ed093c8bda466d249d90af40b1e063782fd918d606110c18016b83c928bbb068702dcc09589e113b8d0d0f42de215380a9823fa080085ec4351235191a660d3606e5836bc17de8ae216751de915f709a71f0d09a70f89049e45ed23369179c1e2405fb2137818d606110309076d50b280b57063d2342c16ec85ae4bfc012b1096460020802849e45ed22f380bf0062c063d2303d1374854c0687a2eec09588c6e45aba2abc11760594442b8a1a824f212f8098215ba17ae916e1ae510480d83040042f622fac0bec0ee2078983f491ed6886f0ebc8590908149c770d450401424f22f6919b48bce0677031a81a3e068e034802fd93bd21dce0ef3212b1177c051a45bb212380b5c9031172f0bda430203038eadc1005093c8bda45e70773809588bbe05bb22ded0b5c88fe448f02e5d161c085305ab8262918f48ad206050a4785ed233690c980c96201d049e4ee482ded12d404b20add049e44b3825bc2b74127917b48cda42fc030980c220612057da10b1165488bf4c18025f8130c05ae02b7234382de42f69179c112b063d2303c17ec8b5743090594866d2335d19ac9123464b01a380e80867c437e0ea78513814487afc31b919b48d1f03470b9782f6219b10c7c0c7e032001ef11f2c87c447b5a154014d40546052ba28f90d908d330d8d06e417af06ac0951093b4336234dd0d380d5b06f5812a10cec8a8e02a91d69824f223f912a4096a02591172824f233690bac0bae16ed089602ba0219c119c841646a3234d869fc24ed0d580d630c6f84a88352267c11a76069403670ac78699234dd1a66069c0366037accecc10051cfe874246fb037f81c8c06fe0ea9040e85e7031e9181e857a16af0e0b0719838fc08a8679a2c4a1d2a08028a1e44290a1b870701c8808bc287a080089a7080da35ed0d7c8d33069b034c80d70040a42170271c4efc1518e70c6bc43a788ee632eb0bda466d27359188e0c4e062783b6c1dbc078607a981f500fbc0fe707fb02fc817e60cef0bce8335d19ac84c8064d83e1d3a32063a4288028a80a2c0a2e0565815a01eec87b442a3029b8e8843a490e948df3037e01c401d34070e0b270660466341005093c9ce103e5265c033028e1a470da37cc1bec0df20388038d80e480728073781c001c54071a039d028cc0b5c09bb0e768103913ac047c02982245809589cef420d025b85bbc107116e412e2107416b50b109ce386b7a1ae11a660d3606c503638146428fa08b418f23097040042a8067d5085c08660b5a810292c420d324563a34cc36641005093c8bda466d26609110c044604470223c08900eb203ae01d900ecc076c03b701dc8102e040c04a98255837c607624df905a682758176c024e224e911f40760453506fd82264874e474f23a7d0ea08df306fb01bf01bf60e17071b01c881cec0e7b03a203ab80e340720073581ce81d0e07560709039681cdc0e3a0248a70d919dc0cfa064b071c838ec051402640711817ec8cbb0e42a28a80a2c0ebe427503aed33ea8c2b443781618767c10010c749894062903aed0a8c09a7044d067cd09f8842e0433035ed08148d331a650cda4517018e90d0c6b6217b48cda45e7018c438b68a2e027a2490108d018940613013b1137e902102860303818f4856e468702cfc16ec8b5745c7859485ed22f380a2804c80e2302fd90c2206120635817981d7c845a05c92408d0b7006c142ca034cc1d9e86a2043784668316070fd0a2c056804dd0343d16e6303e31280ebb44dd01518181e99f002bd03b3d10de590a0cd88cda433e21a200cb81c1f4318818d81d7c8550028a0132008b410234360a1b091a660d360366037a82c42067645478ac785ed23369179c1c0a4517013d124808468031d218f118140bf644dfa30a818be09fe02b721a4417248b5742dc0594828a0132038061c0442752156050f41438d02c2f6914540516056583af909d40ebb4349267d50b90086f061584c20767c1d492f528df303a7113e866d239f91cfe874046f9837d80df80e1a03a701c301d4e049c466ba3359213c124619b49b120deca39f91be6074e066ba3359192c0cba0cf90bda466d22f382d3413ac0bb605f510938893a43a723a791d3e8750448d8237c11f40df306fb01bf01bf6076a43b0238d80e4807280737839ec0e880eae038d01c800e540e5e039d03a1c0eac0e5a0737038e8146605ae0dbb21440145405160517028bc15960568075f23aed13740a6e04d38132037061b8a05312138013ac8c2a0dc9231cc37301a600cf90bce064b0343d0bb80b7302ca0b57859503b3d08b4086f02332277d1a8e869c1ae50bda466d232e80cbc067c45fb218b0dc042f690c701af305ed2336917ec89d6032602989181e8cba05b98343c33e42f6919b484c80d9206ce00cf88cfa064b062501d768a2702a302268368c9b60427a24901137e8c0e052f02dd91a1c15ba0bd88bda4336226e814dc09a70da602fd917ee062c0d5fa303d1a66057a06e581bd01d9e8bef433b232b8d62c31ac1d7c96ad022d058842ea265b217b48cda431d218f10d0c0d0b0316015b916ec8bf6452f8297815f68b1e18570cda45e7033b8155c0cba02b722989153c9b260d941a60837a25ab51a660896035105fa8233418d818d4275a17b484e62c930bda466d22f383618067c4557032e81796056e453121a49153c8c260820818d817ec89d644d9050283a923a9d1be606fc03a701d00bea42f69192c062e02ee0335d213a074e474f24eb02ed80df306fb024e90c7487240394039ac0eac08fa059fa343d1466057c02b202fd9184c061114c50401424f2262c132e05660569015b0132404ca0cd822218088c088e044783ac80eb8076403b301db00edc0ede03b903b98102e040c35670cda43a723a790ea08df306fb037ec0e480752038d01c801c74051a033e213d12e521894031609bf8c098bf682f6236dc1b9605ac05f7a160483141b181bb60c8f0a43067648c186e28290a1b191b1c8d33069b01bd01b34676619b489da028a06a451cfc8e7f43a0242751be60df6037e038cc1c7e0e6203a301d381c8c0ea7066ba33591936064c064b01d8133cc067c4318229b81d768cba0b5b015180ec499fc1d9f0cda45e705a682758176c0cea21d391d3c8e9f46f9837d80df80e36039101c900e500e5f0737839d81cf60752075701c680e400e5e039d039e81d1c07560737068a40ec49a514677032e834be891b0497016b834c40bbe0b25a16f11936064c0cf30684857dc2f3834b80bcb0d2509374531a23e8519c2f690c6c0c6a05fb227580c98057c05332246c125c05ae16f50cda433e26250192c0ebb4cf882f3811341a380767a21bc2c848d46469b01af834800b5718f50cda4629018b01a16101b057d81d8111f42dee179c05e60d1a02878d02c68b5197c1755448d831bc126e91410b951a2b46359a0585ed25eac5fb433690a4c0a6b028d05ca40ec099e6075da151833f80ecf4b5b022683424067c467d067c01196845a075f2287914348c6b13af0bda466d233b8341417c805fb218c018d418ea2eaa865c0d02018e90c6c18601d7d0bda4318231bc0c08064c0cec21a490b8c165219b4886f0cf9819f133ea0ebe431b0a1e827081540cf1433e833e0590a0c5c5b9a0cd886a24352234cc1a7606f40367058840cec8552158f0bda428022819181426fa0a8c09a704efa35bd1ae48d33034e01bd01b361621158f0bda45e7031680c085ef217b48cd7466b244f82fa8113243210326c0c98076243a923a992f6e17a903b022fd914d60df306fb03b3d126e86140bdd0391810de08df050d03aed1d7c854604d3813840a4289df46c7234d835c42f6919b499750bce8430d0e2087124713a37cc0df80dfe074901d001d54113246270313c31d43ffc1ff6077003eb03fcc2f3a19960cc12661c861c100519b48adb0695834b80cf887524753a3aa91be606fc06ff038681bee0e272d3707124713a1bf01bfc07402ead12512cfd049e424e224e909180916047b05084256429f80a783e2e0df81d02197c16f519ad0bda466d219040f30979d19af079643fe21f292f3a40920800893b42f6219b11a6406ac06b181b041b640dcb06ef81bd00df0184b46e3234d81abe06be06d781bb81bde192a0c9e812a10a9009634ca2819d9178c0aa7063381a3116a4850a460d0211c17de840a4315191882f62315809f88b3e4340a28ec0c040b631925040042f6219b1178e0aa60c6fa64b40cec8a92062b013f1167c882a030101029108c60ea0bd88c670c8f068c849da17b10cd885da05db05c842ab0067642542319c0d1898df45a9214290b84643214d60550158f069c0d610400426a013f11afe86c0469d834f81ac406d804b1a105059f434d86a9c14a80c1c196a178e0aa62f77040042ae058850de88dea46f5a1bd91a660d36034e034ec0d4406c2069b835e808cc88cb444d0225813d4040a441f0a0f8200224ed0dc486e44699834ec1a6406ac06b181a9008cc88cb444b01130081484a8420f02f1c154c25ee178e25ee1aec06c12edb0400442f810d0205410011276986042360116830ce186803c6229c830d60eea4c6605104c5fc2b6c21984016318c8d93434e0d86848d9892880c2630513d48d92469b0d7782708154052b461ac1dd498ba473124494b51c33692eaa974a0ba7043302c9c8e1a470da1c391be60df6037e038ec0e480728073b01c801cb4074a04f7062350dc486e44699834ec1aec06c103520232d1124089a0779227a820300ef7448d862480cf88c5e054d8a06833002ab814c6856e454b0a3385ed219b117ae8bd642ed02efc178c0676437a237a90dec8d33069b034ec0d4406c206d9835e81196889a02cd03bc913d41018077ba246c30e005944b7d8b9785ed215f80b0c0b4f4c190bf6821b024ad2ad6119a0d3061921a4c0d2a03c6261282ddc60b608b417063097045a0b830612d0800855c0b10a37a91bd686f64b56a34d80d380d3b044d022580d840d3706bd027a8081484e2141f158c17ad0cda473f21d01213a8df3037e01d381d4e0cd6466ba1970836c30ccb91c37d870dc5fac33e41c390df81d2a302a19b21564091f0330058f4172e8a66458709d683188316c31d41005093c8bce30450400449da235c08d80eb20bca011681dd48538021b05b84233410392ff004ac42f30153817760b974687a10a818de422217b485f8302704dc1497180809da9810866d233b80c585d420bd898080b10817a90dc48d3306d90372cc00c17b11bd48deb469b01a701b660dce0b4a0b52866d22f3819dc054e02f3015b9172e84901567049e45ed23369123c0b9744bf8261c09880bca0216215b90cf88c260343063a8200224ed116408af0205234c91a6e8d33034e01a881ab6104f119d0d66434e0d938200a3a490e948df3037e037c80e6410a8081d0bda466b25e7c66bc34d81abe258e20a018ea0802893a424e223cc0918103a224618f2179c057a03260335d0e9c8e9e46f9837d81cde073a073d016b8177c2dda2ee625ee1c660e3f04df050085ed21d492f520df3049ba1d3819ac8cd74326016e817ec8c270b29057a0589859485ed21d491d4c8df306fb01d380e180cd6466ba12450c98065e17ed040143a721d451be60dfe06f901c401c3e10c32d37145b09d605e1c2264874e46f981c402f1610c32cf90401424f211b811bc24de0802849e45ed21d491d548df306ff01d381c4e0cd6466ba193017ec8c2702ca216e812748937446f10c38485897b83592359d1a6c0d3b06bb8361c13d4283e1d24874a46f981bf00ea40e9f226507104713a37cc1bfc074e0755116d85ed22cad16548b0e02c30483817ec860418f50b530b1816f38755113285ed22cad1654857a2c81104811970c6e0c750baf0bd507104a10a37cc1234432208028bda4861a2648099407104388a1c491be60df6037e038681ce6073c07030383c1cee0df7039c022fc2e58040e448d02c380858893742ca216e00af41647172d047c0982093782750c2b864d823e819ae8524474f237d8727c30bc5f7c3278687c2a98154e500e0a902b1e13e68d46469b06be86fb01d58687c17b10cd886240625018981ece889a0465a1a891a8c8d33069b01b040d7c0a1342ad09f782d422d390c182c2e080086e24372234cc1a760d3203520232d08cc88960217040a83309134849da19b10a800541158f09aa17df075148a3116085a982f6916568b2a457916408731239991be60dfb03a901d408b6c19f10c9c05dc1a1f093b4b44a5b78a4fc2eec687c55ac493c1a70355422a825c411380bd8866c42a402ed8158e89634553823880cec8c560340a13f10c02324a1ae40dd3061b813c913cc84e2026a040a82a40225c4fbc17b10cd88c4a062585a8849da19b10bd485da05db019d909508aa706338142912f690230271091285a996228200237ad2d5a869c0225034dc20541a911a761b92080086f446f5a34cc0d3806a2069b8232d119c88af2d1504014731239991be60dfb06f901c401c3c126c28350e624733237cc1bf6075203a8113286330bef820021ab11ab68d33034e01a881a6e0466421702198205417b10cd885ea42ed019d918ce0aa702852408c0d188c1b0cb5145b09d6059c8200c19b119b48bbf05e3019d919f4067c432e06928816875089da141a8200a21e810e6103a0d448d47469981a700d5806aa2abb11270803093b4336225d80bc8092b433b2460c6a941001127686e246e3a1b911a66069c069d834c80d5806aa0352024ad092c89760254211c012b657d22186126c21ed0bc720c7073a073d12ff827a226c85fb418505fb424ed2c6619b22480961409e9089a051388ce82c30bf685ff8c57822608ce865f831a8349410010bd88ae316b505cc0595a10050b9858a615e6103a17640bb327ff0d3e0d5d0e624399237cc0df8075203a516248595a49d815ec103a1a66354a120e102a0df81cca18f490410c7905781657066c469381a5033b412790e388e3a46f9837ec0e200e1e0861812b1122e127208028bda44d90136017ec89ce081d06a24352234cc1a7606f40372055605ebc100510fc0877081d049e466d22f38150e054402550255c099815ba0ba05182080088ce423321044107e102a0d440d522a8b040a441f84648200217b10a7005140ae6057391a660d320aeea1aa91aac869c069d8351c1ae604664467213c913cc8420020915ba8200224ed0bd884964495a55bd12ec0d47425421a7008e00d720279213380844102a0d440d522adf040042f621ab11ab68d33034e01a881aa40d6f069b81199119c84964495a13c913cc8424041581338205410010bd88fff056f02b7c15c40ae3076501d980efc0eff03d081f380fb80fbb03ef03efd0fc207e2020302f7c0be4153e03c8a263c2aa456661b4e8dab4699834ec0d580d562abb159005eb21b891b8e86e4469981a701a7606ac2b0515894356234cc0dc4158a17af09a7147d0bc729311584469981a881aa406e22ac10d4e037a1580835501a90ab7c24ed2ab00bd746e32371d1a6c069c06d781aa8178e05e00254255c912b62cea09288496429b0913829c01259125685142a8711330d550da746d5236ad1a66069c069d81ab01a8e0dc706ab02f5d2aba8abe28bd093b424b224ad12bc09760951093b433622f1c178c04a845db867683362349c0d28056002b1019d90de88dee4699834f80d440d520357012591256893b42332233912e6095b095104014336213202a308d26069381a501a54067647e3a1bd11bd48a7e0699834d81b4e0dbb0370016301f668876021f01880174c040e4a30037c91bee86fe43ed237cc0df80dfe03a703a9c0e8411d308b68fb68a2a854412a2651b20c3c061c17ed0401480ba10f88014100529f4146d0207237c91bee8df3037e03a481d4e10050a66a4f9d2a028b9e29f70fb342c6246b40fb494ca45cd817807db414d00a780ad6056b82b28159e0932049983df90802849e4a3681450081c8df2437d237dd1be60df6037e01c501d240e2e038903a9c27ce8bc705df853450d588d33035101b8808cc88ce45eba115811240baf04c5012e0256424ed093c84a84a4393ca8a65048843ed437dc2074100528da040e46f921be91bee86fe46f9837d80df80dfe070d03a480e9c0e2e038903a9c0e8410c30802844c81f8e85140539052bc9f3c22c8112e12a21276849e45df8525d11fe149e469981ab01b7e103c07c7250881f6c8917025622568178e12a2127686a203710119917ae84bc05e31403824f224d911ec08fa025623df912e414874356234cc0d440466422b02629155e045a1edf093b425422a3828f00bd74372237291a760d3e03520367808cc8ac7422b02a7c4c5419b128bc8bb7035121a911a660d3b037a01b380cec8d17158f043e07d9a16310a280da746d5234cc0d3806ac06a38371c17ae945e17ad06fe4805145b849da1199288a233a1be48df746f981bf00e9c0ea72265093b443b03ecd0b18851406d3a36a91a66069c03560351c1b8e0466446722f5d17ac84bc025804a8897ea50f50e809251437e01c48861c4d9c279c04c80230850592842093b424f24f551c34870e46f981bf00ea4074a09f3a2f1c0bc00bc607db2245c0958895a025425018356437cc0e9c335a0cac2e2a080287104389237cc0df80e1a06fb824e908f8103a0bc405e12807049c470d21c391be606fc070701c400e2c075203a504f9d178e05e005e303ed927f68d33037102f5d1276866c45db01768095086764357234f86f7424ed093c866c466d23ffc0d580db2037601bd00950867644ad033e80958867c48a021158117c8b4f42820634866d23ffc17ac86e24699836c80dd805a645a7218c408b40f6f431a228a80d10063a433e231488604127121ec08ff07db2178017ac9054170f13b407e3a132027924a2e12b412b20cd893a64288028a80a2c0f6f47b121168113408cb4351235191a660d3606d901bd01b5e0b4f459d2319c0bb419da2758049c4936212280e20908606f981d38899438691c3e8df306ff01d480ea244ca17b48cda482e812711c34870e470f237cc0df80dfb073b01d481cb4074a073304e140c74863108fb044581f6c867c4587033e80b28919a42bd034cc17ec86e2030882f59177e2e5e17b48cda4629043000cf8868809bc22efc0bc00fb6458702e5d20d8165217ac86e249b9a34cc116647ce1276866c4371237191a660d36035601bd01b5e04a8433b22edc2ce4100517b48cda45e70262c099409970569015b0218687104388a1c491c4c8e2746f9837d80df80dfb06ff0382c1c340e33038e038fc1cc40e73039e01d181d24074e073b83a281bee0738071f03aa822640fc749838103925140fb345a98115020ba0937447d04c34262e063a4629043000cf88bbe034404ca50c080c0702ca22dd9161c16ba17b48fff05fb226f80c608b0f0280227b90a0809d20615a32fc1f6c91f642f0018d117ac90510dd90bda4318847d81f6c8b0e02ca215e80b700bf643088b968200a2f692480885704e7044d02ca411f0126e928b45a982bd80b2892ff45c785ae866d22f3888fc4b911316056c0861a1c410e248e2746f981bf01bfc0e62074901d001d540c7a431e240500c620f624513849c823ec0fb347db249d888041005093c866c426404944253212b846f9838680e9c049c449d243d811fe08f6023e023e81f6c840e47bf237dd0df807120753812b12264091607e3a3e3914de065605c5236fd0dc08d33069b01b881bc40dea05eba2f590ccc85e1033f06768200a37c80ea4040e423e024e90e1c8e1e470fa1bf01bf60dfe072d01d281ccc0751089903f1d0a2812a0428b03d8924e411471f670cda463d218f118a4063108600445833e449a11be6071003a9049b11c3c8e1f46fd837f81ccc0751089903f1d24ec0fb34437816311b4e8daa46d5a34cc0d380d3b037a0371c1bcc0bd745eb219b114e4117f461b033390cfc0d130ced0bda459522cad161e44d210de058c46d521a701a8e089a119d049e424e224e9091441fe08028e1a073101d38093888ff0245021580918091a084302ca81f1c8fb6489903ecd1f8e886f032b0163117148da746998dbf8200a12791cfc874043a1237cc0df80dfe070d01c480dfc049c449d223d808f804ac4245040e851709e7849da19b11ffe05e008fb22f590dc48dca4699834f81a9c06ac06d9036fc0dd806f406cf02d39170e8b8644b983448121c84a8433b218d10aa00a4e054982828563c19b11ffe04c802ec0462c230e8bd746e3234d80dbc0dd702d9233ec62bc2ca91656863c463d218480c082fda08028e9243a5237cc0df80df2038801c380e6447ea080287524753a3aa91be606fc06ff038681cc40df7071382cad081c90c3239b0df31d2505e008e0240bc5eb436c85a7410050cd88d27034a034a80cec8fc7437a237a91a660d3606d3836ec0dc011d343a721d451be60dfe06f90387c23b2885a02c60449c7d9c1271127488ff046f82e1d179e2d9a19ae8cd64321019480b648bcf170d083612750401438701cc80938885616550e9243a5237cc0df80e7e03a903a7c853c17802d3437c91bee86fe46f981bf01bfc074e075381d08853c37c91bee86fe46f981bf01bfc074e075381d088b6c24ed0cd88da746d5234cc0d3806ac037a0371c233a0bd745eb22ecc176404a842f20676849da1318131c12a20cd88db2037a01699178c19da122e12b20802849e474921d291be606fc06f901c400e1c45320bb0089a05eba461059d4176017ae859c48270dc6869986f4866d21a381a3e172a14e40c36058ba333d1b568d3b1bcd04c40bcd0bda43090b1282d922f5d0dbc8d361b8d0ab30add06d4469b06de86998da7834e0dc785ed244e866d41005093c87524753a3aa91be606fc06ff038681bee0e2722990401424f21d390ea28df306ff037c80e200e1f22990401424f239f90e80874246f981bf01bfc0e1a038901bf80938893a42072245c85ec37cc3a942bd8595c37f8123440b213148b9342b202db8687c2ac81794262a17b48cd7466b21930843c335d19ac865c065d819f10c942fda0af42fda0d38351e17b48cda466ba3359192c064c0833067c866d232581a162dee214c336a10ec043e081d0df3038810c385ed2335d19ac864c20e10b7745bd21a105df4193816f68bbb0687012b1155e15ba12768cda431b01a401ede856e42890116815160b4f46d9236cd1a660d36035101b301ab408cb453901130158e8aa6095107104388a37cc1bec0e62039802ca90b0c40aa0b288b8f16ef0401424f2127112748917047b011f00958840e438921bf06fbc1005093c8bda45e7038691c36870e470f237cc1bec06fc06fd837c80e00073a073d01d281ccc040e431e211f015ec0b5302ca2161817ec8c07060502ded0838896e177d07524843237cc122e0e1a093906310810841347b7c15602b741279132404ca09590cfa062f042f07b1423cc256424ed0cd884c805138226816768dae46d7a34cc1a6c06ac037a035181b8c06764465a349c178c08b3083185ea857b0594883b8cda874921d291be606fc03a903a7c19ae8cd6464b1089866d239f90e808df3037e03a480e9c0ea7031d2335d19ac8c9620eb0cda474921d291be606fc073f01d481d3e41be0cb819f2197630ae19762fda093c87524755237cc1bfc0e1a07139065847b04ac824f23a490e948df3037e01c400e1c419619ac90740347067c85ed2335d19ac864a03088bf6866ba41a81a0e19f20af40cbf17ed0bda466ba3359180e0cb717ed04ac447b093a85db04a88336236fc0de80b8642f08676847f8123012340f8e47db219580bc00b8a45eb241446dfc34d80dbc2d9a1a661b8a18b62fda089812a21a6c36be08b40512023322d3d205c1a8a1a661a8a119c8daf469b0d4686f98e1a86998dae822e04a885ed2336918b4062e201d0bb717af093b424f223fc122c091b025623ed912b40b8742f104a8845d04ac842b8a66848b04ac8371234cc6d9437ec7334387c24e411e825642f6917ec86040595a2c9d173c2c4e197c335a0aa004e10a150bda466d231ac0c6c0bf64316067c82a30269c27e431ac5fb4144480642f69187c0c3a17ed0bda466d231e90c788c5b062f02fd918d419f20aa004e1141f0dfe0e85040a4254234dd0d38356e19b486960697867c820721d091bfc1bfa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19400 23495 == neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19400 23495 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = false) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 65, 77, 79, 80, 88, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| pos 44 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b32 b38 b39 b40 b44 b48 b96 b103

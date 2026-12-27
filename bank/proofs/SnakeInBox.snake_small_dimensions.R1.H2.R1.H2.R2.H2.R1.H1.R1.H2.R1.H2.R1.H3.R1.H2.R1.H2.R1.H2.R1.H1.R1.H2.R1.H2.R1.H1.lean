import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059469) (leaf 114909770817677))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579275))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 135802505322675))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729796874309) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 59929625501773) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567638062))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4522389) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4522429))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4522431)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4538821))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4456921))))) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 37716295688) (.fork (leaf 39327498320) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40535769206)))))) (.fork (.fork (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 5866179))))) (.fork (.fork (.fork (leaf 48861127243) (.fork (leaf 6046425) (leaf 6128355))) (.fork (leaf 51008873041) (.fork (leaf 51814277715) (leaf 52619682389)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6669093))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89505ea4c1a616420a409034c207415520a4097d4c5c942d461fff0ac98764c28c533a984b88256c16b61e6b0fb582a6c29363a510a04854c414e13ea9860085eb411521f291d54c20743ad20a409954c300479120a1904b4852a4148124a9948885b8a71530bad0b51859b43cda14629f94c522c2d1616530ba982ccc2a6633298f3885ec417621e091a94c26243de125298f7882f3428c529298f1e850f4103921298eb5829027c53166b0eb5879ac16d61e8704238bb4264530b6b0f4d8e94278530c01054d87a6c3cd60b6b0b8d875ac405316711fe4c534414812fc98f3582a6a6f931fff0e16850b457931e710b5187ffc3b9a15cd1ae4c7bc428c639c98a598234c175531c98f7085022439322c905388b5243c620a9b1a48879ac3d0e2ed09164c5c6c39361e6b0a7585e1c170e2ed09464c7c942f5a16391e448286428060aa91b444ed262a26146295a4c5eb43baa0bd50f2a8fb425a9309710538859c43c622f1094a4c300412e209fb0efd85fec3cd60b6b0a7585c6c3d3608eb0538859c43ea214d11c24c50243c620a409824c704c138920498bd68256c2a0e29889bc4c300413f617fb0f35853ac2e36095b0475859c41432398984e08290253131c0318c4c500c43133c89050c8ba26153a36898bae820724d130c010b8d8256c14e21f211e44c7c942c721c189a44c73243e4924898f3582dac2e3609bb0f4d8775474a208a1053849c263baa0bd50a018700c16ba1c9d040e4b426180215070583879ac16d6166b054d8226c3b763df09b04c300413f61dfb0bfd879ac16d614eb0b8d826ec3d3608eb1ef84a0261802178704238511c3cd60b6b0a7585c6c13761d6b04cd8f7c617aa0a411d288cbc24be31e6b0a834e7c618021e870ec382e1c3cd61f6b0a75859ac17761c9b1b504cbc62b8216709178c300411361dbb1a78c29c411421dd49c78c541c160e1e6b05b5827ec2f0e1587162849dc63ce216a30fff8522c151616530ea982ccc3d561ecb1d38876b42b5a3e7184e687b346ce31ef105168518a74e31e710b9287ffc2a921d490f784b1c62da6148b10d8491c62a6214089c38c7ffc2d9a1dad0f1a8c0442d952fb18b2987aaa6f631753055549ec62f5a0b5d0aaa4aec6129609530b6548ec63e4a1efd171082c942dc925b18e458e6c612a6094a94d8c78e43e4931b18ea987b2a436314d5046a85f742f4136b18600825c411a2175112a84cac62f5a35d10f514f2c6180209710bc38211c288e1e6b05b5853ac2e361d6b04cd888c24e630c0104b887a1c170e1e6b0a75859ac15361c9b11184e4c61802097104fd877ec2ff61e6b05b5853ac2e361e9b0475888c614e216710520854c478a124318f3585e1a7063169505ea4a0c61662165505388d2843ba92fd18a7582cc4714127d18f92874943c5a1e4899e8c5eb415461ca30e218f2426ba30aa30e5185b0c138631d18b7187e0c10393ed1854a820725da317ad0f5182a8c394608430e2188b465c2216e29e68c7a8c108614130e7a4934668a21ea29c68c79ac15363a509868c5eb415461ca30e218b4426ea30a6513a8c7f143de13b518600825c414e216710a9887d4429a225518a04829043d36315185b5875aa42a317871a48879ac2a6226518b8d829c274a309710f9285d24119214089e28c2d4428112c519b8887a8a68a315070583879ac16d617870ac38fe4615461ca3042188a424f231ea304fd877ec3cd60b6b0a8387a1c108e17fd05518728c10863b1090c8c7a8c2a0e0b070f3582dac13f617870ac38d442452316c30b714f2461386081c9648c29f41039349184b885e1c288e1e6b0a7585c6c133636109788c7d44281137118e518ac44762308930b714ac462f5a0aa30e5187e0c5a231d5d040e4d446154629111c88c5f8c2dc529118bd682a8c3946149d1708c2b0c103936118a0487d442ce13a118b5187ffc16961eab0efa8b046285a14629a08c254c129615749c08c27342ae928118ea98552a6023095305c5480462f5a1ea3053e879f4618127e18600825c42f0e14470f35853ac1036099b0448852443a42346098f0c30043e0e3fa10a75874842c3608909d70c300412e21507058387c1c3cd60b6b0a75859ac1536089b0b0d8b9827ec309710bf58706c1122084904884ad86180209710bc38211c288e1e6b05b5853ac1036171b0eb58266c5cc308910a488290415821ee10fd88212428113c6184b8874c468c30a110fd887c24281128618e1687bc260c31c0317108500a7f4309710a8382c1c3e0e1e6b05b5853ac1536089b0b0d87ec4112214910f848c6861422140890d0c7b843f622ea18498850226d430a410b388570417a92aa1860082b043d82167105ea8d286293624a18fb582eea71431c9b05384a28612e21d31050887ec45e4317510a044dc863e4a1ea31a90823f42dc609110e09858942dc935218bd682074393a0bd50aea85e343aa93e218f3e85b8a5c4317ad0f51853f439fa081d0e3e85b8a444317250f22850a43931342186008e70416d61d6b0efd88f043e0e14eb0b0d89f06112214910b0882784148123c18bd68700c2806167d0a7e82072738309710e0d87a6c112214910f0887784281126c18b928776452812ac18bd6824f4387a081c9e60c5eb43d461c030a01859f412fa30c1840e823f42dc53f4184b887c9438361e9b0e9d82c1c112214910e0187784133214090e2485b92528317250ee2876a438b13e418400879c4143e1c3f1ec04e906180217ad0f94822a470013c418a7585fea58830c010bc38211c3cd60b6b04ad875ac14321c190f94825a414813b818400879c42e5e1daf1ec0c72043de2155312c0c754c3e65398184b887c943d46095b0aad8756c3cd6156b05b582a6c15b617870e6d8706c3a763501198085b94124a15250a0485b8c3bc2097d0588855642f3133018f9287a8c3f2614530b714d40612e21f250f5182b142d8a16650a0485b8c3c221cfd0f6c4e806180217ad050c870643e5208a90b34879a47003081d1400c2904600317fb1000c53ac11d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d0bf44ce5610021e710e28821446b2b1c8105e887bc2732b3e150b714a6562b9a0be298cacaa542e4921958b92858142a0a08569b4ac2004175a1ec91a4a4aa563a0a15050f6b48a562e4a1c830aa282f8a692b080105d685b243dd209d6984accc0444d120958ab587e1a7e2b16e3040e8dae4108d271599d287cd2762b1e6b0b354ac5629d61446998ac79ac13f625689e8ac7c9438e208e50438494562a321cd89c8ac7c943d0a3ce4988ac2cc42c192115988c8741a7c2b1409170ac511c29d6099a930ac5ffc107e15f70f9e8227a442b24151d004f0562ce20a710fa8891c2482b1f2504ad82d6c67521e6b0fb5823242cd60a9b0a4d8d59257cb17ff0baf4cf962ffe0b9704ab87cf439ad35e58ab587f6a4bcb149b05384e7962e4a1fbd05a28526243cb1ea305518728c288622909372c2eb42d460abd0b5e878d43f3d3ce584dd82eec3cd61f6b0b3582a6c293620e59d288d5927ecb166b0eb5879ac16d6171b0f4d8e94414e12365923287a8a7acb1cfd0b714b5967db217cc9ab2c300412e20a710b38854c41662140905a8829026ccb1e871c688b86274cb15190a6c4a99658ca0bac9932c7aac28c522658fff82a342ead2c658bf4821743dd1246584498724c141928658ad58bea260cb1f2504c28286458a237a5994c82d6a4f4b1e510e844ee963cd609fa95d2c90c4660133a58e0188e9638f6156b0e834b69678321eca9ad2c90c43d0d25a58bc48509428c529a584b887c943f1214490b724ba965f521dac9b52c2a7410f126a58bd687a8c38860843186048a9612e21f250b84872242dc924a58f5182a8c394630d104218224c3bf616e31392c2dac108d3b2585518c3442c861c4304fd879ac3f36095b04d482862524b3a251892c7a1c3b0e1e6b0fb5859ac13f63ec49d12c5eb43d461ca318688224c3aba09fb0afd879ac2ad6095b04838e80415f92fc58f3885c942d4615530ea987ccc2b561ef10a31825142f8a3ac49ce2c25c43d461f4d0a6687dd27d8b0b5b10f44bb163afa0a9d050c49b162ad6155a9d62c5c9414a615530b298754c121615ab1242493162ad215c30afc4a3162f5a1f9b04ad8541c143217fd13a2c2a7413513b45953482c1a568b0c010b6c82c8439b13d4586008b91455b21e8705c3879ac29d6166b0e4d8f1125c8b0c0104fd85fec3cd614eb0b8d823ac788b0a710b38874c47f9124458539859cc2ca609530f7982fcc5f0b15390e5c4de16390227858b298294a770b154505324ae163d8616e299c2c754c3ce5238585f185b2c12a61faa9ac2c73f411fa08e89cc2c518c5f620aca98c2c5c943b521dc51742c5c943c8a14290f748aa1614e61e730b298754c3d561d0b1242cbea414c93885860087c943d4617ff1302872fc2b4e1c6f0e9f873247cf21793042985b8c2f0e08470a23879ac16d614eb0b8d875ac133634189302c300412e21f250e2987abc57f215610eb087a9c3f4e1cc90f1c82c4410361c1b0f3582dac13f6245895fcc7c946a722d590e51873243e4a17ad0f518f9e43d7a09bd0b768558c3c722f790bfe879e42a0e0b070f3582dac15360a87044d8bfa4104530f984fd8de243cd6268897bcc7c942f5a1ea31a9c8c5e43d7a09bd051785ff439920b07123c8a5e616d6089a98bcc7c9439923e7994a4890625cf317ff05b385cf4112d3a798bff8f1e42fee0b3d0e7b4f1e62ffe173d045e82a7a48f309710538859c43a6209310fa88f0a4281137b9860085eb42e36149b0f3587dac2cd60b5b1e4482864737309690ab4881a263731585054287b3a7d7333010e014bae671721cde9b5cc2dac3bf526b9841b8770c396d2ab98f92856143d0a140e9e5cc25c43d4608450e228a262717309710f9287a8c299a1f570a17824fc39921dc30b98829c43c1a3d398b8d879ac3af535398bd687a8c3a0616d716ac82a8a42730a190e54820725c731f6b05ad8caa24c73164305514e8e6280a1dc505324c8e612a61e32911cc256c11d632a8961cc75cc15e63258921cc5f0439013839840082a8413421c80901cc7c9412fa16c50bcc4df663d4609fb0efd89e443cd60b6b0f438211c39460aa30b618e44253b31ddd1d8c4c7662ad61f1a90ecc2dac3a753ed98bd687db43d461c630e3e89a6255b317ad0e5188d6415453cd98fff8723413bd34d984238ad8416d622f0946cc7a8c58a217fd04be892a25eb30c010b38829c416a21d3105204cd6661a2140291acc710c2b86081c96acc30043d0e0b870f35853ac2cd60a9b0e4d8e944683136598600825c4132215910e384c9662c321c58912cc541c160e1e6b05b5891662f0e158717684a1661536099b0f35853ac3d0e1447195849e662f5a0bd50eea8595414aa2d09040e87274380525998fff82c3439bd29998fff82c34135d21998bd682f543baa0a95177449a6615fa17fc9d4cc79ac16622650994cc7dac3b0d22998b92854143a0a1605052b875bc5133164f0b21873447e330aa30a3c8261c2ad60bda9d8cc7b742ed92b198f3885c942d461d4505a28d7226a3317250fe282094579129198ea2829926233156b05238584a7c330a290bb64b866170e2fd11398498662d6a3a198bd682f543baa149517744f0663aa60932960cc5ad450d1341996a4880a248333e291164880641801301992508761a403321c910144ffa65f62163297f4cb52476a137e98bd68dba45ed13be98bc382c1c798133e98bff870ac3956083d0b114d7a63d3a081c92f4c79c42d463d690fff4c7a62ad61cda90f4cf2247dd33ea9050c4bba614aa081c9b74c76ec2f760b6b0a7582c1c2eb629889e74c76f411060be29a74cc9a4160d24e985e1823f43d2528e98ba282f8a61d3080105d682f943b692f698ac682f541802158d1b344ada63ffe16cd0acf48da6392a0a409eb4c7b34139a35c89ab4ce7243de1256984dd876ec3cd60b6b0bc382c1c44d12e6985ea8d9a65692169505204e9a628621c809534c2dac3b75326985b58756a44d31c0310088500a58d316c118344d1a63e4a14c905f08524250d3) (ReplayFast.packedGroup 6 0x27838b9282f6417d2338384b985d4c7b07153316ea4b60e10021e710b9282eb43ffe237d0b298294c16661c6b0e4087bc43f2217b10499854cc75fa1d530ba98297428ba1ecb04b9826b417d20bcd0e5287c4c71512b038bd6852f4103a3ba50a034b40e10621c809a81c594c4a0716330bd84e40e3eb60adb1d324c40e6c0621038b9282f6428522a649b01c29cc12e616530ba98294c44070b330a99887f2580714090b7185b0c3c5a1e929401c2ad42b593003998085b9240071d530a2582ad25ffb14090f08879224ffb1e6b040d4eff615962c8d19fec594c139523fd8a9c852e27bfb08ab0b558594c11a60a530599874cc43fb17b119ca82ec25dfb1725058287414172d3afd840085c943c66153304a985d4c3f6609730b4582fa43bd20ad505ec853041651377d8fff89df6396a0b1e9dbec7c94298a0ad10b3c48df6100217250b1985ecc14e617b105f4877a43e8227bc9f3ec20042e4a1eab0ad582eac2ca61d530469858cc2f660a730aa9852cc2f620bb105f4877a43e82339513dec2f6416513bbd9994856b2577b1fff04558da3439553dbd8b5187ffc2d9a1dad056587b2c2ca61d530f55872ac6d7b09230a918eaf63a862abd8a418518a657b0c0104b887c942ffe09bf043f851fc38fe0a7f0b3f879fc12fe157f0ebf82dfc2efe1f7f10e6873245dba1cf705fb8203c3eee0ac705b385fdc2bee0b770ebb856d4589a23dd1560827ec3bf617fb0f3582dac29d6081b0b8d87a6c11d6149104488f184148208d110d048f7663ba1ef70bc68a0c469b23ce51c988c73263bb0bad0b518b8b43ffd2edd8bff85d7c12e217ad0fff854b452ba26150f9e854f42a9e0bcf0b1382f9c393e1e9f0a578207413f61dfb0bfd879ac16d614eb0b8d85dec3d3608eb160e4a5763d4617bf16f68e97464ba1f631ef687a7a74bb16270ada8f3b264bb1ea31a2e8538c7bda1c9e9a2ec25c42f5a16a30f5187ffc563a1f4d04668758c3e9e089f0a17876fc2b6a2e4d1bdc856fc103a08ff0e54853fc14321cff04ad82bfc3cd6166b05438a0742f861cdf0fa18588c3f7e148305ff8518c3bfe142d0aff82efc13fe1eff0b7f4ac7612e217ad0fff854b47bda154f05e7852bc5c9a37b9040e872a41432095b05ad879ac3ed6166b054d853ec583b281d0b268907614e22f5917504a07610020c01057a85cc461d21fb10bc8823442aea0a410b8a890e27bdb15b519b64b7b6180209710bd6826442b2217170b4b87d9c3f62171b0a4d879ac3ed609fb05ad884e279db0c0104b885eb42ac21ea70fd38571c2922081b0e0d879ac16d609fb0ead884e266db1ea31fd6895b42ec6302d1a96495b612e217ad0f518c1b4108a1c4504378593c605a081d04d7872a43e860a190b118556c3e06156b05ed821e260db2c4d15268e6b27f5b0c0104fd85fec3cd614eb040d8256c11d63dad8a488224438322c69050c4e6b62f5a081d0fe78dee4655a1c19050c825a4153a2b611f5c4cab612b61d5b0bad879ac16d614eb0ef582a6c157617870e0d874ec2f7633010a488224428061c031e308b8846e41352d85d685a8c3d461fff047187b7c589a2e2d8fa18588c290614630a1687c4c16fa145d0ffe8e8442faa15bd043a878d2605b1ea30bc68c3e47b9a08e30b67824bc482a17311fb28caa27b9b39cd0ae785cc46f720a709ce6ce45469b231cd998089e62439b17ad0b5185ffc168e0a670fab8295c29ae1cd70b6b8215c67ca0b970a2b8255c2b6a2e4d040e872a41432095b0ead879ac16d61e070bc382c1c660214030e01856f45c420afd0f0988f525c9b09fb0bfd879ac29d622389526c5eb43d461ebd04de87ff2589b31e11d704d136180215b50f9e8a0c429222aa105204fe363ffe278d0b66876b24f1b1ecb0ea982a2c4619338d8b35875ac11d61e6b05b5853ac2a0e08470bfd8f302431b15cb04a98222c38a9368d8b298754c3d961dad0ad688a363b9a15cd17864b23610020bad056587b2c2ca61d53052982a2c57e92f0d8f3885a8c3ffe0b330f558d9c2661b156b04b548c36142a1ed49e86c78942dc92d0d980687ffa6a1b17950b6a494362d461fff04e58772c2ca61d530565856ac4819260d8b5187ffc29160a8b0b298754c3d561ecb1206c76b42b5a15cd16084c0363b5a37c90ad64ffd62d4623b50fff4dfd612460a530b29822aa57eb39f50bb685b747beb16d50f6a821543c2a1c809cfac58542bba1ed498fac58545f6921f58f92827ec3bf61e6b05b5824ec3d3632f59d2885b9245eb080105d687ffc2d9a0a151c38876b43bca17d505658594c131537758b9287b3c160a085695bac79c42d461fff04e58772c2ca61d53056587ccc2b5621758ed6856b43b9a15cd1b38499d610021fff0b198522c15960bb10a6a876b42b5a1e211994871542e66095304454bed62e4a16a30fff82e4c2bba1ed511dac522c1516168b0b298754c2ea61eab0f6582aac3b5a15ad04918573476913ab59d6287202556b1f250a42857e46fb233d11a5acdb542fb524b596aa85c92716b17ff0539850ac3dd20be90f1487f726e6b09530fe549cd6175a1eab119a856aa666b17d50f1a48cd62ca61d5305398772c4a6b176d1c9ac2f7450a929358f9285614154521358f9287a8c2b0a35109b1ac9c94660126358b528769428ca323597d48eb143d560bab0b298234c2c6628358a598b752606b0acb1bea87b2a7fab1fff054682e5a6fab16530ea98294c1666093316ea48f5628c6148305f14b75610021e710bd882ec428a20a511aca487563d060b289f6ac527410392ed58ebd8db563cd61e86936ac5c94432a0b970f02875da45ab0a730a158a9943fba17e8926ac588417d138d58bb687f74139616530a154fd562e4a09450428829942b6214b90abc854e246ab1e331eaac254c17e52d558f2287c626aab1ef10a3187d1452ab142505324c5563e4a1fff0a9685a142c860aa304c3855ac17b6157b057d859e479a21cf50a62820b250ab1e290bf44c1563c5237950f74825e42a71379585d6878a43972))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x389b059485fa414e616730f398594c12a61d530f558282c3a161ecb168d4e26e2e4a16a30fff85ecc3f6608730b298254c3aa61eab0a8585b2c2c162d1b8a318744c2a260a6504d6827343e89211b840082eb448d627eb1815822ac155616530ba98294c139609730b4585db42fd20be9100dc2c7412520ad50490872024fd708010f3882eb42d461fff0b018240c2a06146d14718b9cc115614ab0e5582aac2fd20be90b298254c3aa61753052982ccc2b661fb305f98252c3a161ecb0b45889ac139a1ef116b58720472d609210e9685b525ad708010fa08530416e9396b840085c9416521c810510824842c420ad50bc4859d4114a0ab89135c20043ce217251b9587ffa48d708010f3885c943e4a0bad0b5187ffc54560a030b018240c14ee1e6f0b0f828fc2e7e146d04478a38c2d3e2ab31739822ac29561cab056b85fa42ca609530ea98732416661fb304a58742c3d96252b0e2f85b346e5709ad0eba825d411820b2904a8822e43de20b890532494ae2fc21491040d8586c3cd614eb04fd85e1c3e0e330117054a8ae3ffe32cb1815822ac395616530ea987b2c759624e29815c79c42e4a0bad0b5187ffc2a463c4b05418520c3d0609cd0bb68272c3b9616530ea98702c12161f330ad58d5526d971ef114aa8518a759717ff1001872aa65971e7105d687ffc2d9a3c4b0455852ac155616ab0b298254c2ea608d3052982ccc131609cb0a1982e2c129609730e998b7542faa176d0bf4878a415060b1d0a8e824a42eea15351125c28243aa13c4b85d685a8c3ffe09230a9182a0c2906176d04e58772c2ca61d530565856ac769209ac91c5c25cc7d1617530a4182aac2a45398b85d682fa460e6165d1bfa4fa2e2d460a7304b98594c2ea61eab05558518c3a8609229645c56d4136a149f104587e7a511715e105088290241170a151c384fc2e2f0e1e6b0b8d89f8456c13b0b854d897c43d36099b05b5853ac3bf6144717054e42e3ffe16cd0e5a876b2421716e50f35824ea5c172ac111344d82e3eb60adb128a4e82e18021f250bb28cc042f0e08470f3582dac3bb61d6b0b3c8234414813ff38b35823ac3cd614eb0a8385fec55821c0291f9c20043ce2172505d685a8c3ffe2e730bf482fa4385221730b298242c159608ab14718248c2a46176d0a418572c3b9617cb04a98754c11a61db30f99856ac3ea614630e408744c2a261621051082994135a17890a8487bc242e70bad04e58f28a5ce70bad0539825cc2ca6175304e582aac51c6176c9639c2a0c145215231f8985fa250e70b450a314c1ce7b6608009039c5f2c390208d30fa94dece14e609730b2985d4c14a60b331ec14f6ce2fd20be90e14896ce28d21c809cd9c2a0c2a4631b3845585aac2ca608d3052982ccc71a53ab399fe82b2a55670bad1b998594c2c6608ab147185db43b9617cb0ea98234c55453f3385d685ffc71a9373385d68294c166609cb16ea85db43a6628e31a99c234c2d55253384658532c2ca609530b198794c2e662dd49b19c2eb466a61653052982ccc13962dd50bb6854cc7a262a649c19ce98c2f592833840082eb43ffe16c90f64850dc156e15b70a3b8565c3cee1de90539879cc12e616530ea985d4c3d961533055585ec42a4614510a41879d45e1a09ac9e69cd34c3f860a0c9a69c22c42c1924d38a2885ec271a71d3316ea4a34e2d461eab0e3587c4c28c52f538ad5872043aa615529da9c254c15652b5384128518a66a717ff116a48d4e285a38a89ea9c290c28f12d538f1285b8a6aa73195177e8503a72a70c01056085b0414f121538fea87cd27ca7084705b588bc45011265391788b42274a725810ee54a94e2fc209b50e0187c1c29d6161b0a484914e2f322ee30e014a14e139629230ee54814e2f0e16e29fc9cf24c16712f93860085eb42fca08150477855f47425239384b887a8c2fc209b50e018541c3a0e1e6b0ab582a6c38f639c30fa68733411692a938b72855643a3122938ed087202792716250a044b24e3e4a1ea30a9d8741c2dca0a930bfe4824e152616e49f89cdec412e52f138f888dc4e3e0e14eb0b0d4ec4e7e822c4d1989c2dac3bf63cc09e89c5d4c12e52d1384da85f84116925138bcc8cc04486214da9889cb78c10f1211391f185e1a7c271fb90b7287894167126139a7482062742709b50bf089c5264272415050c4884e175a17b10b19854cc3a6616530ba98234c1396168b0b5585db42dba16d5052e8248a67c709fb11f1c79ac12b60a1896f1c2f6c2ad6155b050c4e78e2afa16b50e014c78e175a16a30481876d25dc731e90e834db8e10022523145182ec255c71fff0ed6856b45a1a2f630b29899d249c71dad1bb1856b251c70bad0b518580c3c061e2297b1c8a343ffd37638fff827343d9a2f0c95b1c58543da933638a838741c160e1e6b0ab582dac3db60bdb0ac3851e43e4615c3059c4d98e2d1626638ba9854ca74c72063040e4a98e78c632638b6a8b28c3da93c638fff8522c151616530ea982ccc3d9625c29031c27ec3bf61e6b05b58541c108e330104014ce8e3e4a1edb0bed85fe43ff217050e9c4e68e175a176d18d1c272c3b9617cb0b298754c11a616331551c7ccc3ea62dd49151c7f443de13ca38faf85db2594708010bd882ec4118228a38f108720261471fff0e5a8948c6586148b054585a2c2ca61d530ba982ccc3d96153312e14948e14a615531491c594c3aa61f331ee14f88e3e4a17ad05728e70c15361e9b0f3582dac29b615070efd8567c136a17e10abe8cf0c2f321c03044e8246439de08df040e4cf0e2fc2157d0fcc4f70e3ffe163305658970e777a1dac9ce1c25c43e4a1f490a64850227d870b330b29858cc46fa16510bd84ab0e3f221ef09961c20043ffe1cb51efa4b30e3e4a081b050d879ac3ed61787059d8c00a7e871e710b9285a8c3ffe0be91e21859cc3ce609730f788254c3aa6175305058742c3d961533053282ec43e8a09890ef1826b264871dd905ec8703a78871e710b9282fa43ce609730ea985d4c3a1615330532858242f61) (ReplayFast.packedGroup 6 0x31cf8400830043cf21f79041187ea42caa1c810b2082902459f0c011e4482864295224cf8a5082902719f1ea31aa78c33e13f61dfb0f3582dac2a0e1e8704238ad3e28061c0305518728c5a9f17e31d884d53e2f5a298f0f3585e1c549e214f8ac38761c16d61f6b058382eec4e112a4f85518728c58a2344f1da28500a689f17ad05ea8ea3c3ba9284f9bc783002609f0c0104fd877ec491236089bc7c761c170e39f10fb5853ac17761c9b1a784b63e2f5a1ea305518ca3c3945298f8bd6826ec3d0e0bd50eea82a8c39463a8f8b4e87d741039328f85218510c45a13c8f8bd687a8c3d8615c318e84e23e3d721fa90aa887202411f0bad0a148c61466a61e190e0e892d2561f09850bbb87c94175a15850a4285a1438ae09cf05278efdc7fee16330f19854cc2ca609530ba98202c13960bf304b98de5449ee176d1807c5e7410ba1f789ffbc20042f620bb10e288b40a77ef0bad05298794c3ea6165304a98234c14e61df30a0585f2c6f2a176d043482fa42f3a1f789d7bc5ffc49ee1fdd0a15828ac2ca617531101493de10020be90bf487ea42c521c809fbbc7dcc11e6165304a98294c16661e3310fe48dde3bf62fd71fd64b5de3fa217889abbc59ac11d61e6b0a7585fec409121778b35827ec61a23019189b499de12ce0a671c1c82d9a64ef1ea30fff854b447ae14030e01892943d0e09870f35855ac13f617870abd82bec44d226a50a7a8504c10592db7854e87aa26b6f1f250ac285a14168e21fd0ae3486de2a0e1e6b0b358dade2a0e0b070f3582dac13f61dbb189b4f2de10021e710f92887f4176217b10f6785c142a5e08310be88ab0c39013b378eae82bf2566f081b04dd8300417aa1dd50b4a829042e420890949bc7f4417613137973483002426f1c2d0bfa4f8de280630d10f438761c3cd61f6b055d82eec2f5a1dd515a48bda416ba1d54941bc30042f5a14a90e548eaa25faf0b6b0f4d8e70a4faf1c9d05ea4ef5e3cd60a9b1ce14cf5e3b520a5891ebc864444b238f110314d75e2f5a17870423879ac16d615070efd8b244380536d785d687aac2b5616530ea9829cc3b96325705f485fa43d8e17a91f0c4c35e3f223a68906bc2eb42d460a7304b98594c2ea609cb0f5582aac28c6152304918220c3e86176c94abc5fa41452080105d685fa417d21c290bd482ea4412d32578aa9879cc3b9617e905148dc5a48af1ea30bc38815c5d2e16e2902bc25c42f5a1ea3054d8296c3eb60adb0bc38591c281215190b71873f4568a16d90fb48292411ba1e92974bc73f46c161e6b0a838500c558215fb0efd855ac16d616db046d854647e2d30978a708e792412f20730bb64fc5e39fa1cd8978bcaa142e49371785d68c1cc2ed93b178fcd8776c3d521678918bc20042e4a0bad0b5185ffc3ffe31a716398f69c5dce16c904e485d1c120236950539859cc3ce609730b298254c3aa617530f5582f4c11e61e2b0e8587b2c155609230a918520c28c61d130a8982994135a1d450b66821f415c208989773c205c45cd36e79f858cc024dcf176d0a318772c3aa615aa9173c53bc7acd3ce78b92822ac395616530ea98bc343a1629189073ca4643de13f678f3885c942d461fff05c485094730a09ac91b3cc76417b53d6792b388e2c2a4e398a92b3c20043ce20bad0b518b9cc2eda0be904e58572c3b96165304a98754c11561c730b79856ac124615230a418518c3a2609130ba188fcc2cc21e610e808796438d13da785d6875b416da1da70a4b879b447e531a78f9282eb42d461fff159d8b89c3ada160304818769c292e146d0f368223c51c627eb1739870e4115614ab0e5585a7c2fd2165304a98754c16661fb304a58742c3d96226b0b668717c2d6a243a9713c20043ce2172505d685a8c3ffe3f470a4082a442d221e910f008dbec115614ab05558594c12a6175304e587aac38d61fb305f985c2c129609730b4585fa417d22efb05ba875d4163a1ecd0b6685db4165214630f8a879742cba1c5d055c85b54114a1d2d0f894fd1e10021e710b9282eb42d461fff1d7d87c042c021d010eb8823c46df608ab0a55872ac155616ab0b298254c3aa617530469851cc3de61e0b0e258272c3d561c6b0a1987ecc17e60a0b0b858252c3a16144b0f65825cc2d161d330bf482fa45df626070f6685b3428c625070fd6879742cba08690e2e82ca42a7237070e9685c4c285a16d505328c3a43e2a08b905ba4dc1e2e4a17ff0fff856b43e2608a5055a82ae46a0f1675056a4941e2e4a0bad0bb6878a43e8a0a65041285f1438d1260785d687ffc135a20070bb6878a4163a177504ba875443b6a09f505d84801e2e4a0bad0b5187ffc3f5a08690bd482ca453f617130a168299461d208b90eba4a7ee2e4a16a30a318709477092efb8541887526df7152305418f66a75f70bad19ad8a3ec2ca60a73045582fa41246165d18154a3ee2d460a5305998712c13961eab11dd88dec2a46273b155e48dee10020bad0fff852ac39560aab04a98754c2ea6094b0f65825cc2d1609ad0bf482fa460f61c810a34824842eda0b1d056a8a8aa60f708010b5187ffc3e8214c10aba85dd43b6a1483160848eee10021e710b9282eb42d461fff04e687b343de214630a1289cec29561cab05558254c3aa6175305058742c12e60a650bf482fa43e8a1e29179dc58a44b66176c939dc248c3a86302a959dc5c942d461fff0a3b8da5414e616730f39825cc2ca609530ea985d4c3d560a0b0e8587b2c155609230a918520c3d062d1a921dc2004175a1fff19ad8846c3cda238b0bf482fa42cba14690e2e8248c115614ab0e558594c12a61d53052982ccc38961eab04a587b2c39021f410a608a36c135a15750bba876d429062352946dc79c42e4a1fff04e687b346ec61ef11c548509451a5335b8400879c42e4a0bad0b5187ffc13ca0be50e0f8540438da3d9b0455852ac39560aab0b298254c3aa61753059987aac3f66094b0e85825cc2fd20b290f4182dd412ea1e09045c87b346d953d9b8b9285a8c3ffe09230a918520c3d06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ea1a30093902dd430bad315089dfce5024f211dff85db4122a1ed4b550c7a9c2e2e2c4d152654a86389a2604b150d928416661f330b298754c29161dcb1dff9fc82c9431fff27908effcfe42148b05458594c3aa660a18f5587b2cd6417f2185d689dfce1021ed4a790c7ffc13961dcb0b298754c159615ab3590c76b4f24215acb990c7ffcb1826c212890967042ca60a730a4598f043b961d530f999af02f2431e710b5187ffc285a1c2d12945448610021fff394087204d4427bc11dff53886154614f504c3855ac2af546218abe8700c474a2d12b510c7ffcb7827940b910d18049c8274010bcb5088617267c218e82970862fba2316b610c294c3ea616530469829cc291617cb31e0560862e4a70210e828537ae0431fff2c609d704e50277c10b2987aac9f832fa912715df063ffe0a730a4598f04f7831dcb2de0c754cd78315ab17d49cf063b5a55810ad658f06175a3bff380082fa42daa4dc18f2e85db2eb8359c10b29829cc291651410a6f5670610021e710b9285a8c3ffe0b3304e587aac77fe2fa90ed6856b495821ef105e68542428c61713266052b0610021e710b9285a8c2ae20b8917868778c99830a65178b8742c8e0217e8a260c79c43b121410ac60c200415961ecb0b298754c14a609cb0f3982a2c77fe1ed53ca085fa4ce8314c10e4051d06a4824b01378082b2c67fa5840b9a0c285441fd53418a14892d2c683323905c550d063ce214110f7887f4c12a61732baa0c55f42fc2239317898700af28308010f3982a2c17d209210b6a54506100217250e8285f743daa14c10bf4539063e4a15853280559062ad61c7b045a519062e4a1dc519eb56906a4827580b520c757ceb02095f2920d760477fe5841262082cccc8827280a620d4e049f021eab3220c78542ca6148b0f6a56106175a0acb0f658594c3aa60a5305459fe0665861ed50b0a85db29f03080129c087aac2b5616530ea9829cc291615533cc087202a7031e710b5187ffc5f522174aec0c772c56ea4d818ea98a192eb0309b50acf556063ce216a31f3887ffaf30308010f3885c94175a16a30fff87b542daa0855049082fa42bd21fa5058e856b43b5a176d0ee58754c2b563e70b940c2004175a0b330f998594c3aa60a730a458554c3b961c811dff87b542daa0855049093402e1031d150bb6542062eda1d150e40502063e4a16b10ac28f7fade031e710b5187ffc3a9a0b4d0f5651c0629821d53054587b52d6031d090f7852c063ce216a30fff87534169a15df0f568eacc77fd4d018bb682c742bd15501a300994063e4a1cc91f858b13444d209fb0efd879ac16d6081b0f4d894fabc0323d713b78500c7afe2268ab00c2934719d6601998a826ea8c0308eb1e208d8fab40317b11b3182b529403080104908588415aa366305d85f006176217b10b1087d04390174018abe88e4c54a5640184b9855cc2ea608d30a9987a2c64c5700185d6829cc291617e9058e87b525fff29b11c674dffe53b20bac93ffc7b5477ff2d7f05d64affe2c66148b193148ffe2faa09349effc713471092dff980782eb26bff0acb12bf87b2a73ff09710f928770c2e621f8d0e5187a1c2b0e0b870f3582dac29d60a9b0e9d8726c74a214710b7285d44792520ff8b66825d27eff277f0bb682f7456c5277f84ee8d43276ff276f11eb8500c79823d7f9ad2892925aff0bdd04ee85db24aff16530ea98294c12663dbe90bfc2eb4145217e90e0e87c624cff3b0b129f8a9fe1036161b0f35853ac13f617870f83889a270ff307f0a6f4a1fe4ffa09fa983fc2e34149a1f5f135f4befe3ce20a530aa98594c3aa616330f99882fa7b7f08010bd882ec414a23a689cdfc70c411f129bf8a8382c1c3cd60b6b04fd8756c787d26bf8f388eb145f521eab05d58594c11a616330a598adbc2b2e14b7105fc5ec417621fd11b9fc51443de1273f98e482902767f395305204acfe16121ed0999fc7a8c28861d230b71823f439b9253f8600825c4738634690a4882244511614089b1fc59ac3ad61e6b05b58541c108e22689e1fcf224506e0a189a1fc79ac4091243f860085254155224cf0aea480fe180239b90bd64bf7e10021e710f928ddbc11ca2edf106f82a4429e215170a4b87a5c5f5215850f558d40c38cd2edf8f3887c9415e21ca70ed38219c5f5215850b4287aac3a8e09c70b29859444a0520df8f3887c942d463d5f0fc2850dc175e0a6f1587855ba7abf1f251caf879dc130a336e9cafc7c9470be1faf0f37875bc758a2fa90ac2852142d0a1eab052b8573c2c9e16530b198ffda70bf1f2505d68bfbc6b3e086d0b3687cfc11ae148504c285a14385e1df7114f8233a6b3f1f2505d68887c290a09850b428b5bc713e146d0f3682b5c3fee0acf114fc59446c0617b11d7b8927e4f0a16329c4fcbc5c758a2fa90f55826ac3b560bab0b298254c2ea608d30b1987dcc2de617730a598d6dc5baa0a6705cb8215c49ee208f0b0c85e5c61de34210fcb4887e2d7e1ed71d628bea43d560bab0b298234c2c6614b31e5b4bfbe3e4a1585155c82a14110a146704cb85afc3e7e1ecf0a978bc5c758a2fa9127b87aac13561dab0b298254c2ea61f730b7985dcc411e16190e478c3bc6842144e9877c2eb43b5233d705ce8e2d26edf386f0a6f49dbe619e1ea29db7c79f476212b6f96ea8755a66df15b70a3b8bc5c6d292d6f8e27878bc28ae165117d48ffa42f61216f999785eb27cdf17ad0b35823ac7fe61e6b0a758541c3d0e17fb0a0182a8c7a5e1ca29c37c25c42f5a1ea31c6787614108a14450e228771c2f8e14e70573870dc3f5e1e6f0f3182d8c5f523ac50f55826ac2b560bab0b298254c3aa608d30b198502c13e614b316ea8295c5a5e214f1057c5eb415461ca31a27876ec16d60b071997c500c38063d2f8eae8fb525a5f0c010bd6827ec2bf617fb0f35855ac29d6095b0eed826ec110e1e870fed85a1c11d60bd50eea82a8c3946169d0fae8550c12861739049c88b3c3eee31cf0ae78973c148214a10450827e24b9f0c010ee0823443f71) (ReplayFast.packedGroup 6 0x1d572524dde24287a7810a924c7ccc4ea22f16a124c79c42e4a16a3192b8db5c3aa614630f998742c104a20e6ac24c7c942f5a1ea30f5e826f429c61ce30a6b8200c3992158516265de262f5a08df0eab9e0443c7a081d35c4c27ec3bf617fb0f3582dac29d6081b0f4d9b62611d6253ea6c4c2004175a09730b4582fa42fd21e5d0a6082b52931308010b9282eb42d4617ff0fff907c4e2120a0126d89742417d217e90fa0824a429821c290ba085ec42c661e330499854cc2ca609530ea985d4c2fa614730eb982bcc10161f0b049582acc3d96168b0b0c826b415aa44c10f2e8e68c38aa1e0304818540c2b4661110bbe87424114a1e591cdf871a2ba1359092a848594c13965db0aa84c79c43ffe16330565986c2b2131f330ea98772cbb617109840085a8c3ffe77f10baa97fc439027409059985ccc3e66165304a98754c2c660acb0a658772c176209ad1dff82f44286215a30b165d026175a16a33ff88594c13963bff0b018240c5baa1e3304a98252c12e97ff18b198b752bfe31f53046985f2cbb6177f18400879c43ffe75f10e408294c2aa616530ea9858cc15961f330bd882ec4135a4df184c48dcfaebe30bad29d88594c14a60b3304e58ce0c17d261f10a348f28ac3e372f105d6507c6175a1fff0e969a5c43f5a0bdd33b890bc4a7621653052982ccc670672f185f485fa4163a4a00a178c20043ce20bad0e408294c3ca615530b298254c3aa6163305398522c11161f330bd882ec42fd21e09058e87bc415aa1fd10e2a59dc610021e710500824a43a2a17e90539859cc12e65a710b298254c2ea60b330f858734c2a661c55385888a8c17616971840097ec414021f5f3f388c68c77fd7e71840082eb473466c710f2e969c42fd214c10fa096802b4e3080104b9855cc2ea608d30a9987a2c2f6208c1056a5b1c63ce20be91f3e8fb0c14e609731b018594c2ea62d830529854cc17621e8913c18fd0abf6331a32ed887d7c175a176d375894ac428d2165305f48fb0c14a63382a9d8c20042c660a73126a82ec2bb631f5f1dff5b6c6b84214dea6d8c79c43ffe0a730f39825cc2ca61d530ba982ccc3d96153330d8c26b42f620bb10fc88d4a2dd63080105d68720414a616530b19829cc291617b105f4879746a0d52b1840082eb414e60be90a34858841442176d0ae58772c12a61d530ed987ccc2b5640b0b858c79c43c1209090e60502c63ce217250b5187ffc3a5a09cd0f66896943de147318a6d8736cb6631e6b0ab5859ac1536141b129f58cc651d21724a198c2e242c597d31be0082002ba6317250f9282eb42d464cd104c98714c29ca1ce50572958c43ada0b6d0b018768c292e146d0f3685afc3a0a5110ab18c757c10020bad28e890f44c06209e50af28509c2dce09e70b9785bbc3dde0bef050f87dbc29aa330104da85a2c7e1617530b2b854cc78c56031b7e88285c156e58c137805bf46a92257d12e1087a5aafa352e12d2097084127e5bd18f6b875bc28ce0997045f87afc6dcd43d18b92874146aa61e3f048f87a5c3cee1d6f0a338265c127e08bf0f5f969046dcd51d18b929db443a0a1e3f048f87a5c3cee5240bb68c2004175a52d104f2857942dde091f0a6a85f747fe952d1be688285c156e4740be68d5244a4825d510f4b5334610021e710b929e944110214810e4882a4439e215470a738585c2a2e1d170a4b8725c8aa21c6722f09cd44daa147518fff8e42c2d9a0a151a0885b2ae6a33f8d1dff8272c2ca60acb1c85575462fba3f8cb6a8c5c942fce78113e1087a5acaa32ed50e51515462e4a0bad0a8285ec42c6615330b2985d4c139609730b458effc2fd20be90f6a85b54163a4dc0bd28c2004175a545104f2857942dde1def0e0f85354b8a3148b0b2987aac5f522770aa28c20042e4a0bad3c488231c12ce1c37055b85adc2b6e1db70a3b871dc12020a6d2a488508cdd221fa50a82858142b2e1e710fff9e044166e0a151c8585b34159616cb0b298254c1316143305c58252c165622f53f4885dd43aa20a0911ff5fa462d4609e30bc15ba463ffe36950539879cc12e616530ea985d4c16661eab0f65854cca7022fa90ed6856b466520b373a48de0442b2d54918b9287ffc84421e76bc48c5c943e4a17ad0f5187ffce2220a030e8182c0c3ec608e30fd385a5c387e0b3f23a096904a5c20a5f0b6b878e4ea226d110f5f82e4c3a0a4910b688c7c942b0a1f22ba88c7a1c2b0e65118f3582dac2cd60a9b0e0d894fa92235c210f5f5c4463ebe67e0a888d0844bc216111a408879c2822336e30a6a5f846a4227210af08c20042fba15231739822ac155616530ba98294c2d1651410e405c846f0221c5ea908ce42c57624010a108c20042fba1523173982fa4155609210ba985a2c2da978118f92878e4136a5ea0a408c2ccc16967fe10f785804616d61586a008dcd043ffd7fe18fff87f44426d6fe19cd8878ca9fc31fff04e6851443ae967e184b885c943e4a1ea335208757c8e82095f2ab082114288a086f0f1c94b8414ae1cc93cf0917863f4a4760bcf0c5c9493c27c210eb7527863e4a15850b72824ec3a760b3b13b89ba843cd60b6b0fb5826bc13f615870b8387e341546216f0e5154b862e4a1fff0a8296304d84247610ed6856b47e5270e12ce08594c14e663c11d298f70ae1c308013940872047b8633290b29854cc139617531dff825ccf30147618b9285a943b4a2fa9178b87aac2b5616530ea98522c3b9663c0b6b0c7c942d6215852950555862e4a1f252c109cc84100a1fa50f52854143c725e60b0b0c9dc4dd425c613c305798612e21ea313b89ba84b8c27861393087d34399a179f231085c3ae4c349a10a6b8555c14ce0b4739105718610020a010a8a87b5429aa09dd10c68effaf0c3080105d69ca04eb421c812bd08594c13963bff0b6a87b5410aa09150bb655e862ffe1fff0ee9829cc3ee60acb0b15876b4f3021ecd04e682f742dd2087d057087262eb431fff05298554c2ca61d5305659a6862b5673c0a4d0c7c9439926aa10e938505c2b3e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15cb0ee585f2c56ea165304a98754c11a60acb045585eac3b6616f30a9587ccc16e615ab0fa98548c3c461c810f6e82ba410421fc1375c826b48d7215130b0c85df42cb16eb98f3887ffc3a5a1dcd1a8c9c1a28d7316a30fff826b4f6723b48a55cc5c942c320b29161c89b04114a1539212c82544157174b98b9282eb42ffe1fad051485864587247a9385cc20942ef950b9858991304104a1e58bf9cc2eb46ffe176d0a9185ea415563d1304f451ce6396a4740bd9cc5c94168a1fbd05f152ce62ce223670fdc54ce63ffe16cd0b8a825d4135a1ef50eda534e63d422292ba9cc2eb42d4609cb0f5595962f27317ff0fff822ac395616530ea982ccc3d56144b0f6582ad4e7814e3985418548aec731dcb1bff8c95acc7332430b92518e62ffe1fff042582b2c50054a398600857e43bf21f210bb4508e66a661d32be1cc73bcbfb15c398e9487262d87309710a8387c1c3cd614eb054d8586c68d21408b41cc7934394548398a8385c1c3cd61f6b054d82cecd1b15fd98e9392f62dfb31dc30f2653f661036161b0f35853ac13f617870f8393e6444d14bd98f928237c282e159f0b7b9ae249f3241d90eb285d9429ca0ae519808b30c108e144705b5853ac3ad661d984cd894fa83b3363f3f6cd9b643cd6081b0a83894fc5c2a2268b36cc2a6c2f0e253f1b89889a2d5b314eb0f8352b6614ca3ac504858742c85b316530ea982ccc126621fca66cc7c942f0e14470f35853ac1276099b346cce70c2dc948d98b518750c28c61eab0ad582eac2ca61d530469858cc2aa62834b3acc2eb42d460b330f99852cc2ca61d530469822ac3b960bab04918548c9ab31c833b2c5d5662e4a16a30455909642ca60b4519325a566556615dd1cd95c5663e4a1cc50a21851e282b31f253f2cc73243f615e598f928714c2e7a1f22bb2cc5a0cacb314630ea185db28cb30bad0aee85b742ed96a598b9282814120a092f195485b3a84b31e710b92822ac395616530ea982ccc3a163a711ba85e166ac82141aac2cc770413516859a9cc93e644c2570598fa18248aa0b309710f5185a4c2c920b24afccc300416421418a7ccc5eb4147a5d98abccc206c2c361e6b0a7587c1cd73309fb0bc38cc04a73317ad04018700c2aba5d998a9e82072db336b190f92536662e4a17ad0bff853a4c83209d905ec87764116e08df05af873bc3d5e155f0a0b8749c2b3e175f0e878563c2afa17e1238c873f429fa4519244c99464ea821f11040d8506c3cd6156b0fdd827ec38f61fd5040e87c743e6948998bd687a8c3ab243192b8c8700c8e620b99101c822747e2957198f9285d944a2547198f9290c6410066b198eb285d9429ca0ae5166185242863315070f83879ac29d6166b054d8586c4a7d6519ae0c87c928a331f2505b28f88ab2331f253a9487a8a92330a9b0a045c4662d4616330e998594c11a61eab0b558548c1246174304618518c110639a2ad0cc2eb42d461523049185a0c39061743046189b9ab8331d650bb28539415ca2cc30f88590662e4a76e90bd296fa2b033080105d682b243e8e1e67051b824dc3d6e0bb7053b937a29fd31d2f0b778e9c2afd30be91c9a85ea42ed97be992c08e9c2b7d3080105d687d7c2a4e1d5f04af853bc3e6e08170b57937a674e20b330f99822cc2ca61d530ba9829cc291615530ee58effc2fd20be9255485db49b1225b2bb74c5c94af521d050a8287abc2abe14170e9387c942ffe08b7046f82d7c39de159f0eab8537c2ebe1e390e2992922f1d309710f9287a8c2cca16250f12850241536099b0f35853ac3bb61447043c8510c2dc547698f9285eb42ffe1ded0f5385c5c3a7e08bf0e29878e4b0915d698fff87b34470a09acbab4c7c8c3c7a3b16b2b4c20042d46766938b48518c3ca22f52b8b4c20042d461fff3134850b42ec22f530a31539a62b7a1c98bb34c79c42d4650690fff519a6d0d21e70bd34c290c2cf15a69849d82cec3cd61f6b050d9d922c4d31e710b5187ffc285a1c2d0a3187aac175616530469872cc29666b00b434c2ccc2b6670698bc487bc2a0d3142d0e168d72280d31ef10e16826b2bf5335e50efc5bea63e4a0ae50e2996f42af5314ef33d4c757ce75147a984008294c15e61c8105d485962e75316af040b85c94f95216a50ed28257c66de1f5f17d48bc5c758a1eab0ad5876ac2ca61d530ba985ecc29161dcb1dff85fa417d215272b54c2eb464ae52a9255485db49b120b28a554c200440360baca954c20044e6a162912d95f2a6116e6328ae54c7c943f7216e50e6487b42a95317250b5187ffcdc520a2d14398299291531e710b9287c942d4617d72ba4879143b2e0a650e64856142b8a171305c485b9428c61ef10f7187024138963298e7790ca62ffe7a290baf574a63b963bff192b534a63c8a0a64ba94c214c2f2616e2b294c7c942dca14790e7c82ce2d2531f250bf0823142d521f98b094c711cb6620a46bf14c25443b061eb8b714c79c43ffe1e890ac482e24816209acbd14c549c12be1f2536d88714c3c726748b114c79c42e4a16a30bff850a43c8a31852f64855c4ef920bdd1dff8272c179616530ba9877cc2c5655c90af9821f413c62f84bbe4c79c42d46325714ab909243aa60a730b398911429e6165304a98278c39321ef305f98282447f955c98b92829cc3ee6090b0f7494d0428b20a64b8e4c7a8c2a0e336320e4c79ac28862052af64c79c42e4a7ac91dff8c95c52ae1d5329245eb263ce2172504e58772c2ca61d53048587ccc6ea17cc98ea98772c77fd6cc98f5185b8c12860ac30f915932612e21ea30fff854b439120a130fe65c32674a21fb0a864c5eb42a0e1d070f35855ac13f60bdb1ea982072ae9331032ea459d263a4e141728a45ed262b860bf8ada4c5c943b8a1da905328bc5c17d2090b19fe8effaba930bad1b01894d4ea9309cb0ee585f2c2ca61d530469858cc3e661f5310fe545263e6e49892c2487abc11be6648b724c75149c9309cd0e845d9262cd60a9b129f599262abe5a48a324c79ac10361490ad24c567cd493) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e39380a8227c992a63950afb97554b6ab312505518728ce72a09fb0f358541c524a1402aeaac3004a2aa09fb19f1879ac12f615070f438500c764a1dc104e0823d2a2ab20490f3582a1ce4aa0b6b05838700c280630d104c38761c2ad61f6b042d82d6cef8972558bd68756c2b0e1c190e518cf4455b208dd04115d1562f5a1c030a01853f461a2081d04c385274393a156b0abd8e71280ab0c0104fd8cf8c3cd6081b04ad8541c3d0e1c190a018ec943eb216c10b885ce5642de34e910f458e562e4a1fff0b029725410ca146505ec877642e1e0b8f231085e7c396a5e9520ca87d5c17424694a0cac7c9439927664af4ac206c2c361e6b0a75827ec3e0e23c0a34ac7ffc3d1a754912918effcb0822bff0ed6856b42ca62f62ae4ad5994802a6894a64ac59ac11d61e6b0a758541c3d0e17fb19ac5a2562e4a1f253f0a85c3c3c8a14292e948754c3e660b730a798742c2b562fa9053298c543eae1cc91ea29f454285d63158fff87a34ae917d158f3885c942d46318505e285f143c321ef10a3185c64a682309705b0856f42f3e78590a485f85618021f250fff918842f3e5e850f4685c343eae1cdf0e64985942922089104f0910541482166b0475879ac29d61e870bfd8cf42882b0c010b9082cc414e23d390b065c05618021f253bf285eb2802b0c010f9285eb4fdca089f3bf2cf9bc436e140310bb879ac13761e87159b8a63c3baa0bd50e51855942bf60bfb05ae85a542ad61f6b052087f6c2d0e15db0b2a8528411421d3920f2c27e410457ee5840085c943e4a0bad0ed082e843d421f570e408732414a61e530aa987d4c7a8a165304a98754c11a6142f0539877cc159616f30f9982dcc2b5617cb1dff96d942e1e1e450a148eb1413d20bc50434825e45f8a176d0ac1872e2b6cb1fff058c918842c32179f0e5a94e042e1a1cdf30b282244102226c105c79d9942cd608eb0f35853ac2a0e17fb11e05859610361c1b0f3582dac13f6158719e85d9964f820c00ab32c200412923a71059987ccc2ca61d5305398554c3b966c65044f934e488c96c659f37886dc566e14030f35885da88cb080105d68effc726a17e9179d82fa2a0cb172531a29af145ffe7c250a74858143e4a1e3913b79780447ae1c030a01856f4494a1e870f358296c3db617db0bc3874e45c42663920409d894d34a1d56acd2c5384bd9169a58b9287ffc169253c53f5285abcb9497ea58400879c42e021f0105308729c144e16c70f63888843ee608f30b298254c139616731dff95912b94b17250bd687ffcfc4a1d1f048787a3c16de15370ef387c7c293e1e450a1490f14630a088d05e785c7c3b8653252ae48594c3de609cb332285714b78a2ab4a992c20042e4a0bad0b528bea45e2e3ac5174287aac6dae210305d48594c7e661c810a698587438a208e10e605f8963ffe1e8d2e98872d42b3d76258b9285a8c3ffe17a30ed385a7c38be0ad70e5a82d2417421e8d2e985f0963e4a1e3913b788f5c3806140312528261c3b0e156b0fb58216c16b64fc4a812c300412e215610eb085c42bf8b15610eb087c429f8b16f73be2c5eb4143228c913a251f16159642d90f6556f162eba4a38b5e2c300412e209913fa254f1617420b1eb1e2d7a14cf5143c593b79780447ae1c030a01856f4494a1e870f3585e1c5c4248c520e29bb1429de3dff24a250716131e0a8f2f4287a3add8b14ef0b928d80c7eee7cc5296287914285253413b22851643dd152c58a8797a14121d42c5982487a8af98b17250b52876945f523ac50f5582eac2ca608d30b199a316296621fca462c7ffc118e15373748872d4166d7f458600825c43e4a0b910af8878e464ed67458a5a94e04eb017b4584b887a8c3e9a14cd0fa78590c9c4163458f92870e476fd7d45994c82a8aba8b31b104d65b51612e21ea30422871142c9e16431f8c5e516280624d1057788f5a928b17ff0e6b8255c3cae5e85272293342bc8b5e85297093916296a67a8bb22d2b642e495645abf482eb2cc8b172505d6879145d0a4245178b85ea452ae0a1d0bb6509162e4a31850a14879142a720a650e5c8f5542a1544458f929e1162b0a5600ac22dba142e4968458f38986142c661e3304998594c12a61d530ad98712c3d561fb304a587eac3a16758518f1825d43aea4fe1058a85c542ca21ef11b19952a4165175858f3885a8c3ffe142d0e168518c3de263310a28850d42ee961858f3885ec49be20bb0af42d1ce43ffd6e858ba298cc42c6a1d08ab42c76ec17760b6b0fb58fd844bc96a85b00293c12950b1dcb0e559d212a50b1f250ab28e70c2ff235e50b4d5b216577a2b753a42cdffc2a4554858eb58d8d4671944858f9282b942aca0b6504728e70c99b233130f4d5021618021dd510cc85c8450014f058fff9b414ec721d530f65856ac10d616cd0b9285a8c3ffe46b93d9c826b4a0f21e22b682c20042d4617ff0fff85b345c4e37ff0f6e87774139615cb0ee582f2c2f962e730b298254c3aa61753046985ecc12161e4b0565822ac2de6152b0f9587ccc16e6164b0fa9826b43c4616190a8994ce42efa1c81232082ea439861ee90f7a889aac00b08010b9285a8c3ffe65790500855043a826f79237c8dffc3dba0ae904e58572c3b96165304a98754c159608ab0fe985bcc2a560b730ad58788c2c326ef9226085044135a1fc50ae68296412261462b77cc5c942ffe1c59385c85962cdf30b6b0e0d51be62e4a16a30fff8548c115614ab0e558aef42ca609530ea985f4c3ae60af304e587aac3f961ecb0b0c9fce42e3a0a350ede826b4a1721462bfbcc30044aa20970b7bcd6de46ffe7f390a9185ef4295637350b8e56de613960bcb0b2985d4c3c960acb04558592ca6721e22b6bcc30042f5a17e50ff285752caf308010b9285a8c3ffe60791bff8548c115614ab0e5582aac577a165304a98754c2ea60a530599856cc3ae60af30f79824ac3d561fb305f987eac3d9609730e408508410421fc104f49bae4e97209ad255c9ece4a0f32b531e73581e6100216a30bff87ffc1396) (ReplayFast.packedGroup 6 0x44ed8b9285a8c3ffe4b6d05d18769c2d7e0ad705c982c1451c608ab0e5585aac2ca61d53046982ccc3d961d3312e152db6bada0b1eb9b6c594c3aa60b330f5587b2ca7015d6d8a9391ab43e6e1d57040085c94175a1fff3736827942bca091f0a6a82e4c160a168b13318f18adcdb1d5f2736d760429be17250fff82e4c160a465918fa8c28c7345726d996185db2a4db16af0a938755c8b5a08170a77951b4163d746d8410876c2a8db08010b9287ffc2b4216a127d682e4c2d4a1da50fd2851942d7e1e770f9f8ead29f5b08012dd687cdc390167ad8b9287ef4168a1f18add6c5c9414a615530b298754c159608ab0f99856ac3abe65ad0b5f82c1451c565ada9c08567a8b5b0801050b82adc2dde6f010f8f82b2c2b4216a11bc25fab614a615530b298754c15961f330ad594e028d5b16ef35565eab62e4a1e051bba5aab6142e0ab70aef850fc3c7e6f010f8f8eff4173d6cad8bd687e6c388e09a90f4e8584a895b73cd20565e2b67db209a8ac56c2894720568ad8e1887f3a915b6b210fff5c2b63ffe14b50e5a92f62815b08010fff8948c78c60bb10bd8924b428620b330e408594c11820acb0a6a857d42b59632d8b9285a943b4a1fa50a328bea4758a1eab05d58594c11a616330a59924b617627bcd0bd8544b612821c80b096c7ffc291a0a8d04ab578b62f5a095b0f438286415461ca30f4e8f242f45b148d058f568b618020971054082c84162208890ff0508b618020971052085b0416221c490488550b628c20a010430510b6df1a5b8cbc16c7d844f49582d8ede8260c17c5482d8fc69fc32e05b1d0d27e6540b63ffe16cd199a500b6177a6330bfe6c51643c315fcd84da95402df9b089b1ab253f363e4a1585312655f362e4a14e10ea287422f79b08010f388a4dc61ae1ef0b9e6c7ffc2c6609330b298754c166660a0b6e6c20042e4a798d178b8eb14f59a16530b19877cc121670cd0532871445f521c8104d587ea412a61ee91c5a8502c3e722dfebd66c20042e4a080b0f558bea4ec8a0a650a858742c12a61d5305f9824cce19a1c5104d8872043f521ee90f9c85de2e19b08010ad8820c4390216290f74875e429714f4d840082eb4166617330f998594c12a61d530b19829cc3be6140b0aa9827cce29a30551f998cd4c10ba179d0b1487204106215b10f9c853e2e29b0bad0bf482fa449ee1e293346579363f1a3564b726c7c942f5a1ea305b287314e91a16e30b619a93611fa1f23052182072a49b16c30f91589363ffe784d3e26c2c342e3d5c4d8f9287a1c2b0e1e6b05b582a6c3a7632f4bc26c7c94c71a684db7c69413416ca5b8ca826d6e343e4a15651d28887d450b16f8d8b8d8726c3cd614eb04fd85e1c170e32b0adc6cb86414e20b311c988f2c46561638dab4690e3613f61dfb0bfd879ac16d614eb0b8d87a6c11d620e4bcc6cbc5c758a24f6b4c6c52343ffd498d8ee185cc43bf1518d8b9287714b6921da9178b8bea417d27cc90ad555a36525217acb346c7d4c10d208d30be585db2d51b3f170b7152a363b520be8b946c24441621528d8f9285eb43d461c630f12875f4167236a4ba46c25c43e4a1ea30b7285314398a2c02b446c30042f5a1c19050c879a42cd22068bf86c7c942f5a1cc9170c8905438320a19187c9ec3615461ca3046e8d7a2961b1e273986c26d4a61b6b8920ec58c36175a260d12868fdfaba1b6dd50b7b5b4362eee1c5705d0822baaa1b1d1f05d08555a8a1b159705d0854dab21b4c9528865a4362f5a095b0e038bb12a21b09710f5193bd42abe63450ec282114288a1c4505228771c29ce1c370b97876bc3f5e1e6f05b1957d4155e4c0d2daa87dda981b17250fff88a64dac20a5705a49c0343d1a0ba122fa5c036180217ad0a57930d47c6e140304fd857ec3cd6156b04dd87a1c3fb6168705ea877543946169505ae829042caa14a10450907929beb1fff0f46917d2abeb157d0bf08914a8beb172505d687ffc396a5e852ec08519477fe30a32c2085db42c2a2ae2a77ac30043d4656752d3a85eb43d465f7505b187ddce1ea173928aa827ec2bf640550f35855ac12b615070483870642806175d057e5a3d613e617f317c25c3d6c46a164f0b218f0fc6f4a0aa2afbad8b544ede5e0111eb8700c280624a50f438261c2b0e1d870f35855ac16d61f6b054d85e1c3dd6085b05ed8706c16b639c3135285244e2ea49759e1f9df12e2eb0c010ebb9b9d43d8216c10b688c552dceb17ad0ff08b6dc76f956758a74830043d4670752d3ac2b8cc5aa1f4f3da28590c2da20aa3052087a1c2b0e1d870f3582dac3ed609fb058382d6c17762b493aea5c1d62e4a77b50f378223c5ffe40812f0082f64ec4977b58a9385c94f76a47b585ec8743af76b16af0b9287ffceb6a1faf20408bffcbc0208d70a4f82d2417427e24badac5c943ffe56b50b33870dc156e408117ff978042b2e1537059b82d242a0a1e8d05d0872d4dd2156b5b55a96ad42e721eaf283256ad6c46a48b4b55ac20043ce217250fff85204152214e720408bffcbc021c670ef385f9c16921e8d05d0872d48aa148b584b887a8c3ffe5235259a82114388a172f1e5c9b51445320a573f1a85e443d1a0ba1296a52cd681025e0111eb8700c280615bd05be8c3443d0e15870f3582dac153617870e0d8e70c5c421491044882d8410226834bf1ac20042e4a1fff05a485e944c0a17570bcb8e9c43e661d530aa9934e4ba515235a61a950d2c46b09fb13b7879ac2c9e1e87131c530d647ae36b70a57550d6280630d10f43879ac42ee0b1eb41ac5c943ffe5dd505a482a942b4a17a50bab8595c2f2e1f971d3882ccc2e661f330b298254c3aa61f730b79974a439321ce904ac577569baa6dd585d08755a9bab7e250eab5d7562e4a1fff0f938585c2d6e15af0f7782f7c147e1f4f3da285c3ce8aa089f1e1f85e4439a20b8f0afb87d5c2bb2150505d082d243d1a52d5b1e291542c5ab09710f9287a8c2e7250650aa687d34119a14cd0e6687c9c294e1617048b85adc2b5e1eef05ef828fc3ac6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9710f9285eb43d461fff0a96828645bc6095b0aad8756c16b61e6b0ab582dac3ed61deb054d87b6c100e1e070bc38246c3b361f3b057d87fec140e1c1b0e9d82c1c29f61d87058885b9438921409351182444f0460a81059085c845b1e15950f269e88c103a0a431f6c85674a51a16e2bd11cccfc13865e58b511c7c942f5a1ea30fff854b42a4a08d90b7185ff42fc61c7d2f2c82a8cdbfa081cbc11c30042f5a1ea30fff854b412220a8104e882a242f9a1fe30a098fb64bcb22d110bfe51f0e3e4a312522e18286412b6155b0ead879ac2ad60b6b0fad8736c38361d3b0acc8aa4c162145c38bd685ca41152081d3361859ac3ad61e6b05b58256c29b60887046d8211c74025cc2b361cfaa443d2095b0aad8e6043cd6156b0fad85e1c39b614872e61c746440726cc8a661c30043e4a09fb0afd877ec2ff633e30f35855ac16d614eb040d8256c12760beb0f4d823ac383239c3058885b9416420b5921165ad0e18021f250e8885444908609fb0afd82fec2ff633e30f35855ac3ed614eb0b6085bac10361f9b04ad8776c12761c070a83858ec120e15db0475870641482166904b4875a4167268430b729710c3d3217fd164982bf2b88709710ff0924f413e21f090e549c564164a1d7d16495a10e15325a2ca421c25c43e4a1fff0a969d80cca3a5b830b3282224118a1fe10a5491e0e14325b1d04ad56e0ea7066ebd0b9488f8c2cd553838600825c43e4a17ad0fff854b48906166b04b5875ac2ed61e6b0ab582dac3ed6095b049d85dec3d0e0b1b0b1d82dec108e1e7b0e0c828642dca2d8f05da85b0439521e4d0ff08207413e209c30eb4855a43cd214dd0a58941642a1944838600825c43e4a3c3f04ad8556c3ab60b5b0f35855ac16d61f6b057582a6c3eb60adb0f6d828ec2f0e0bdb05038291c3a760b070a7d8761c2a3216e52881829043fc209f10f8485224fcfa16fd32be872a4f4d151038600825c43e4a14a9056087b847f261fb8bb01c300412e21f250bd687a8c3ffe152d371e91cf4dd7a69fd054085b043dc20a1904ad8756c16b61e6b05b587dac15360abb053d875ec3c0e17870e9d82c1c29f61d870a0482ed42dca29a50b24824943a4a16e31f6c820749bfa17fd0bf19796415466dfd84e1879329bfb17ad0fff854b460ca27b10eae967f62a1a1e4cb4fec300412e21f250f5182904d9fa1e6b0b758256c127628c50ff0870641432688d0b7285bf4152614890eb49b2b415fa16e3104a8241ad9fb09710f9285eb43d460aeb054d87d6c15b60a3b0f0385e1c2a3243bd04f885224b8fa155b0ead82d6c2ad60b6b0fb58281c148e1d3b0583853ec3b0e16e53f3e85bf4cafa149d0e3e97964292616e2b2bec5eb43d46081d0ebe875a438c617e3056c979642b860b24bf3ec5eb43d461fff0a9685ff415262c510b71879342c261f83040e85d7429fa0b5d0592822c439415c7d8f9285eb43d461c19050c9a2343ad2081d0f4e82a74c77a16e33bde85ff4152608930b729bef63e4660110e9d5def63e4a1ea3058385c1c16d61f6b0ac382cecbcb214930b7258ef6422a3ed8a1dec25c43e4a1ea30ff0850243dd609eb0ab582dac2ab6153b0e838516c1432688d0b72826a43a4a3ed90b715baf6180209710f9285eb43d4609e110f4877841482095b0aad8756c3cd6156b05b582bac15361f5b0f0385e1c39b61d3b0583850242dca29a50e92824942dc61d1904be8fb643b3217fd040e8faa416ba1ca0a39ec30043e4a17ad0b35825ac3cd6156b0fcd8256c12761507048387064143216e50b60924f43d3208a91b4485ff2927b17ad0f51826a4518a1f6d054985d6415f96e3d8600825c41112523d0b35879ac2dd6095b050c82a642d821fe0a91ed30f43cd616eb04ad887a4a3ba1fe0a61ec300412e21f250f5187ffc2a5a0a9b05cd8781c2f0e140931ee8278443d231250b62829043ab60b5b0b7182dac3ed60b070a7d8a3643c9a1f3113e858f76a3ba1fe10f75827ac2bd6156b05b587dac2ab61d070a2d870ec1432688d3c5682712a3bb0c010bd687a8c3ffe152d0b6087b041432155b0ead82d6c2ad60b6b0fb5850ec3ff60b070a7d8761c858a09c50bfe8ac4410261e4d2f2c85674792178dd8600825c43e4a237722ce9ee74d2ba0b6504448d5dc40921e6b054d85024eaba08910508829042d8209e1050c8556c3ab6156b05b5850ec160e42c50e015d576283657990ab582664287642c4acaec5f8c3e45695d860085eb46aee20490f35877ac15361edb0bed828ec3c0e17871ce1874e4a8ba0b6b0a2d8756c43d21c19050c85b0413520a41054e82c84af320890aa2ec300412e21f250f518706c3a760b07044885b9438061403183087124152623b1048882bf416421d213da45ee7640923bd71abb8524428361c1b0b0d95e642ad60b6b0a758216c3ab61f0710f49df128b3b6f1d1a1f8300412e21f250f5187ffc2a5a166b0ef582a6c14760a7b0ebd85bec2f0e39c305da8f0fc3ab60b5b05b587dac38361d3b0583853ec3b0e08910b728700c2806306116c78712415261e4d11d882444125a1dc3045885c842a196f1d8f9287ffc2a5a16651abb88124787e5b1d8f358756c16b60a9b0bc38591c16d61f6b0e9d853ec3b0e751d96c79b9343c99651d8b7587bac3cd6156b0b35827ec2ab63c3ea88ec25ac1222156b05f55f876cdf21d5aaf0ece42cbb020a152c209587629aa1f9d0bb68707445e95a1d931a85c92d43b0af50ec689344f28a0aa30e0187a1c3cfa1e6b260ec7a8c3af6178711b285b8a883b7a510efb5e076100264010bf482fa4fa6215330ba985a2c2daa1ed5049099d029fdb16a30a318eb143d56165315ff5efb62e7a730cadf6c26d42afa61ed0fff82b74ad1a2a6304fd877ec12661e6b05b58754c28f6087b0f6587f543b5a0acd16895c7b62b3e51ed8abe987b686321c02a0f6c56842d421c80af76c29cce6da1e72a776d49b42d5e159f3376c20043ce217250fff913b4110214810548873c42a2e14970f4b8719c3bce0b9305828c7d44425) (ReplayFast.packedGroup 6 0xabd0b5e910743f3e146510455e32e12e21f250f5187ffc2a5a57f3274582ec42f621dd10bc89512c82960a430a2185b8c2f0e08470a23933643cd60b6b0a75855942b361ddb0e7d8701c13b6099b0fdc85f34167216250a0482a243bc21d7d24258700a829717ad0f5187ffc2a5a1f230551859e4d3161ddb05ed879ac2ad617870fbd85b8c3c9a1fcf04e185f44103a630b0e3e8700aa89717ad0e839c7242ad6081d05ed9e9a2909717ad0f5187ffc2a5a630b0b4485f443f9e698b05218510c103a16e30ae19c7242f0e1f8704238728c2ffa1e6b0ab582dac16ba177b05bd87bec2cf61e4d049682ed42a19698b8fff854b43e460aa30b3c8770c17b61e4d0ab587dea9d17172505d687e942a0a277104eb9787415ed6a8b84b885c943e4a0b650b329f5cc2f0e1f8704238511c3cd6156b05b5853ac10361e1b0eed85dec380e1507044385e6c16f609db0b3d8266c176a66f33d058700c821614c50a0485a24c61615050b7b58c2e3ce21fff388595fcc2f6214510f7882ccc2966165304698ada4d2170acb05d58ba92e217172505d69d82c2d45410b8b9282eb42d4626d520059d82e157a16bd220e8519459157a0b8b9285eb43d461fff0a968704cbde61f2305518793413861dc30a0687034103a0b393879859f4e7e6400b220e877dc17b21f0ea005d5fcc2f6216510ea782f5c8bea1d76abf9c7ffc2c6609330b298754c3d561ecb27e05cfce180209710f928531438f214090bc887b443c9217b10560878442c6609330a4896dcc2ca61d53059987aac3d966744af79c7c942f5a149d0ebe82314128566f384b887c942f5a1ea30fff854b4136a1c031aeb8500c38260a7d05ae875743e461ca304a187934298a140929b98224291e740f312695c3ce2e4a1c050a8282dda81e71e710b19878cc2ca6095305998712c12961ef10eda93f82b6e71725220e87c3c2bb2178ea9b9c25c4149208490a865f5ce3e4a1ea30b71873143d8a1c13040989b543e46517305515a5ce380615070f3599b62a2e76a730e0182d3c2ca217b10b19824cc2ca61d53059987aac3d961d5f33a25a9ce12e217ad0fff854b42a0e1d070583879ac2ad60b6b054d87fec11f614090f2685a2415ea09c3040e85674382a0b4f0f3887ffc2ca217b10b19878cc2ca6095305998712c12961ef10eda8e042a7671f250f5182614e61a78dd35a19f04c16ca16652b89958cc67c621132e5990acc2dc61ec50e098204cbcb20a1904b885eb412b61d5b0f3582dac15361e070e0d82c1c281217fd24e982c4285671ea30e319d2cab9671d870fb582d6c143174b38bd68286412b6155b0ead82d6c3cd6156b05b587dac3bd61f5b053d875ec39b6143b0a438706c160e14fb05da82c44a6667933366482072a6670c0104b885ff439fa1d1905cc8271413e209110b9087484826579338bd687ffc2a5a29110a4e879342d865e58a099c7a8c3ffe152d04498724cb3fa2c50ab19c3004e06617870fc38211c3cd6156b05b585bac1036095b041d85dec2a0e1e8705f5875ac3bf67f9305888706443d20b2120495c0ce12e21f250bd687a8cfd2672530f35859ac15360b9b052d8781c150e54d30e3185b143d8a1c13040985024e3a61d5b05ad82dac3ed61c1b05838761c162217fd2f2c9274e3c223b36b8e9c5eb43832688d101f92b4c130e15870ab582dac3dd61c1b0583968b42ffa6ad38bae823a295a70c010bd697964154608dd04748208c16421f210a0687922a9a71ea30b719634c43d27752ac69c5eb43d46155b0ead82d6c2ad60b6b0fb58281c160e1d8722295dd4e3832688d101f9354c130e15870ab582dac3dd60a070e0d82c1cb45a50531ac285ff29aa717ad20a987db42eba6cc90a438721c2ad60b6b0e838581ca0a617fca0a9c30042f5a1ea3040e823a43d3a0a9d059097964162208930b0d9ab642ff972538bd687a8c2dd6081b04ad85dec380e15070f439fe4c2dc64453a82985ff411fa0893040e87a743e4550538bd682a742d321d7cbfc9c25c43e4a17ad0f5187ffc2a5a1c630b6287b14382608130bfe9796415461d5d0f2682074281a1c0d05549464c12d61d6b0ab582dac2f3609070f4d8bff415f95193860082904b45a1c18bf49c300412e21f250f51827ec2bf61dfb0f35855ac16d6081b04ad820ec2a0e08870f4382fac120e1e9b058887064164275631d209024c38c61ec50e09850242ffa1e11057e5024e12e209c53486827c42ffa1f59048855c4e3e4a1ea3046287314b22609fb0efd8cf8c3cd60b6b0e54876e4380e15070f438211c3afa5e590b718224c2ff959138bd69284c39521db90a5482074cc2617870423879ac16d6095b0eb58f0facc271ea30b7182b0c3e4636d520d15284e3ffe152d23c15484e3ffe1dad129191f12f8270c010f9285eb43d464cc32af18559473864cd9054d85a6c3d361e6b0ab582dac12b61507044387a1c2cb609070eb587064143221e934468a0dc407e756304748207415023ed90f4e8a3142dc608932f2c5578e12e21f2523e19328ca74674e304ad8556c3ab60b5b0f35855ac16d61f6b0ef582a6c3c0e1787048d8766c15f61c1b0e9d82c1c29f61d87058885b9438926a233c1185022e9c717ad0fff854b4383242630f35859ac3bd60a5b053d875ec3c0e17873446880fc176a496305888506c3836161b0ab582dac29d60afb0a438561c3e0e75630474820745aca5c7cbab1c5eb43d461f6d0bae82374d992595d0bfe5258e180209710f9285eb43ffe152d05908244411d21c4905248212411ba14dd0b72854343a760b6b047d8561cd07142638600825c43e4a1ea3040d824ec110e1e87058885b9438920b2105ac8244417d617eb0ff5855ac16d61f6b04b587e1c3cb61e3b0520880fc11d20b2505548718cd99153a384b887c942f5a14a90e548207483461e6b040d8256c12760b110e0c8f0fc2dca1c490eb4879a4a23941a3860087ffc2a5a166b040385e1c506e3c3f05208756c16b60b6b0fb58706c29f61d8705888b63c2e427a230f265328e1802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ffb0f9b9841aa20f083533765841e3abe17253e039181c160a151f0a339cc349cda165ea303c5c943ffe4a0705c99481a940f2853232c9481e2a3e1467398693bb2f80f47fb3a0385c94160a14deba03d73ec4a462a6315ff824cc2ca61d53059987aac3d9665ad0e939cc32fff71725056e91fece7f608c70b5392fec28cd47fb8b92878dc2fde151f25fdc2c14faf573fb8b9282eb43ffe6efb0ab687cfc17260b0512918a98c126615330e998754c2ea608d30f6585a2c2d561dad0f6a829d42a456efbb37d95becf9f640faab7dcd54cfaf566fb8b9287ffc3cee0b93058289dc4d1f61ed5050a82cdcf9f709b5367d573ee99f61724b67ddae249f314cfb8b5285c943ffe15930ec98769428ca4fecb47dc5c943ffe1e7704eb82e4c506540fb8b9287ffcafe65b7b26bd879dc166e0b93050a89dc43da95b7b8b9287e94160a277111868597ac6f71fb52ebd50dee2ad2081cbebdd5fcc9af55d7b8e93873bc92f54d7b8fff8c0d4b43a17b113b8876b414a216752088525eed1760add0b9e95a3413f615fb0efd82fec2ff61e6b0ab582dac3ed614eb040d8566c3f3614db0eed824ec39f61e8705f587a6c11b608470aed823ac7386456b23dd85e4480f626d5200585944119d407b8f9287a8c2d0a64bb0b729faec2dc6144336dd51eee2e4a1fff2edd877dc3f3e1505050a85b342f6263411372576ee9d16682ab6ddc300412e21f250b3c851e4ca520b390512858943a32140920dd93e6cead141bb8ef0880e2fd7709710f92878943a4a1525387982ce4281262bb2bf985ec42f221fb9286d851e2c577172505d6855b43bee1c2f0bc78decc3bb24a8cb25dc757c9d16466b2bf98934ad1771f2529d99bcec100a16852f9d9af2cbd955f3bbe659002ade771f250f519d3ace4367ccb274595fcc80160bb10bd8877442f221451251d87314298a413b0b71919ac15361e9b0f3582dac380e15070f43877eca0a6652b0bfe504ee12e217870a23879ac29d61c070a838266ca0a614090e0185a24c6154a3b8f519de6ca07609fb0efd82fec3cd60b6b0fb58776c12761e870f4d8211c2bb639c30b718510c97d5503b8f9285eb43d461fff0a9699d6cc136630b0b448a4dc3cbe1dc3276d87a1c2b0e1e6b05b5859ac3bd60a9b053d875ec2df61e070bc38706c3a760b071ce182ed4125a16e30b7285434144a3ed9040e8255484594edb8f5199b6c83921f22b36dc7c943ffe152d0acd87e6c3bb6093b0bbd873ece9b61565266c92c6cdfb22d8eba6dc25c43e4a1ea30b729236c288650db1cca5236e3e461cf90a3c5436e2f5a1fff0a9687a74288617cd0544877843dc21ea8b3adc5eb4d4b6455b0f358206c380e15070a018700c153a081d0eae87c8c28861d7d224287a642921455b8f5182a6c3db61e070bc38e70c2dc614430f919196c3a0e17070ab587dac17b60b3b32945196e2f5a140318308ecdad4b70c010f9287a8c3d0e09870ac3879ac2ad60b6b0b35877ac15361e070bc38216c38361d3b05838e70c2dc616e51e608c1847db21ea927cdc2a048459779b8f9287a8c38c64d1b3f8d9826cdb361e870ac3879ac16d60a9b0e9d82c1ce0356d9b8600825c43e4a1ea30fff854b4ca5614030a838741c160e17070f35855ac16d61f6b0b3582a6c3db60a7b0ebd85e1c3b360bdb057d823ec167639c3059c82ed45b1e14790be6879342dca50c90e91874942d2614090a8682a2412aa1ee105205826ec61617d10fe75fc6e3e4a1ec30f1292c6c3cd60a9b0bed8e70c3bf216e50adc9bef296371f25049d87a1c2dca1f231ce1856e4bf52169aa68dc25c43e4a17ad0fff854b413f615fb0efd879ac2ad60b6b0acd824ec39f61c070f4d85f34738616e5164987494153a1d7d0a0487a641511721b8f9287a8c136a460135e597b2c87d66feb300d827ec3bf61e6b05b5824ec2a0e1e9b380dc500c73862092b00dc7c94905673eb0e929b0e2dfd77ed927f5c7a8c13f61dfb0f3582dac2a0e08471f108700a97d765290f915cfae3e4a4cd9241c889a287d71f250f5182d942cca1cc50edc9ebac2dc617870fc38211c288e1e6b0ab582dac29d6081b0bbd8541c110e1e8705bd859ec13360bb533795ebae3ffe152d2e75827ec4ede1e6b0bbd87a1ca49a1e4cae75d20ac160e60112ad55d3aeaed61e8704c38561c3cd6156b05b582a6c3db609fb0bc382f6c3a760b071ce19e5ac136a2268abb5de1ac13f61dfb05fd85fec3cd60b6b0fb5853ac10361ddb049d87a6c108e15db04758e70cf2d6456b84da894faf2d71f250f519f32c9d1657f3200585ec42f221451233585b943f721679059c8510c5aa5466b8f38825c43e4a1ea30fff87314298a16e30a048784c2d121ef112f482ccc2966165304699a42af0d709710f9287a8ce7961c632c959f32c9d166eab0b3295fcc80160bb1329585314ab5614030bfe98c2c2d1217d10a0487f3c15361ec30f3587c8c380e08872f79556ae3ffe152d0a8382c1c2e0e1e6b05b587dac153617870b23823ec1676751cb755d3a2c8016652b0f9285eb4afe60bb10bd8877442f22602b0a0198c2c2d1217d10fe787b0c3c4a698b0521820749e561e6b0e75824ec2e7616e504ca874442992528505e082da4fef14f2b8600825c43e4a1fff0a96859ac153633a31ce18502416d216e50520854ec3dc2156b0ecd82bec2f9a0a88b295c5eb43d4608933526564ae3e4a17ad0fff854b4136a6bcb2f65920ac2a0e0b070b83879ac16d61f6b054d85e1c2c8e08fb059d8e70c5b1e1e4d0b6187c8c1486081d047e9d2342cca1e2530159c3cc2f22682babf985ec2905714031134823f46bad602b8f928541c3a0e17070f35855ac3ed60a9b0f6d82f6c167639c31f095af2e2e4a7dcb05d65cf2ed51652cb04da91804f3957dcb8ab6910743bee146505d282f644a465bed0f875e72ed2e61ea30f3e85b8c2f0e14470f35853ac103661d8af65c5c944daa57f30bd88594417ae1d772d0e94b8417b225232df68283aa5977ccb27459e32c80157ccb8b9282eb42d46) (ReplayFast.packedGroup 6 0x49d70e868d80c7eee66973bab8523ca3da62d7052f5275e2e4671d78f438261c2b0e1e6b0ab582dac2cd60a9b05038706c160e46d78e018e70c8ad608910a489925c3af952d78aaf9235ac5af53570fff50b5e13f617fb0f35853ac11d62b36ba6bc5e1c108e1e6b05b5826ec3bf67116b46bc714c29bd48d7a7ab9835ca1af0b3d0a6f5835e163e1fff0f46937d4d4ae5646a7abc22dcf4ad77578b9282eb43c8a142910819d91486ae17e9362b8fccaa6af16cd312b9484a86af1e710b929b7349e9a0bc50f7882144ecae1ee90539859cc3ce609730b298254c3aa617530f7982fcc3a1615331faa5d95e12f20b790a5c88d542b617a578e938505cf8ad6a578a5a9366294af17250fff825149c9162578b519ae5c3ffd7c578e779a15ab8af5c6726cc5b15e143a68f52f338754c16e564578f928521439463c8f05515a15e9d2e719705aa9e29c2d461fff3ccb8567c2d9a0a8d0b28894cc606a09ad334b9f65c2f616b978b28894cc606a16cd0bd8826b4fb2f16330b2982cccd08a1d830a318bc34285a7f26bccbc7ffc2b3e0a8d0b669484ae32f1fff058f87a349bea63292f4bc7ffc3d1a6b86a74bc7ffcb8ce1e8d3a3359a5e3d5615ab05d58594c3aa608d30b198554cd18962978fff82634f82d7c978f5182b6c2f0e6a8ca64bce70c29220891324bc300412e209e10ef08c68414814897860085eb42fca1fe50a0a85dbc2b6a09d504dd876ec3cd60b6b260e82c1c28055b178ada886dc280675172e8b85e1c3cd609bb388b5745e3d4616e30b619145aea2f09fb0f358206ce14d4517935285c8c3b0e1f6b05dd9c45e2b6a2198a88bc7c0c2b7a0be2a08bc7c942c86168505515b85e3b7a0be2a70bc5d143a1176178ae68278c3c69661785d685a8c16861f430a318220c2ed972178b199cdb41265621785d6935642d457c17baa49b59ab82f09333eb35b05e2dca1f250f51859e43f721e4316a982ce2b02f17250bff8735c160a0abea80bc5eb42c7a1d3d040e5ff9e127a1dfd04fe857f4387a3832abf3ccc042f0e08470f3582dac12b61dfb1e1f5cf9e396a53e7929f8567ac7cf4d9905fb9f0e2fbcf1c9b0a7582e1adbcf171b37c6879ac13f6568cb2f3c7c942f5a1ea30bf68740c16061697052f87afc3dbe16d70e299ed9cea221f8d045155b9e1002172505d687ffc2d4a1da517d48bc5c758a1eab0ad5876ac2ca61d530ba985ecc29161dcb2e949119477fe17e905f495aa4395a6f670a60824a49b821cd4b7b3c2004175a1c81059482484163a1cd4bdb3c7c942d0a1585042b52d9e3b8a1fc53be487bc2c6cf1fff0e4688c5afacf1fff0446924b2dacf37ff05d685a8c7bfa754904918548c2d061c830bb6859743a863e7d0a315059e290648d8bf33c55f45a255e6785d68787442fe7fcd0f745599e3ce21fff1edf870b42c661e330b298254c16660ab30f7885144af995c678a5a9d19c16aa63a6ba33c56d4163d5467914a98cc43a6a786785a087542b0cf095b05ad879ac3ed60a9b0a4d8e9442ce17fa78efd8c8a461f16fa784ad8756c16b61e6b05b587dac13f6178705838761c58a221350bfe58e9e136a159f2ec09fab4fd4d6da785d687ffcbb027ead2c20876b42b5a2f630b298522cff0171a785d682c54143a0974a0d3cf6f478957ea7858f87cdcdd4f277126a39ce1aed4f1d691e4455a9e2d461fff04ba826b42aea1c230a1685e4428c61fb104d58774412a6174b0ffa5329e2aea09750f4187542c94f1f250a728db9af14f1f250f1c9229ad14f0b430a315229ee24e1f24b853c26ecb78d50a7850c880fc791140a78a419d9a2fe4f1e710b9282eb42d461fff0ab885144139a48f30bd8826b42c661e330499858b42e26165304a98754c13461c4b05958742c61d20a653013825143a3a1782b893d689ca24f1d650bb28539415ca330116618211c288e0b6b0a75875acf44f099b22b55689e8c02267eb513c2eb42d460a530aa987d4c2ca61d530469822ac2b5617cb1bff9909e2a46092305418520cacb16827854185db2904f17250fff85144dc9160278fff85144139a17b137f0855d29f8f16c1356985062af8f0c010bd6829044e8a5f98ade3ce0c4433240850efd8bf5c112163c7b3639671c858d7dc7852982d4c758a16530ba9829cc3be633530af98c152b38f29b1330091804ed8e51c7af6383002c38f0a67129f8a1fc74315ec78eea82f542caa2368bb63c7ffc151a0a66b363c7ffc151a0b46bd63c26ec17761e6b0fb5827ec3b0e29b1105750b1e3ffe0a8d058682d5ad98f1fb51c3f8bf7ae98f144d160c5531e3d061e22b263cdffc462d44c79cf18541c160e1e6b05b5827ec3ab621e8b063c537c905a1e5ebfa3c78e410ed5f47b9c39718413961c8139408594c14e60acb3cc056d1e2ffe534731a385b7ae68f45e10b9254d1e4ee26ea0b1a3c7e34885943478b589d51c57c95d47850c8a0dc38314d47b3c382eb2ea8f29b124a35551e397a0b3f28a35151e3c0a1c050a678caa4145d4947846f82d7ca28f1eaf2b235851e5bc61fb8a0a3c5f6c3fb61e6b0ab58256c12d632a8ab23c22dcf48d66478f51876347f217a4784af9691e2abe7786b523c2004175a5047342387b542daa1d530bca87e542aa61dcb28405511e3ffe1dad0ad687b34139a7668b423c7ccc3d9615ab24565411e29160a8b0b298754c16661eab0f65922b2ef0f14ef2bc3c505cd70d6787aec082854ac397b878aa989604eb416b878b579d61a970f730d0e575ce1e10020bad0f6a85b542a2a09150e40821542ed975878f929a41c13261d650bb28539415ca1c5319808b30c2f0e08470a23879ac16d614eb04ad875ac3bf6099b31439521c2d4e17ef22b599bb43f3d62878b9282c146aa67aad0a8f8519c9f323c3eaa43c948c50a6510738438231c3c6e456b059b5c21e175a16a30fff912b4aa0e2a6315ff824cc2a661d330b298754c2ea608d30b9587b2c2d1616ab0ad685b5429be0923388c829742a261cc2aa83d19642a3e146722b58597ab20f165134155a41ec6f6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b049c85de2963f09fb0bc38b63aa63f0b3d05269647cb43e1697348f5b47e2e361c9b0f35853ac13f6178705c38b63ab23f15b53cdb5a47e180209710bd687a8c3a0616cf149a87a1c170e1e6b0a75859ac15361c9b1d289907ab43f15b53c7b5a87e2b6a2ffea50fc300412e209fb0efd85fec3cd60b6b0a7585c6c3d3608eb320fc29c42ce2175104688e122d03f17250b9c858143c8a142922b782b7464ae17e90ea9829cc2ae62f170f9982dcc29e61653046985a9414a609cb0f45997bc57c95def840d8706c3cd60b6b0b359bf32cbdf1fff2a77822dcd9de14b50e5a91da4af52155f0f578a6c43a1a170d0a6f87c942b0a1c530a1e8749c39de5cef2577c300412e21f2504c8856442d2e700eae77dde242b3d6cef8fff85234e70d74ef8b8990cc2a9df78ef04bb82cf43a6d78ef8f929eadc113e1e9f0e4f852bc2ede0be704cf8589cad1a1c5304fd877ec3cd60b6b040d87a6c74a2756f042c87f643c32171905b085244296a702d31d35d5be3ce2172525b387a3a8adf09710f9287a8c2ffe506f0fa687334294e091704db857bc107e093f0e2985614e0de7dc73cbb8227c149a15b50e64878e4509e50f70551829cc2ce62f170f818594c12a65b4f0599875cc3d5608f33e8a5c1befb5e1ffea837c25c43e4a1ea30bff87ffca35e08450a2285f1c15ce16370f97821bc38de096f0eb78714c2b0a4daf3ed7d5b9cbb5f148d36d7d18dcba614daf8a579d6be149a55af8ada996be3e4a1cc90f1c8a13c2dca20af1dd2824eaa35f1f250bff9df3c397e15a7044b821dc283e1d3f055f85614ec5e0a9f3ee39e5dc149a432f3b97873247ca6284f18278728c1546645714c78d13c2c5e1e6b0edd8c61498ee166b054d82dac3f1e145f0e0d85f644a7d772f8a5a87c942ffe1fff0e6487ad4c68e145f287b85b7c161a5eeca197c7c942ffe1fff0572964642f0e08470a238f94c3cd60b6b0a75852d42e361d6b04cd8d5942dbe0b0d287b8ce14d08d762f8f9285ffc3ffe56e72e948754c3e661ecb0ad587324805e1ce52c8c85e1c108e14471f85879ac16d614eb0a5a85c6c3ad6099b2f2685b7c2e1a48aca017c7ffc291a390b2da3852d4865177cf8bd687ffccb9e1ded05f687a9c117e4dcf2e948754c8ed21f330f65856ac291a6744a6e7c727c2b6a0a4d3cdb5973e18021f250bd69e13cac1e1fc90ac0857b412ee1c530ac290d3cfb8e79770e9b829342b6a1cc92c67820dcb69e1f03149a87a1c3b0e0b870f3587dac29d60abb05dd8726c3baa0a710b9887552b19f1e710b9285a8ca1ee0a730b398bc5c2ca6095305e285f1416661eab05f987bc4fc521462ada7da3d4488a1d53108185fa48eee3f32a1a7c5c943e4a1fff2b73974a43aa61f3305b9853cc3a161ecb0ad5878e4851e0a650ade85714949e5c6704da874342e1a17370e5b9683c106e26b93527d30dc93194a4f8fff8700c3a0e17070ab587dac28760b3b0a4687ffcbd0a48a9320c856b2f09f0c010b9287c942f5a17e50ff282054282a1e1f0e768547c38a6158539879d23cadce5d290ea982dcc29e61d0b0f1c8732414ca15c52147856f438061d07058385c1c2ad60b6b0fb5850ec38f6157b057d8521c2b0e0b3b0b729ea3c3a1a1c4d2f42993242e6a08eebd47c7a8c1546081304e28250c3ea222a5047a50a3ea68222210f0c82164b34a6228ba47c7c943d467dc73cbb85dbc149a09d504dd876ec17761e6b05b587dac2f0e0b070ec382a8c961e168f0fec8700c280617e31eb252c3e630a70f6b987c52d4861e15b50bb750c3e2e4a1fff2b73974a4b482170d0ea98743415de0b730a798742c2b5609b50532823bcb41e1dcf0b988770c39462ed504865583ebdee14b53dfb9483c29bd5a0f8b9285a8c630a17c53fdb5483e180209710f928714c2b0a400f04c885644881e15b505f35103e3e4a1fff2d2085c343a1a700f8e0b87324dbce1470a007d7fdcd31a5a40affbc7c94f2ee15b50b1398e9c3a1a1e3931265efde3e4a17ad0f518740c16061fa70b4b87afc38a61585368887a1c170e1e6b0a75859ac15361c9b1d28947dc2b6a1e9ea8fbc7ffcb482170d2f2687b7abdef1f250bd687a8cd1ee1d03058187e9c2d2e14ed053187afc38a66d1104c38561c2ad60b6b050382c1c3c7275110ebe8700a89ef0a4d14275e3de3e4a1e3922225a3de94ee55773abb5c3dee6ee50f7840087ba4420617e91f9982e0c8eee1d530bf98e23cd1e947778b9282dcc29e61d0b2f3382992e6ef17250b51829cc5e2e24450b29820943b063264babbd09dc163d55778fff95b9c291a4636bcbbc5c942d4a2fa9178b87aac2b561dab108185fa42ca61d530ba98fccc3ee61df304f985dcc6f2a208f0a9c529de3ffe4277058f85234ba6142778f928a6c429be1c532222531de2e4a16a318c29bedc14e61673178b8594c12a617c50eb987aac11e67fb78f0c99eb428c56fb7840085c94175a714d0f748840c3f523f330e408707411c21c990fb9823cc29e6165304a98754c3de6150b0bf98c15414c979b78f9285eb43d461ebd04de85c5c117e1c530ac282ff42a0e0b070f3582dac15363a5113295eade15ba0b3d31b38537a956f09710f9282214483962b78f08858444e7d7cb7840e8270c8a2d6cb78f9282eb42d4617ff351b8280c2c061e0304818540c14ee161f0a36852fc926e79370b5f8714cb66e1fff0b4f87a348c6e7110ad9bc7ffc16aa0a8d0b2885ec43c66095305f985c2c129616b905ba875d42c5216cd0f8a5e4de3ffe098d1efe8a38a926f1fff056e9b8dc167a16bf04c68f7f412456e378fff85a7c3d1a463712919e0728c6f1fff0a5a872d4f4516a37b14b9b0dc57c972378f92850e4992d62378b298712a846f200304995f0de3ffe1e8d2f225b0de53626436a61bcd2d4394574379b018fddceead64378f5782d7cd06d78378fff9cf5c393d68378f9285eb43d461fff296b85fb43fda1d03058187d8c3f4e16970a768298c3d7e1c5321eb87a7ce7af1e8d26fa9a95ca5c143d785aa82cf42b6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd940daa0c7434d31a4fcccaa0c25c43d4608450a2285f1c15ce086f2ad776507dc8214b50ada87ffd7c82d14170a0a7904295dd1418fffa7904113de1418fffa05053c821c9ec0a0fd804b4825ededf20c7ffc2ede9e418a4696903dc83998114d891da56c829e015e806d9073c0294410e8687e35f482da417a408227bf48314af7500826bbb4830c0104b887c9514021e3d2b46827ec3bf617fb0e64879ac16d614eb040d85c6c3f361ddb0f4d823ada102fb01129f85244112262b720e2651063e4a8381422087325c081844184b885c943d4608cd0a668227d380214050a17b410415baac80e820f48044b32f200f020ebe05ec02276f790087a3c17ce162716268fc2c60c1af818f1e95a3413f615fb0efd85fec3cd6156b05b5853ac1036171b0fcd8776c16361e9b0475b4205f6025e4d74408224414e24ab70f08858441561838184b885c943e4a1ea3042285114388a14af0e64a70042dca1405049d8573c3cd617db04fd92634ad1a299979006660612e21f250f5187ffc10b296810422851142f8e0ae70f97821bd6d0214af0e64878e42dca093b0f35827ecad1a148d79006da06167a0a4d32d765a068ed209710bd687a8dca020add059e850f43c7abd01040e827ec3bf617fb0f3582dac29d6081b0b8d87e6c3bb61e9b0475be204119a089f5640e52043a1a1f8d7a40d7a14edd2ca010e6f652062e4a9c010fd28501584022eb8fc40fec057e02d0811d28ba20618021f250f1c829c411221d211fb074206180209710f92855843ac2533f0e6487c437e030c0104b887c943a1a1f8d0e64878e4bf8a1f250f1c915acbdbe5e853b74b28043b3dfb018600825c43e4a09910ac8876442d021f670f548732438f20b230a3878c0639a216430a388228c2df21c78de80c5dbc2e4a1fff0a46b6804bd0a76e90fc69cd1d38021ea530b079406180217250f9285eb43ffec6016f0085f943fca1c270ec0873243c72be010bb7a7004291a1fa50f5297a14edd26160df00d5a1413a9de01f700a780616aa5edef700c7ffd1402f6010a468227bec031fff0a4687c9417ce16270f1c9c0b38c031d0d052687e351402da018bb782bbdd4035e855500ddba59403734729a362806bdbef201b88897a14edd1d2018ee185cc4caa21e0cd100d7a15b801c2018fff85c34bd0a6a476e00c52d4edd19c01ab73974a43aa61f3305b9853cc3a161ecb0ad5821ad8801a40198dc87c938803f00174008af943e4a1c530a8f9edfbd0031f250bff821dc38a60976f800c5ffc3ffe4b7f3fff821dc291a5e8533a293dfaffff09710f9287a8c2ffe5dff3aff82114288a1f2f0437871bc12de1d6f2b46878e43992210b04fd577fe2ffe15ef3dbf820faebff0c010bff87ffc83fe14410b8b8225c132e4aef0b86918dcd08d41ff8bff93bfc399e094f3dbf53bfe39de17ff237f9edfc397d46ff8600825c43e4a17ff2c7f855843ac21ea70ad38519ca67e568d0e64827ec3cd6081b0f889a634ce8958ff8bff9c3fcf6fe1d3eb87fdddfc57c950ff8a989fde2c1ff1e710b5187ffc915a74ef0ad653dfee75273c0bbbfc7c94399214df250f95a32f6ff1fff0a46918dce7814b7f8a6f85ffce3be6d7f0e6785f5c129e4ebeb6bfc5ffc3ffe797f04db857bcbb5e083ebcbfc79c42e4a1f250bd685a8c2ffe1fff283f857142aca0a6524df87514168a1ef10a31828b4f37e17ff0fff911fc84fe4c7f043b509fe2ffe6c7f0ad39b4fad8ff1fff263fc5234bd0a5c6739d4856b288ff0c0104b882104288209910ac891efaa0ff0c0104b88d224f77e08410a20826442b2217170b4b91efeda3e1470bddfc79c412e217250bd685ffc3ffe773f329f877c42d12695f0f788751414ca49bf3f5f9e6fe2fda1fed2ed7872fa937f17ad0bff87ffc3bda0bed3e1f5fafe2ffe5abf3b5f9b4fa9d7f698d36d75dafe3ffe148d04e697a14b8ae1dacad5fc30042e4a17ad0b5185ffc3ffe0bc90be487f2410ee50df041b946342f8a1e190eeb8518cf92e309705e6879ac2e6e15070f43826d4154651170e015dcfe3e4a17ff269f94cfcd67e7f473e9f5acfe3e4a17ff0f1c874faa67f1f250bff878e42b4d7d3f8bff8a6c4da7f141f2017534fe3e4a17ff0f1c872faca7f09710f9285eb43d466e3f0e8187e9c526a1e872e26879ac298a4918b71fc30042f5a4a3f0ee487f24298e17b70ac09a57c9dbd4a3f8bd685ffc3ffe5c3f0ef69f0febb5e1d3eae1fc30043e4a17ff0fff94f7c2dca1cc50a629c0fc3f025daf0ad35c0fe180209710a0482a6c3d36099b0f3582dac29d61e870efd8511c15462d8f04dc876e43b024edea9efc5ffc3ffe093b0e9d879ac16d617870ac388794963e141f057782c34a68e5e852e2b5c77e2ffe1fff0b1b87cbcbb5e1c6eaf6fcaf94116e6c5ea76fc7c943d4658df054d85a6c13361e6b0ab5853ac2e36093b0f4382c6c288e16e50e5182a8c43ca16e305dc87b0c15621470ac6fc25c43e4a14090a6291d7aa1bf1f25049899d7c2fb61e6b0b8d824ec3d0e615f0a3859d7e126209f8a3afc25c43d4614090ba887ee43bb60bdb0f35855ac3a3617870f8d8261c43ca14710e5182a8c1562144315c25a57e3e4a1cc50a21971345269615f8b7282ee415457e5f84b8871242892089105388a5e43835665f84b88502415361e6b0b758206ce4bf1fe10a485497e166a0bd4b12fc7c942cca78e90ba892ce2d8bf09710f929f67c384e15e70f97857bc2a3e094f0bb785614167a0a4d0e64878e42b6a6d7904dd876ec17761e6b05b587dac15361c1b0a4d822442ce20a7104248bc82fb3f559f0a6f5767e2d6a4600b6cfc5c942d4a1da536635567e3e4a15850e299527c294e09170bef858fc3e9e089f059e82934e93e1cc90f1c856d4509e0aa310578290c13f61e6b040d85cec137615070a4882f5438062aa1059a82e52e93f1cd13da25527e12e2709f0ff887a9c3f4e1627244fc2cf4b43d709f84b887a8c8e3e08450a2282b9c10de096f0a5782cf4eb5d671f8ee19a93a8e3f531f058f5ec7e3de6) (ReplayFast.packedGroup 6 0xb870f35853ac2cd60a9b0e4d8e9442ce2d611053878246f61a17acd048fac45ae2215270a7785abc163e1d5f7b8887cdd9e2316f74788d34e41001f7118aa993604f70dd7118f9287ffc291a0b0d3096852bc17ce1627044f9a1342e3deb118fffb8c44291a612d0a5782f9c2c4e089f5aa078c462abe14ef7e8870c46d08e7cc935237f4462a4e16af5a8885a9c162e1faf0a4f8235cf0227ccada88c505c3aae1f250e64ae444163dc5118a31960b42ed9f911844d829c372231f376c88c749c3d5ec91131a38797b92231d270b929e0442dee159f33f085194c619a1118fff87a34868d811185aaab8459c21be118f9285ffc3c720a390bfb6b8462b6a2be4e708c537c74f2fa1115f26d846292a437aeb08c7c8473119611850c870654c231ca921bd71846137665110edd7e846180217250f9285eb43d461c535df08772417921fc90b1b826dc2f6e167705768575c2c720985040c8256c2ab61d5b05ad879ac2ad60b6b0fb585f6c2f0e0bdb050382c1c3b0e1c030a01aff843cfa16e3044982a4c394615f90e8682e34149a08370e5b8765c380ac5c0dff0c5c943d4617370ebe8704c2fc60aa3043c87434171a0a4d0beb872dc3b2e1e053196a2d8377c30c010f9285eb529c21c270af387cbc2bde1fef0f0f826043b021ced04f6853dc2c72098552f0777863d4609d504dd876ec17761e6b05b587dac2f0e0b070ec38ad3b4bc36d7904dd856ec3b760bbb0bdd879ac2ad60b6b0fb5853ac3a360a9b052d85f6c150e1787048d8216c17b61d3b05838526c3b0e175b0a018f224143209a943708293474a216710bdc8a4d30dc31ea3717085b8c11260a931ac28728c3e460b8d0adc876e43bf229a50e5878b8612e21f250f518718c398a14432f2c82a8c171a084d041182be43df27159159f85b9329c31f250bd687a8da6c21ebd04de8538c39c61ea70b8b823b417ee0bfd0b1c826142a0e1d07058387c1c3cd6156b05b5853ac2cd60a9b042d8756c3b76161b050c894fc10be876105268535d66c29b60c3b0c30043baa0bd511679616336c31d0d05c69687415be8b6197df8c0d5bd81b361a2a385c93a6c31f250bd687a8d2ac21d03058187d8c11c61fa70b4b853b414c6080f0b1c82614e3ae5e58eab0ce94489ed956184b8b9985fcc2f9610404ab983f2c31f250f1ca79843e4ac16170b08245c3eae0a4d0e648c3e4509e20aef0b0ce33c149a1d56e0b0c57dc888a0b96ff30c7c942b0a098505cb6798614aeee618526a55035cc309710f9287fc4168e0ac70526858e4719de6618b9285ac5034208050f028701500c214170e9387c943c7216f77230ac98612e21ea3042285114388a164f0ae785eb46aee2e4d14df8812438061e6b0bed89314103a149d054e8c44bc8c335775230c2d3c537e1c037c30c500c3d4623772ea38812416b61e6b0fb58781c2f0e1d87329585b8c8cb617e32f2c601863e4a1ea305718529c122e16630eb1857dc3e9e142f0b1cbee84171a1dc31f378728c5c721d86fdd0c30043e4a17ad20a38d5dc65522e4d14df8256c2ab61d5b0bad94e6428061e6b0ab582dac29d60abb0f038281c383617bb54d0820743afa15c305ae855a42baa1c95059a829042e2214910e90855942ff1a9a1860087c942f5a1f6d0e4e857543aaa0afd0a5085c84b15981a18aaf87c95ad421eaf5b50878e5ed4216f7735087c93ed430b8d78e06da863a1aa6a0eb50c7ffc151afaa0f350c2614719da6a18f929a87c130a3fd4fd50faa843e49baa18a74abb043d5eaaa0f550c78e4db3daaa1f9508af94d1ae1f24f950c537c3e4ad921040285a14290aa5215e50bbc852641bca18f3885c942d467c372b73974a4f6ce14570ea987914285231850f9982dcc29e61d0b0ad590a3c3c320a650b8c85f14178a14630f788278c14121eb90ef982fcc2ca6095305298272c2ce64464f790c5c942ffe0b5566908735c3b2e0a6705a38795c2dae14d73db38515c167a8320ed90c5eb42b6a42d710db96c5ce9ae1c030a01871f4f96d93218bff82a7c2a9ea12104ab60c863c8a14293ee3ad88498ee15b55690de29c2aadcd218bffad485ca421cceda90c5c943c8ab621365b7948742420b4ed290c5ffc107e1f570fa79f0dd4241d9218aaf8505d4b82962115f287ffd2242fe2105468535b22431fff054685b5b424317250f22ad884d86dfe21eb10a3884d31a0b1f0fff82a359c431e57350f638863ffe0a8d0ecb6d88628527976eb10c2cf4c25996218f9285ffd44421cd70ecb82d1c3cae16d70a6ba4884167a09572f428555c3c7209b53524648870b826a1f24a2688862e4a15053e1ba70842d4a1da5191a670862f5a1ea30bff9d0dc3a4ed7c10ef682fb43d7a09bd0e9f823b4299e7837059e856d418020bfd0a838741c160e1f070f35855ac16d614eb0b3582a6c3e761dbb0ac38586c822e6b3f1ce1894fc29220bd50f6082e53af832be50bd687a8d678217ed0ff68740c160614ed053187a7c9a7e08a30ada82cf4e3adb3c1ae3382c7d63820b3d7ee085f5c129e2ffefee0f7704116e2ffeeee0c30043e4a17ad0bf287f9415de09d50f1c9225c177614433ea2697063a1ab9c0e2e0d8cb5638185c18b92854143aadb9c18b928755c2a0a7c37058f82e34b43af1c18f2fac7062ffe35ff17df9511c7b7e09330ea98512c156adec18fff85b34acce09acd760c30042f5a17ff0b589a07d4802c7410ee482f243f9214c70ab3858dc136e17b7043b859dc3d0217d704bbba0053c021d374e60874343f1a5e850e5b85cdc136aaa00ce60c5c9538021fa50a02820dd01820add0f92b080439921e390e5b89ae42e620bf90bed879ac3c36171b0eed824ec3d0e147171808228c2ea20bb93c74972a301831fff77a0872dc161aa20129a37bd063e4a671f0b328259473fdf7418f92873243c72625f34af9437c9dbdc7418f9285eb43d4617ff0a6fb35042fda1f63047187e9c2d2e1cbf0e29b0d04149a0b3d348f70d063d3e698d2f42934fc14be09b53b74b2804cbcdcd4195f287c9438a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53e6dd78c7cddb5e31fff41789d6049b32f7112e289ce1c13961dcb0b298754c15961f3334d060bc63ffe1cb55e78c285510e1dcf18b7b87ffcf45a095f0f92a63c43eca1585058f853bcdbaa1fff47b88565d422214b50e5aad0c331e30b1f14d8853bc3e6e0c0104b887c951ee20ba10e9387abdbee209910ac89f96414cddf718fffa3dc51e22f7110a5a9cf9b1ee308012f429d6051062f7112e289cd1d86225f46c3b8c7c943c72eb70ddb8ce8e42e49db718b92858149a51eb71f118874342abea370c5b8c706c160e14910e0182d85c6e315bd0e9a68dc792e20b1ee1b8c2a6c3d361e6b05b58256c3ad61dfb10f46b5c618023c89050c9a2342cd21dfb052082dac2d8214a904239fa4c9985b97184ad8756c3cd60b6b04fd8efa392e31fff7b38852d4396ad430e8b8c5dec3ef608fb0a7d879ac2ad60b6b0fb5827ec10b60b0705adba0c39ce3502527ec8249bece31eaf0a0ba59c3ace341ed0400659c63a4ebbb10a938757ddf6214ef040ba51c5a4e2147704eb82cdd64e2a1113a486c9c6f022450ce938ec1c508e2fc71478882e85b8e2f710fe38e8445d8e2dc718e579e04438adec718b929e944eb020bd938f68543cbd421796ca38c28543e6eb0714c38a11c62eeef7116788a844500e19871e438a3c442d5ef710e438c5abd10e35c512ec089ffb60e30bad0b518580c120617a343e8aa8c300e31f250bbb82e5dfcc21cc96c887bec6142e0ab70b77850fcde0209f7056587b2c2ca61d5305298272c15168230ddd8c7c94130abf3104af87d7c102e1d5f0b57b4ec3676309410ea874ec610021e714ad88298412c24b0d7ed8c7ffc2d9a0a15049a8762c1716165304a987aac2d962fa91c85656c7ee225c51398687ffd6962ff310b6682854bb02a9b0f4d8cbea4d08da9b18a77820043ce20bad0b5187ffcc18e1f3751588594c1666098b05a587aac2faa2fa929c09a11c45ea16cb0ea98254c2a960b8b049a8790439021f95041082354383a176d0bce82034285a1c2d0a3187bc413c60a090bba68ac6100217250fff872cc159654470f568764c3b4afd9155c89d9a3e963782d0e406d2c6175ae0b10acf82854bb0214d50f6a87e743e6e6ea70bb68bea4383a1eab0ed58594c2ea61d8b0ac5940b3c163080105d6827942bca14d4ff98dcc342b3dbf318400879c56462e63165188549dce620a910f48853c42a2ef050f398c755c2b4216a16d98874bc3bdee650ed98c2005a662b3310e40bccc4970ef710f998dcc343f3db331b98682cdba66308010b9287c94175a1fff0a96820d42d9a0a153c6e9ad0cf826164505b285994ae265633050c82d6c3ed614fb0f2682bd582621c810b6485724286e15b705eb878142ca2d0510a5c8c3a4c46e1df2e098c294c2aa60b530b298754c2ea61d8b0f2582b2c3e6615ab0b2589b955aa25380f318c2eb42d461d6d05b68580c120617a30ed38525d54638bd1056b728c63aae08170a939691b64631727050b850fd4461e23184afaf0c34463175722d69451b04634b0147889ce1b78631fff5818852d4f45a0b1f0fff872d42abed430da18c2e849b31d4318f92ae0c42b0a1eaf0e938505cbf9a159edc18f20c429d21eaf3e1c7a0c6787e77c50e01720c6ba1a8831a6cc87ddcc7cdb0318f9282eb42d461fff62e8875b416da1603048185e8c3b4e17a70a4b82a5c3cde0a3f0b4f8523517a20ad70ac2bc6450fa31ff755e8933451e220a533c08b0f4357a317250a329f84317a308015ee8856842d421c8139868294d87a31c5f0b298792c8021bdd18b929cc3438be401129088792c12961fa50b298254c14a60b330f198b7538ba308010f3887c943ffebf910b5882a35dea294d14b688220429021c91054887a4429e214e70a8b8779da0a217e7576882615e1a1aed18b928759c1742455105ecb6b442ecd96d1da68aeb44128e0b1705f3a8b454221bad18a93a6b43b5a309b528f666b47c5a20bad0b51825b410c61faf0a4f877dc1742637af168e114545a36d0d7b88a734416de1cf70a9b8e0e339a308010ad085a84174209d7047b8720369a31f2504c2b434329a308010600825c417021c610ff88551c118e0bc70a1385a9c2c4ea7512f4b7c347a1a21c917c28743461002c75104a38259c39ce09e7058b82f9dee2241ed50887bd4610021f270b0b85adc2b5e1eef05ef8227c928ea751fb88907b38ea3080105d687ffdf0a29d5104b6855b4394e1faf0a4f9551c2b4216a10e409cc3414a61f9f0b29bf5462d9a0a150ec589b933aa315270b57bd5435aa330e90527859442ae9f551840095fcdee22f9510e1b85cbc295e41ed24a37e546100217250f92a1145a4a215a10b50b99443902730d3c6e9ad0cf8260b650b3295c4cac660bd71089972cc67c616510f028cac4c8ae1db10a5b870c43fade651840087c94175a0be539869e3743ede6b4368289f04c2ca20b650b3295c4c3c9dd2518b9287c94e61a78dd35a19f04c16ca16652b89958cc2a9e21132e598cf8c2ca21e0519589915c3b62171f0e1882f3b08a35147058f7e14610021e71054887a4429e214e70a8b8779de0a3d051398685f9ba0a31fff0b66828548ea2157517d48bec43c95bf91840b87c955f2215850eab6be471f22a090e7c8f6e443e498f9184b887c943d46155f44c882114288a17c705738295c3992db91987c85b9443b2e390d5c8de0b597231c210e4062e462aea1f030bc8b4e4615467de70b3878e463ab615871e44b82441431fd918b9282eb42ffe1fff0ec98bea43d561dab0b2985d4c29161d8b0565858ac2b1608d50f56940b42faa76690e0e851f429c20934c4c8e46459d21f191b7d38f22509220a18c8c8c299c6cb26fa70b8d8726c79120a190f35853ac13f60b87704873a463e4a1ea3614882d1cf7da78dd35a19f04c16ca16652b89958cc42265cb3050c8cf8c60ca0aa30ead8204c16d616e305838a4442ff9c2918600825c43e4a6fa71e4482865092215610eb0873241622081b0e0d879ac16d609fb0ac3b824309230c013fd3b82443d0e) (ReplayFast.packedGroup 6 0x1eab1c1c8bea42dee09ad1abb88ddc2d96fec910248254c3a1e1e6b0559ae724153617870f788e70c3fa2bec96ce48563b035308010f3885c943ffe1fc14454ab2a5455214110fe88562555521653052987aac70722fa90b7b826b46aeef7290f02a9183555317250fff82b2c135a1da50fd28eb147072cd28d154c7ffc2fa61fd30b298254c159609ab17d4826b3595308010b9285a8c3ffe1c2d0a1691304868217d30fe98594c12a61cb30f29826ac390214630ba29e0b3115308010b9287ffc28ca09a505d2bdca4135a1c2d226090d042fa61fd30b298254c39661e537a587dca610020acb0f658594c3aa60a530be9824cc3902ef490a0876ca610021e710b9285a943b4a2fa91d6287aac175616530469858cc396614b30f7885144904e1db10f20820843901cd29840085b4c2c66af490fd0754a61122141b0e0d8586caf32156b05b5853ac10b61d5b0f83925d3525309cd1151902c3125314913dce95e64537ef860c894c53bc3ebe8128d094c7c942c72f190c094e7b24106ace296f14fb8a53c53fcc9052b7b8a6b43e1d56d714d50b41001ce298fff85ac43f6a42c70b668a6c42b6a1f250eaf9fab4e42e38390b7b826143d5e14175814728a610021e710b9287ffde0525447342382b2c2d96e0290ea98594c12a61f4b0599875cc156608f30fd5878657392c8c90f7887204385a1fd10fe0870848cd20bf50a528fd9c3b621c753d9c7c0a747921724d814c749c3cbe87c90b7b780a610021e710fff82b2c2d96165304a982ccc13160ab305c585f557392c9c90f7887204385a1fd10fe0b67230f9317251abb88ddc40921e6b054d85e1c7386bec97f648563c3a1ec3c92a23a8f263f4aaec8e1e4c20043ce21fff056585b2c2ca6095305998262c15660b8b0beabc72593921c810410ae7243de21c2d6ce46e72629c24826ece4c79c42e4a1ef10fe2919a3939308010f20b6d23e3930801040887f0411221c812bcc879043a82e370ff64ee5c443d1bec998308d3a55ae19ec98ada87abdb991aec9840085c943ffe15930ec985a943b4a2fa90f55826ac2ca609530565876cde5920b2d3b34995a428a2746cf964c20043ffe1ead12f487f442f121db10fe0944b3f9931f250ac2bb983b99329b10f92b13256992784505a38299d5a41b4c98fff85ac4151af7117464be323899316a7792487e7bf19326771c1c82b1cf14e0af6f464f39c4282edf48e464c20043ce217250f20825042a8248270f7887f443b620ba50f5285c63be935a270acf67d26172a15d4f7a4c7f455e9309410ed873d263e4a17c7057387ddc155e160f04c285ad46aee44c6c3a4c2bd4171a1eaf4da476d263a820934cda4c7c95aa1214e90f1c87cdc29de1f25350f8201411ca14850ac285a14102edd48dea4c56d46841dd49c3c485abd4492b54904538785dc4920b9edaa4ff924296a85490e308251cb44e1e26c2a4ee5243f6a9388dca4c7ffc38be1f9f0ff38249c2aae1d4f48a494b5c395a7cc4c8a4c5c943bb20bd904c78d0842a1dfe498fffac925ec921c5f0fcf8555c3a9e0a8d2c837d9262d6a66012ecf98f1c7616fa490bd382a5cb44dfa49f52485a9c168e59070ae37a926c38ef2493c539641c3ecdf249858b9689b64931c6104a38789dc49316b52d1368926106a095f0a9387d7c169e1d5f0e9385c943ffed8490a5a8505c3aae0a8d334b96874c5ae1dd905ec8563c68421d0eec24c56d42e4a1fff63c485a943b4a146517d4ad8846b3e3ac5178b87aac13561dab05469db1c2ca609530ba98515d721216f30bb9893dc68421619187787e5b8f13c5090eab61e262a4e968955c4a4e24173e1caf45c46ae274712e389049362e2727121c5f0fcfb16243a9d93898b5aaf623c71316b57ec468e262b6adb210ff3bf626cc022c18dec4c7a8ccc02261905ea827ec9fd614950f358718c2d8608870f438250c2e45c5898f3887ffc2aae17cf04d08e0e4151a165105298554c2ca61d530ee9858cc39661f730ef98242c3e660b730ad5876c45f5299090be885b8494ae1ef0db44c567c282e78a6cb44c79c43ffe08356a4485abc169e1fcf04af87d7c3aae383905298554c16a60a8d0b66859442ca61d530ba9858cc39661e4b0f998592c3b6230e90be8855d43de21c35252b752278e12a4890eafbac2349131e710b5187ffc170a17850fc2829bc38ae0a4f04e78e0e42b6a0a530f298594c12a60a8d0b668594582621df30a0587054157214b905ea87c0c39d20bbb0fbc87dac2a861d870b9171c262eae383905298594c44ca0acb37807ac26175a16a30fffa74242c060903056b82b3c70720a53054685b342ca216530f25875d33a131fff0eab8e0e4151a7eacc684c538412a21d08da84d687c168dd5098f9285bdc130a6a1ed284c760cf671c509bccb82d3b0a13261918009471b72131725670485e5b3213172505ec85c942d461e456db8850a576e21eb90be28786428c609e329a07f8262f8a1462df04c2cc41481de098ad5ba6c33c131fff7704c52d4396a7c38e704c2f6575418e098b929d60412be5e852ec08519477fe6da6e304e3c4414a615530b298754c15961f330ad59bc04ce898a098acf929259061b2098fda8237d041192098f9285cf4130a75110f91608270ee20add0b9e850f4ad1a09fb0efd85fec3cd60b6b0a758206c2e3615070f4d823ac2d5e1f2505d685a8c3ffedbf10eb682db42c0609030ed385e9c292e0a970f37828fc2d3e1ff70a46a3fc51e220a530f1c915ad87a18ff18fffa5fc56fe314b50e5a936632fe3c7f10f92878e577e1c7f1850a900444b621ed4ddf8d15ac38bddbf18aaf820043ce21fff4ef88724415221e910e788551c29ce15170ef385235a0a217e714d8915ab3be315270eaf85c943ffedcf104ec85195c3e208a70f0b876bc3e3e09f70a4682f643bb239c377d882c3c3b1e14b50e5aa87c4832a550d4418787c73de20b1ed0f8c55f4136a17e1040187c4439fa4898cf78c7ffc291a14ef0fff85bdd75e21f374788bdc44296a1cb50e9387abc282e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c02e09cc5c943ffecdd904a482d242f4a0865471c8755b9c73c4390fff638e63f1a1d276b1c6d8e785220ac6eb1cc30042f5a80390f7285f943fca1415041387b9c3c6e09ef0bf78587c13021d810e76827b52fb20b330f998594c3aa60a730a458792c2aa60a4b0ee58c3a5f0729439059e856d531b194398fff85dbc291ac439c788adfc4c781f8398a7b85cf5e072c8390bb7856d509b1c8398fff852352071f03984778be4c136ab9d8c81cc7ffc802216cd050aa2e4300736de72dc6bb764ad19dfd9860085c943ffe08410a20b376416920a670fc692bbb2fb30b2f04f78e9c34fb3d5d910a89991c3d0e0b870f35853ac15361c9b5aec72f663e4a08391f748706367b309fb0efd85fec3cd60b6b0a758206c3d3608eb391b77766a9521ef0ceecc7c242ba1edd984fd8ea647261cdd98f928714c39dec8d8daeccf05412e1d5d98f928559416ca3a512e268266c562a6646dcecf7b64380614030f3ea3b64983a1e6b040d8786c2e36095b0f438d1a42ce20a19055185ee42ba1ded985839b0e416d615317c8873b66532a1ffec76cc7c94d43a1e7d0b21930743cd61f9b04ad820ec1276097b044387a1c13521ca33323820643b861f870ab58596c11d217593d4785b9305b31f250f518559416ca3a512e2682a6c13361ca30551879ac29d615070a238700c5a9e1402c26cdb5e54bc21dbb05b58fd0331b30a4d6ef07a366fd5a8f115e787236616beb20905aa82cf42abebf58c86cd5f343de1e0d98b35823ac3cd614eb0bfd978b37eb31f250bd687a8da4b20a030e8182c0c11c60ba70fd38725c2d2e1c770b378287c387e0b3f0a768298d2cb215b5772c85b5c9a7eb1590b9187c8c171a0805047282614290a16850f6f8203c125e16cf0e18859452ab21db1124f8e0e32ab31725334b8bea4d96e0bd90eec8523c109e89590b918561c16d639c0c4acc2e350b321eded8acc7a1c130e15870f35855ac16d6166b054d8281c38360b07592c7b9663e4a158505268a4d43d0e1e6b054db55832cb31d0d0b9187a1c130e15870f35855ac16d6166b054d8281c38360b070adaac9669a7e46d6e92ce1d24102e152704af85abc3e6ed3196f1487ffd58b2088d0f2f6b16612e21f250b5187a8c2ffe1fff65cc82114388a17c7057385cbc3f5e1e6f04d798cb50b321e390ada87ddc130aebe9181a8befc7b7e54470b19878cc1266165304a98754c16661eab04a587eac28960ab50b66b7b057632160f0a169d61428c61f030ec18593c2e523112e5ccc7d7c2b6a1d5f49cc8505d5d3193998f9285eb4284e0b27299f98cb50b320ac704c29409410361c1b0b0d95e643cd60b6b0a75827ec3ab61f0718c4616662e4a1505181a8befc7b7e54470b19878cc1266165304a98754c15a617d305998272c3d560ab30fd98252c3f56144b744c6ba6629de1725534c820142a0a1e0514d8b91842deda6998f928c0d4b43a1e5f17df8f6fca88e16330f19824cc2ca609530ea982b4c2fa60b330ad98272c3d560ab30fd98252c3f56144b744c8a6c42dee098511bb8d5dc4092fec90f3582a6c7386892905b0a75a41022d528f44cc5ffc156a08010f3885c94175a16a30fff85b35bd82bb193ac2870b4285a1ef10a3185d14b05a1d833c1685db439020b290a18851a428aa36330a90877643821bb198fff98cb4135a0acb0f658594c3aa60a5305999705ba63309710b9287a8c3ffe91290a5ab78a42d62d0e90422871142f8e0ae70b9787ebc3cde09af0446a98643eee150505508268470720a530f298554c2ca609530ea9858cc3966084b0f2582b2c3fa61db30f99856ac5f521fff670c826b42d9a4638e70cc5ffc3ffe1c2d0e9691304156a97691dc06986610021f250fff853a4130a16391abbbafa517d2172d0e16850b43a5a9c190b2985b4c3c96f8e9041087ac413ead7690fd06706610021e710b9285a8c14a60b330f798202c3d561ef10a31851442e8ad0190410870c55ed21c8159308552c3c821d530b599295ba03308010bff876c43c6609330a998254c3aa6175305598252c3f56144b0ae987424156a1e410e1a9d6143f4215750ec1850843deab261049c853e3d7d317250e028781564c18be9840085c943ffee6e952f4be3a42ca61eab70748bea4135a1ecb0ea98274c12661db104a0859443f42b2610a1082f14f63da5e98400879c43ffe08210e1887f443d62b2615f748594c14a60b330f55872043de22fa90f20826b494ae3b530b656fba610021e710fff85b4c39660acb0fd0826b43c822fa9252b8d5a3cdd308010f3885c943ffe16cd04e6b3d2539d208210e1887f443d62b2611dc087bc43c8a1541059987ccc2ca61d530ef9827cc47f99ce9840085ffdf1d21653052982ccc2b661eab42b487f0439020941211b876c3f1d30c010b19b34a43b6217c10bc8859441482164f0a549851ba1d31d270a0bbeda3c1d31e710fff82ccc3d561ef117d485144135a2da50ed86bda6100208210f58827d43902d7698ea0855d32ed39d690a28870d43b6209f50aba7eda63e4a1fb52163b75a4100a09850a4285a1429de1e5f05a7859442dee383905298594c2c6668ad0ed8775a772d21e5eceb4c79c42e4a16a30fff8bea50ad209ad0e16850b43de214630a289385b0ad31e71549487ffb72d308010f3885c943e4a16a30fff878e4f14e14ef0acf8757c3ebe16cd40d4a1ea42e5a1c2d0a16b91a42ca60a5305998262c3d5638390f7885f5428c616f70ba28d5dc46eefec910248743c3cd6b9c90a7087ef4153617870b5987acc136639c30ea985d4c11a6bec90439873cc3f16146b0ac7854d4b05aa5090aec87504b871e4698f3885c942d4616330e598792c2f569fa90b7b85414707215530ea987ccc2b561ef10a31851442e8a1db10e84827d4386a1574cfd4cd5dc46eefec910248743c3cd6b9c93b34a9424169e29bf7c309ae630f5317250fffab6a42ca60acb04d685a943b4a1fa50a328bea4758a09ab1c1c8254c2dee1db31abb88dddfd921d0f16bbb6ca35b531e710fff8294c1666) (ReplayFast.packedGroup 6 0xbd458b38829c42ea208d10598943fb9a8b1fff0b669069bea8b50172ea36d5162cd63f650f3582cc42a62171b1b58859c3f28b8785046faa51457c999458b8d994441135a945d9229d604c94ef64548a2b391415ed91458f9285eb43d0a241576ec8b1349f32539919098500c5d121c18e722d4c34f9f616f6fb22c5c942ffe1fff0e4687a0c950a1d530f998742c28961ccb0f65856ade48a090f05eca9e13e48b17dd6d826c9163ce217250f9285a8c3ffe15b57c429929c3cca1e850442abe142a1e17cf057b8791417b214290e4687a0c950a1d530f9982ecc16e614f30e858732c3d9615ab6db8aedc4c1fe6e290be28263c3c321ef10a3185c6438121ee305b09192448adaf85ad138ec2c558209fb0bfd879ac29d6081b36c469e17b6e20ab5307f61e163ffea5850a5a872d411bef5850fff872343d0616cd25428754c3e6616b305d98742c3d9615ab04d6879c42e4a1d0f4c02879151a12ddd8fac2caf94163ed5858f92a7c143d0a16f6d2c2ea215330a8184c2c2c7ffc2d1a5d81232cba213330b1fff0e4687a0c2d9a5d8115de8788c3b5a0acb0b658594c12a6f084c0c2c5c943ffeb885120abb765350a148f040787914391a1e830b668aef42a461dad056e87b2c64261d5304149a3d3350b172505d687ffd190a1c8d0f4185b34bb022bbd0f118548c3b5a46590bce87b2c121e176d0ea9879142a5268f4c642c5ffdf10a17f70b179405c2e6232130e0ca12167eca203efc42c56d53e09b8858f9287a14110a0b76f442caef4b431a8858fff8723528098885e6ec822fbe10b1eab0fd5a2813a10b171b044d879ac16d609fb0bc382c1c558233011e6067c163e4a1cc93253a9c139e0b1f250fff873242b6a64a7538282c3413bda7059e72bb76455822798fd82c56d5d609bb05e6ec8519bb60b6a274788b6bc3d60b1f2537d4873247e16e9051d896cc163ffe1ecd768264c16180209710f92873242ce21491056087c24fef19d05e6ec87afbda0b080105d687ffc16161e4b056585eaca88e09ad05f187bd412ea1d75046082474286a1f14f482ecf645581a9058ada85c7b920b1dcb5bfc624163d5615ab0b298754c11561dcb6bfc6841610021fff326387b3417c61d7504ba82ef412821f14e702c2eb42d461f4305a189b9bac0b1fff0b668520d4009a6058bffb9014153d86058fff89df59809ba058f3887ffc2b9a633120346a816162a0974e502c7764d5098a058b9282eb42d461fff310b8230c2e86176d0a31857342a8a6e16ee02e3015d1b2ec058bffb2fe4134dcc05da0282c7b180b1f470f33ba363680b1527040bba363280b16cd7402790179bb2099ed202caef4d90a2d0d049182b2c5f626616cc02d1ed42e49e8058fff876b415961ecb0b298754c13961cab1bff9069b400b16a34bfc8518dfff31fff05a1850b4135a0acb0f658594c3aa609cb5bfcc72adaff337ff049165fe63d5615ab0b298754c11561dcb4dfc8dffce0b19bf985d68772cd04e4a84e5fcf376410cd8bf98b9287ffc2846ca7945bcbc7e57bf21f470ea382d259bb1bdf98b9287ffc116ecdd905a485e9410ca08d705a38299c15ae16570acb8715c2eae1e570e33b388474e209576edc82e5cb21ace90f8fcc30042f5a16b15e7ca0be4888a14c70ab387a042b020aed0af6a0b6412e21ea3553cb75e515f2d93905b5827ac3836160705838fd0429221c030ebe87f842fc61f0969c862be752721ca356bc87a8c160e08470a018edbc380582f98600bf5e42f59bcf98b9287ffc116ecdd904a4855243a9217a50432b96e43ce288f9787c87244128e09670e738279c3c2e0b17054ba83e417cd88f9d9dc8589be1f30b1f040b8549c2d5e1f37607c683e7bb721ef0e07cc79c4175a16a353bcb9de412060ba30b0f87bc4bd420b330e2fb20e42ca61e4af3bcc53bd56f1a7798fff85fbd77725ea1059987e7c2ca61cb57ea86ade7bb72095f1d3862de6116ef27951bcb56e415eadfd9609c68de6180217ad2222bf5e62fca1fe56ef0775e702f2b5791fa0ab5e616d61ebb0edd875543ba9b579dcbc879ac2dd6081b0b8d852442ce21f510ff06e5e63d460abb0eaa877543b760bbb05b587dac160e1d870a018700c39460893573c605e6112a74c76ef0826ec3aaa1e6b055d6b9e63d460a7b0bc385ed42dc608430e098504c154609872e26855acfcbe157b332f87d4429e9aa79d3eca7ce394f314b56e3ca89e3e4f317250fffb37641692ce213096689e62e4a1fff045bbf1e79bb20b490eab771e62d62a9b90ada85c94116ecdd90e3285e9410cae5b96adc82c7c2a4e0bad0b5187ffdff721603048182e8c2f4614971d38826d416661c5f0b2985b34142a1e4b04ba7fee629de08170f3885a8c3ffeebb95ddc85abc74e21d4d05a682adc2d5a0acb2c608594c14a68f10dddcc5a8c3f4608631d387aee63e661d530aa987cdd1e225be8d9dcc71842a8e08c705e38509c114e16a70bd3af6e674e2ddb9859987ccc2ca61d5305398522c2aa61dcb671c756e63ffe698d3e26796e7f37299b9060087e056c71f9b986008510523220b66ccdcc5bdc39dea128d4dcc30042f5a1fff057a87ed5bfb2c1390e2082b243b920bc90fe487d1c298e1e67051b824dc3d6e0bb7053b87a0415da15ed4f9c874dc291af2b9605caaae51e22c6093df48554b55738e090b9282194b031f2b984b887c943d4615d7040c8256c2ab61d5b05ad879ac2ad60b6b0fb582a6c3c0e17870a438706c3a760b070ec38e94415461ca310f28250c2d8608130bf185b942ffa0afd046c82494281209712c3387c241621c0b98b9285814280a17d777a0820db3e731f250f51856d43992bd3905eaaace4172aded9549c8700c39461e7d059a85b0c292216e312188206b567309710b9d87cec29761e6b0ab587dac2f0e141b0f8d8261c2a368538de9cc25c4137615bb0edd82eec3cd6156b05b587dac2f0e091b0e0d8526c3b0e853990f2852453bb21670ec9cc22ec3b760b9505ea6a4e62b0e1d8705b587dac38360b0705dd85244a4be)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241521c68c84c38329cc51d2887a6c16d61d6b1e1f880fc389dcc958f7bb829439edf4958e4687ffb692b1fff7352a92543e1a3cd8d24ac7ffd362a1cb50f2fae995a12a3a71059987ccc2ca61d5304558772dc129d09595ba8aef5c12b465904919985c2a4580958600825c413f61dfb0bfd879ac16d614eb0b8d8776c3d3608eb0fd8824c43a6214090520852a476f9bb158b92ab495d1b19b15846fb0c543cbdab158fa185db42d460b43330b8518c3b7aced8f18afba9474e2dea4e18ac79c4175a1fff0b66a6594296a8c150f55826ac2b560bab4bfc8594c12a61d530469af84439661e4b0565822ac2816174b0aa9827cc3b9614b31d38826b5c1ca1c2d0a1687a0c150614830f78824e42edace050ece8248c15ba1f9d15f282c7c169e16f7710a8ac64af9a65690bc8871d43fea1dd1051887f3c5c9a37b966529c3245f92095af10ac20056dca1d0f557285f05a10ac37104fa8720474a217152b53630562e4a0bad0b5187ffd002a0aa50ad28e9c43e5a0b330b9987ccc2ca609530ea9822ac2f560a6b0ee5b9e9415061483330bade942ed980158bffb7d951fcacfe50baf67f962e4a17ff1bffabb939fcb29b163f263f962d461fff0a41b3d9428c61cab0a16975138fcb08010f3885c94175a16a30bff87ffdc1ca1653052982ccc3de6080b04c5820ac125617d56e72852ac39560aab04a98754c2ea60ab30fd98252c3f561ecb04b9826b4385a142d0f788518c2e8a63313c1696114f6723ce90a1a8720412a20b290bb6825d42f821455049c876743e8609f55572adb955dcb146904f4825743bb21f7cdb72f1b954dca1cf77482855db4dcb1f3d058f71b962dee1d0f05a78e905b5cb5485050c95f9d72e1aae585d682b75deca085d0b7b8743c169e14f90fe78b104a90a2e4d1980b6593b9cb080105d685a8c3c46152305a187d0c28c6176d0e0e8587591ca16cb04a9850cc1716094b0fd5854d5a0ca1774e472c7ffc135aba050f7a821ac502271a6f072c2eb43ffe1e4b0565822adb74a09acefb2c772c4b029da4f7b2fba953b4a37fee7b2c5c94175a16a30fff87c0dac0a1e8305418520d7c22ce050a318248c285a0add04d682b2c2ca60a33059982d2c13961c6b0bb687674173a1f9d0f89a2e94101a3f670be2858c42f822be50b7b82d3c3a1e1fcf17268e904588254851d05b6596537e3cc0ccb2c2eb42d4617ff0fffae9950cca2b7515de9a11c5a1acd450ea982b2c2d961f4b0b298254c1666098b0f15b9994cc2e0a1d0a41b81942ed9e6658f1182d0c3e86f264c332c5c9544ca1ffedd32c7aac17561653046982b2c29663a7116867c9962e4a16a30fff8518de8caa2658ea48569474e20b330f998594c3aa60acb045585eac3b96afa4fa32c2004175a2b7515de9a11c5a1acd450bb68754c2d961c1d0b0e870cc2a9609530bba82e2c3f565466e832c8a54c6627866f032c518c173a1f9d0a168e845174a08750a3e85f5470e1afa58fff85b35cf4a40a70b566de9628c61f1305ce8248bcf4b0bad0b518788c2a46179d05a1b1443b74b1e230a9185e743dea71a70bb662e963ce21fff04d6877d4159616cb0e3a8594c12a628d305598fd9d21b19da58f3885c942d461fff04e58772c2ca61d530565822ac2b5609ad0e16850b43de214630ba28520d660a1e22e4d2c79c43ffed6050b66a8014950a1d530b5987b2c10d609ad2c228a183bd4b4f211bffa9013dd4b1f330a598754c11a61dcb2542b241417566616f352c2bd55e4a08df5d5261a963ffe1cb55a526ea962e4a1fff4852872d5694aa8c54552c55243a923a71059987ccc2ca61d5304198292c3b9630e96e52d1964ceb2c0255652ecec41001cca58bd68f2254c220a18da52e929474e26da715ba91963494b0bad059987ccc2ca61d530a458554c3b9639f5232c9c9b3114b1f250bff878e4153dd0a5851c87c93214b0b1f7052c5e35414b241521c687c9439928f4541a2b34933e4b17d564e4872035e4b1d0d120a87c9439928f4576eca0d1411be0b5f669271c962e4a1f250fff822fc8ed2cdd90e29856d42f4a08651d388727c16661f330b298754c3c960a4b1874852359072ddb90b9e82fdb5a4b08655edc734962d5e1f5f04af8757c2e4a1f250fff8af943c72f8851980abd14172688257912a24942d1ab124c492c289c3bce9bc4d892c2005424a9bc50a40ae093424b08010f3885c943ffe1f010530825842c021d010f13872d42d9a0a157ed8824d42f4a1d8b05c5b48942ca609530a748272c3da61c8b0bd0919643da9f2258ba38599d3789d2258400879c4175a1fff5c12a6f1414c209610e638789c2fba1cb50b6682854126a0b8b0bc58254c3aa61c8b6482a6fe414ba08d4dc12c20043ce20a910f4887dc5804a17e6c412c3004136a14915ba2a65142bc2be090538700962e4a16a30fff872d42d9a0a1523a8855d42f4a1e4b04a58594c12a608cb04e585b2c295646590b568248c2a26162ccde2c5c942d461fff7362875242f4a3a71059987ccc296616530ea98234c10661e4b04558292c3b960bab1874b871416de15370e46a1714950ac9051d5ea6fe30b8b0bad0fff873dd698a91450f4199d64136a1e230bce8747c2eda16cd38d3787163ffe168d4f6287cdc175a16a3232c9909b3d8b080105d687ffc13ca15e50a8082c0458e214ad265379b163e6e14ef0b9287ffd858a1d057162872350c0a1d1f04daa65142922bd450bf0bd9142a9de2c58fff85a35e489c2c58b92b9314120a0a050b7ba73169f3280c5050c87064389e173142426d31639ee154f27cca0313c98bd8c50e7b93e65018afb457ca28553bb18b1fff0b46a23142deda8c58fff872d5fe8988c5c8a293e64296a09b57da2be515018aff450ea7603176a8a3c3effa2c7ffc2d9a5d8115de91964834daf45e09c8537b9e8bcdd90a6f63d1610362fc92ef76dd162cd63f650f3582cc42a62081b0b8da4c13f68b321365ec888543e52166b04b58fd943cd6156b0598854c410360beb3fbc87784e51983458bc38ea647961) (ReplayFast.packedGroup 6 0x1c030e4287c141122149105ae85c84af8e16c10a0c87d6411d1cff58f2f85eb42caa0a55040e8507515ea1eaf0eab85c943e4a0bad0fff82d25fbea1c850f8285b34169e1fcf0b2887a0d366a176d0461a9cd43c45fdf5860087c943d4620491abb879ac1482fec90ef582a6c3c0e17870b2082aa473860a190aad8756c2ad60b6b0a1d8706c3a760b0704488524428061c03183082d843dc215bd057e824443c260a930b4485b942c8a42c50b9c85c943a1e158f0aecaebd42ca617b30fb9970e375eb16a3046587aac2c5a14630a41975a315eb1eaf797ac30043e4a1d650bb28539415ca330136cc8b30c108e2113044882dac2d8217211094633d63e7a16f6fa7ac557c282eb575046f85bdc3d5eaf75060087c9413f617fb11bbacf643cd614eb047285394390a081b0fcd8256c1376150704758700c112214910aea87b04af8daf75ebba879ac13761dd50ac68797baeeb166b054d8296c2f0e39c31980b6dd46fd21e5eedbac7c94390a1f0556babb5d42b761dbb0bdd855ac16d614eb042d8706c160e175b391b82244af8e1c02f6bacbda43cbdad75860082a042d2ae6750aea6d5d611be16f76ada879ac2cd60a9b052d827ec2f0e0c010f9285eb5ff6a08e50a7287c14390a1eaf793a82a05ccea15d50f4a87b043b82081d0a488706c2c360b6b0a758756c3e0e14190bae8500bcceb0c010bd6876ec2f760b6b0a758706c160e175b0a488c1849f8e1402f93ac30041482b4750aea856ec3b7617bb0ab582dac29d6085b0e0d82c1c2eb67237044895f1cd731b4758bd6a21d4103a0b950eb487cec3976156b0a758506c2ab61c5b391b826a4283188758bd682674393a6b992bcc82c1c11220b6b0ead97e63ff6b1eaf5fdac3004738633015ddaa5ed42baa1ec10ee085244fc3a0a18cbdac76ec2f760b6b0a7582c1c2eb628c8dddac30041482a3b50aea876ec2f760b6b0a758706c2eb6089105908f223476b17ad4eda82e54103a1f3b13629da9b3b6b0c010bd687274133a5799342c82c841121d5b5860085eb41036095b04dd8541c2baaa9b5050c87704133ac1b4d4dac30043e4a17ad04728539429221c030f6087275836b173b04dda7d23fd6b17250e82bcad43aae1fff0b669a89da66a383916ea8c6cc2c661e330b298254c389609cb04a58c3a46ffeae9504918548c29067538f95af4cd474e1b2b58f9287325416a08050a7287a14150a08b76c5a8237c3cbe178d0aafa12d5716a1eaf0b9282d3c3d06f9455a1ab28142b1d84b59d38b4cd5716b1f776ac2762d61802097104c88564417e217f10b4b85a042be21c170bc6af0d3416b0c0104b8adcd4108209910ac882fc42fe216970b40857c5b86a1fb0db9ac557c116e1eaf4a1a79cd63836344cd39ac22ac2956165304a98712c1296b334cd9ac272c179616530ba98792c2c96b3359874875d3a66b16a30f99852cc3aa608d3648292a1537f20bab1d5e674d6116ead34f69ac7a152869ad358b9287ffd726a089f0e5aa1a95326ac5350bd2a90d38a6b17250fffa2a954869b935f89a82c7d326b1fff0e5aa88d50d49c9358b92874157629f135d31aad8d50c0a1d570fffbf8d5286a963505f37f8d63e4a1fff040287a14150ab8850e7b875dc396a8584db1ac7ffc295e96358e5aa90d50d49a6358b9287ffc2a921d490bd28e9c416661f330b298754c10660a4b0ee58c3a4163edca54352688d62e4a1fff05a49fab5ace1bc359e8ab70d63e36089b6842855ac16d61eeb0e0d9c97b686bb3d91560af523286b16b105afa4753486b2b753f569196515a9f8358400879c4175a16a30fff85b35934a6a274bfcb5815400a9da57ffc8548c950ae0e5106b852ac3aa6165304a985acc3d961d2b0435820ac3f66094b04d6ae814f6721c2d0af1850d43b7a1ef1656a825d42eda782d04a885bd439020b294ff278f562da609d30b298754c16663a713423777562e4a1d05718a7b7563ffe1cb54352ae99410021fff0b6682854b8a2b1d516868add4fd5a0acb0b65919642ca60953046a8262c17168cd4d8eac5c942f4a8664c8eac20042e4a1fff5a4a85e94294a1ea50e8282414140af4d50e5a85a350d4a2b753f569196515aa2d0d130682b2c2d96165304a98262c171617d5796a72b57562a0bacc56af8b541001f2d58b66828559392cb91046a78b56142a390b2e288235415961c210b2987204389609411874b414319ab1c214f927d357e92aef95057a8af957c2216f7060087c942f5a1ea37eaa8740c2e0614ed0f768298c12c61e9f049785b3c3e7a1cc90ada8b135d6aa095b0aad8756c16b61e6b0ab582dac3ed6166b054d82f6c140e1c1b0a4dac964112214910bb28a284767deb55b52c8f2241432166b04b5829a42e521e6b0ab59a434120e0afd0ffe7f55612e21f250f5187ffc2a5aac550aa782f3dbcaa4f9904fd877ec2ff61e6b05b5853ac2e36093b0bbd87a6c108e08eb1d2892adc6602164d0e6887ec5012a09310f21850242dc614c51e8677956180209710f9287ffc2a5a2e4d66528dee412b6155b0ead82d6c3cd6156b05b587dac2cd60a9b0f6d85e1c17b61d3b0a7d95f9c74a24ab70b26873443f6209310e9885024148214c50a549b05b58ab1f250f9eae154389e1cc90ada8b134c94e3fad1abb8dee5c0aa50a6dc2ac7f3db0ab2e4d66528dee412b61d5b0f3582dac15360b071d28b81562b6a32acd02ac300438320a194fca825a429522800cfcae58442f59ef958bffa6e54397e16df054f85fdc399e162f0b9885e34482a438d1fb29405da14a5d46cdcac7c95072a1edf0f4f8203c125e17310f9e85e342c7224151fb29a963072bbe11664aa5a542e3e154f05e78ddf456ea7ead15de82eb43ffe1fb50b66876b4159616cb0f658594c12a61d5304c58712c3d561c6b05c58252c3f5609d31874aba542eda1d9d0f92ab8a4399232bd056eb3a535d2b0a83550273a565c9acca51bdc8256c762a281ccb4ac7cf5a52a174f04178b935994a37b904ad8756c3cd60b6b054d82c1c74a2a905195674a562f1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc60cccb6c505c3ebe1cef0a778549d23a9f16d95f2b3d143e4a163704db85edc2cee09770e9b8765dd0020a4d059e878e517f1ce6d860085c942f5ab1ad67d6aad35fd5ab06d763685814280a2be567a28772417921fc90ab3858dc136e17b70b3b8560412ee1d370ecbba0042fae0837052682cf5ee81ec6d95f287c95a0daec054e82a22154c0ac84d66ecb4c343dae091f0a8f8265c127e1d6f7ec6b8f555c52fb0540888723b60db17ff6da6741b62c6e09b70bdb859dc12ee1d370ecb8575dd002173d0526858e517f1cfad8b928508c3a0a0905050287cddeb5a08010f3882eb43ffe16cd0ed685b2c3d9609530ea9850cc1716094b6ed6b8ab413ca1de505f285404126a224b0aba776b6175a16a30b018780c28da1e6d19f47d6b63e4a17ff0ec282f1c39ce0a370597856bc2f5e146f0b3785ddc149e09cf04578715c2c7292acd8d6fbab42ffefead6466824dc103ecdd9048f7fab62ffe0ac90fdbb37643cedeead840082eb472160a150f658754c15161f3764668579417ca08d5051194843755b17250b518530c3c461f790a41bf823155b16a30a918248c290668a6c956c7cf5b0a9e2ad860087c942f5a17ff6466aecb438821dc905e487d1c3cce08770f408560415da15ed0e9bbe334fd5a72177e868b435bc1215d7057a82b2c2d961d530b1c87cf42ca609530fa582ccc13160bd305c587ed5f05a0805040c8256c2ab6175b0f35855ac29d615b5055d87cec2f760b950eaa85753765b17ff66968269c2b4e1f17044b871bc283e083f3f569c85dfa1a2d0d6f04b1434159616cb0ea98594c12a61f4b6f16734b63a4e17250f9285eb43d46b8cd0b1c8205d9c5a17ed0fb18238c174e16973f569c85dfa1a2d0d6f04b7434159616cb0ea985b5c2ca609530fa582c15bc5b0b3304c582f4c1716f82ce716c300412e217250f92ae0b4288209910ac88251c2e2e0be73f569c85dfa1a2d0d6f0487cf4159616cb0ea98594c12a61f4b05998262c17a60b8b7c1682014160a090505028299c3ece08e73f2cb50b62e36149b0f3587dac13f60b5b66527e0b77d9a1ffedc16c5eb43d461fff4be6877b429c61ce30553b7434fd5a72177e868b435bc1214d7056585b2c3aa6165304a987d2c1666098b05e982e2c2d9aeecccbe6c5c943e4a1fff7f668209c3e5e15ef0bb79fab4e42efd0d1686b78243e7a0acb0b658754c2ca609530fa582ccc13160bd3047982e2c2d9aeecd4cb28795c100a0ba50f52856d439926d7904dd876ec2f761e6b05b5853ac2f0e1c1b058385d6c66021491050c8fd0438060b610414939a43c1dfecd8aafa7b337d9b16cd7766a65933d9b1eaf47667bb362e4a0b0541668d7fb1d9bb6cd0a93a21336d9b17254266af0343ffe15273f569c85c5a1ade09056585b2c3aa6165304a987d2c1666098b05e982e2c2d9a99653eb3a0b3610021e710fff85f559452c9c90e408708410421db10a2887bc439c21c2d049a851d417e984cd8a93b7433f19bddd57e866e3362a4ea8cd040bb77542deda8cd840ba2133919b0b550a93aed355e9aef4d0b5782eb42d46bf4d0b018240ca421bf4de6028285dc89a6f00f7a6e9d35ee99af4d851b87adc14ee8c04fba6c5ffc297e1f170a3787f7db809a74df426b21359bb2156f43026ed37669aa30ceda6c28dc28decdd90ab76ad36180217ff0bc0aec142b4db34d8a118205d269bfd4d051b87adc14eeedd57e867f5362ffed54d0a5f8569c112e146f0e378507c3fbe083f7c86755378a9a1f5f04af85abddba9c54d8faf85eb43d46b14d0ef68538c39c61ea70b8b85ebc3bbef60cd8a6ef845829a1fa70b37870fd5c19c14d8f3885a8d8c9afd0d0ea685d342ee2b23137809aab42d6216cb04a9850cc12960a155a26719363ce216f10ec2856bc16e2d24d0e2b949b4af0dca4daa42b2f6412b62ba55cb8749363ffe16b10b668e42c142a0acb0b658594c12a61c4b04e5850cc129630e91646ad1362aea09750f41ab293c89b0acb0b298294c13968f1116466e1363ffe16cd77b2be0d3d09bcdd90f1f6a1361726cf44e426f37642d7d884d8b9287ffc1726fd0ce826c5c943ffe16b15052874342f1a099f4302872d42f4abb14f7c6c5c95f8f21ffee7c6c25c42e4a1f250bff87ffc17e208970e0b8714d9bb2dfd905a48561414cd9b8d84b887c942ffefd8d05f885fc42e2e089704cb8705c16ce1c5304c2b7f63fb1b1f250bffb2c35b31a163704db85edc10ee16770e5b825ddd00215d70ecb85cf42c72fe610fc6a2fe3b31b17ff40c6872fc2b4e1c6f0a0f820fc3a7e0abf0b6f8735dfcc21f8d505260637e11acf4504b887c943d4609495f08aaa34108a14450be387cbc10de096f0eb78295c135e1f777f308714c2e7a1f8d67c86aa363e4aa28d0ff78787c2a3e0aef7f308714d8271a28d8f92ab23415be14d705fb822fc3d0a1f8d63926b23629be1f257f308714dc91a080f609c87bdbc91b17ad0f5185cf5111a1d03058187e9c3dbe16d70f9187e346cc9888de09c8797be11b1f250a53857bc2fbe163f049f8737c3eae15f704c2b37642e7a1c530fc6858e412923a71059987ccc2ca61d53706c8c3e43c960a4b71c88c3a590720b6b739a8227b961b17250fff82d254619b30de6ec824fba61b1f2566ec858e4281da30d845bb3d1457c9830d8b94b6b93fa1b14237a4aab433ba1bed350f9267436108e31512bf36b4363a4eae0d15f263436137617bb0f35853ac2cd609fb0badbd5138a1b08054a1a9605bf21b1f250bff87ffc153e1cb5649aa64d42feeed350e6b6c436180209bb0edd85eec3cd60b6b0a75859ac15361c1b0bad8e70c7b59ae0d8f92878e416beda0cfb06c7c94393e86054c9a82fddda6a14d6e306c5c94100a0b054a1a8535bb41b1cef7506668366d7a16a2f506e74d42b6ab2b57f5a822dd19eaf4f5046f8557c2dee14170b92b7035781b0b050eab770379fea09fb0afd877ec2ff61e6b0ab582dac29d6081b0fcd8256c2a0e165b0f4d823ac3d5e0c010f9285eb5e5ea237759ec8e70c2806) (ReplayFast.packedGroup 6 0x9965568668cf6102ebd3ce19ec7c943ace163956f66f4f611be1f5f0f9ba8c3428461d5f6eee85ac51fba14b50a93853bd25ba8add0f57822dd227a2be4ec9ec7c943e0a17ad628e9ae258c22ed1d0e0cad8442ba9913d85af8749d7c221cef0fffbc0f4106a884d0b6682bd5beca16f70a0b8557d4dca17250f9287ffc2a5a377d5a1e82d3c3d0616517072abb742ca61fcf0f7987c142a7223775886b29353dda1d0f1abb87915a2e20ab904a687fcc17aa08d30e0a8752c2ee9b43d8f9285eb43ffe152d0e42a3435607a830d76f688ddc6aee29bf68b894e64129a27d6f81ee9b742b3db03d8f9285eb4390a237776f68d5dc4092081d14df879ac28060a9b0bc382d757f698fdd8a77af7742ffe15277ef6af845d7ba17c70573858dc3e5e086f51f6871bbd7bb08b70bff85d7ceb02a3dd59eec30043f021ea7436e8249b47bb0b5f52eea1b75cbba0af6deeec549d15b9dddd8a93853bc57ca29b14cee822dc16be159f04da87abd8db9e5ddc2eeb0fb34bbb1f2f6cee823bb0bbb097105f887f9db3bb09b5736e667763e4a08357ef6b7475109a0af5776e8749c2dee1d570f42822dc282e1cef05af8557c3d5e9b14f76ef4cd57099aedd8a61870c43c4642390ed86db778c22178d5ba29471bcdbb1f37536ec53bd8dbb1cef436ec5c9595ba1d050b7b8557da23a1417627672b763f6ab2dcc56eda89da66aab1cd96ee66742abefcdcc96ef0b7519bad6717b4e70b763eaa16dd34ac7f377e83a959d7a6e853a5fa3a70ad05f3b13b319bb94dd05d67d3763a4ea8dd4a0e85bdb29bb0a530aa987d4c2ca61d530469822ac2b5617cb746ef97b42a45a8dd85f3873dc2e3e6a27699aa3875563a09570400830042e4a1f2505d685a8d3bda1cc9218ca65148e6261292d349929c15ba985d5c2eb997522ba1f030a4187a0c2a9e0a8562ae8518c3d5615ab44828594c3aa60a734dfc876741186165d158182f3c14fa69290b988243c3f620bd918398234413d20a410aa0890e38abb1f250b5187a8c3ffe1e130b71879f4398a16130566826b42a2679390491645762a464a850455852ac15561d530b298254c2ea615ab04358712c1396170b04a5825cc61d2a85cf32ec25c43e4a17ad0f51859ac12d61d6b0f35855ac16d6081b0b9d851ec39f61e470f4d821ec68d21491044887f54281217e10af0871241492f6454c768553c150a16e53264873142e6a16e3053e893a41039b85d8bfd880051f39985d84238c545bf39a85d8b9285eb5fb3aa79d0401855745606141d0f8e9d4e5f23a090f05ecb5673bf3b17870a23879ac29d6081b3d1363e7613f61dfb0f3582dac10361e9b22b569e761002172505d685eb5fb3a080305be85574103a141d0f8e85db5f23a28db0487825d417b230730ea087c53fb3b17250b5187a8c2afa1e7d048785b8c17b21e130a31b5676168aa104cacee167429d26a27788eb02730b3bfd1d385682f9d89da1cf6cccec2d55113a0add0f9e8ab04387a09fb0afd85fec3cd6156b0a758206c2e36147b05bd85a1c11d65025534e857dd0639f69d98d98e6cc1246152320b38aacb4d3b6a27699aaac75913a929d604e8755c180209715476826442b221c170bc68f453253b0c0104b885c943e4a1ea30fa682334299a1ccd048b8758c3eae1cc93f33852441122170f0af082f64148216110b9082e3d513a1cdf6d0ebe873513b178d1e69722762abef41cc44ec300412e2a09d0ab0875841012bbecd04ec557d6d11c09d8bffb1c73013b0c016ef685e3413761dbb0f3582dac2cd61d7b0e0d85244112215e1052085c846229c71dcbfc9e4e4156a8aad0a2587b743aa69bf8d58ece0e463662dd50b198594c13961eab1bffa683473662ab2c18ec2d9d51d9fd1d8fffbb8242c4ddd1d8fff872d59199ed1d860085eb414321c190a5085374103a1d55121f8cc342d75c51d84ad994443ab5f91d8bf0852441036141b0f35855ac3f761c7b5c767c4771e228830d88ec86242f59d11d8600825c42ffe17810fc0855843ac21ff1040487a9c2b4e1fa75a0e82b1b1c3b0acb0f658594c3aa609cb0f55872ad37f237ff4d067e8762ffe20036482768763ffe0b430fa1b4874139a1ecd3aac938e59c09d21d85d685a8c7896df650455852aceab2176d0b298254c15061eab0fd5900b428c5f41d8e93b5073683b651967387507616bea41cca0ec5c943a0af244d20ec300412e217250f92b5fb4100a0b050e8282414140acfed77f6826442b220b670fb38239c2c727e590b8db50b43cd609fb27cc7bfb77c22c3ed0b7b73fb63e4a0a67177e858e533d9d7ed8a0b87c943c72c3ed547682c7de48a16f6ddf6c26d4a04a6519153f7afb6136a41590b8d8226c3cd60b6b04fd85e1c160e3094d1f6f67b43eedc3ed8a74a67b307db0b410e707f7b6106a1f377156777b62f1a8508cef6fe3b43e49ededce868cc035bdb17ff0e488539c2c2e1d170f8b8725d89d9e5edcd069a09b4bdb17ff0fdb820fc2a7e94350a2f767b63d5e99ed8aaf853bd13d9a9ed8b519d85c3ffd89ede8f687ffc391acf44e8f6c5c943ffeb2ed0fafaa135b5dacf44ff76c5c94100a0ba5447667bb6180217ad1980bcbd4db32178710898b1042baa1e6b04ce85b043f36095b502a826a3b5db14230f9b8757d15da0835669662bb789da159ef976f13b438bdb2ed8b9282eb42d461fff05aab13b599da0b6d0ed1b213438be142305c9a4d3399db17250fff8757d509acf450a1187cddc55a159ee276c7c94f9f6f8eda8939cc3371db157d0bf08854b31db17ad0f8e8765351db78a73ff3abe1311db1725687682c154619d0ede1b687434116e17ff4fb6b3db438def49566ec875bb3edb17ff0ad3bd2557609cf6d95f2bd2543e4a1fff7426bfab560daec054e82a2215909acdd90f4b87b5c123e151f04cb824fd26da170d0f1cb8db326dba36d7ec678db79e0a099ed1b6f413413bdc36d840b8257c3ffece6d0e5abc5b428461d27045b87abc2abe16af0f9ba95b532da1d56d2b6c5eb43bda0aa70b8b82fbc2e7e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1d970aeb820dc2c7209710f92826d439921fe904ad8756c3cd60b6b054d85f6c383608911a34850243892675ee401c508c116ecdd8f801e23b42e6db0038f3885c943e4a0bad0b5185ffc3ffea33d04a4855243a920b4905528569410caadfd05018580c12061da70bd38525c152e0a770f378587c147e173f0a5f82b5c3de21e3905998594c3c9608ab147185afc38a6489f0b4f9004438be09b525246b7f7fb7a1d5f045b8af9429de1f37703e91da4102ec4fd0aaf87c942f5a1ea3597eafbf42fda1d03058187e9c2d2e16d70f5f87a7c2b0a0a4d059e8a13c2945befd860087c942f5a1e39637e85f943fca1f2f0a8f8795c2ede1c530ac2b79f38dfbeafd437ec7c943ade14af0e2982cf53c51eafd8a6f87c9438a60b1f059ebb8a365fb1fff05aa872d43d5e1f250f1ca782429d288f9320c876843d42a4fd6a7e8251c104e94fd0433753f741f21e70ca7ec7c9438a68a08d27ec2e9c7c81c4fd8600879c412e21f250f1cb2df43f021c610ab0875843fe208090fd38519c168ed0810f78994641036161b0599822cc3cd614eb0b2985d4c13f617870f838774c3b161e4b056585eac2b16568d5a84889a42c4ec07d049372df62abe15270f38825c43e4a1ea30f7882ccc116616530ba98774c3b161e4b056585eac2b16be7d0422851143e5e096f052b875bc2b0a1c530b72824ec3a760b3b0f3582dac3ed609fb0ead85c1cad1a1c030a01a78a5623a14af6edc87ddb7cfb1cef4f3e779f6167a98d8cf3ee49f5ccfa1f250b4b8265c14ce0be70e2982cf48889e67d8f9285eb43d46ca7d0e8185b5c3d7e1e9f753ec714c167aee58e53ec2c7ca1ae1d5732539687c29bd927deedcaf1f580fa1fe7052fbf1f715da0af6de3ec300412e21f25723e826442b22169704cb8299c5cf2158575f6791f63e4a17ad0f51aa1f43a060b030f5f8203c38a69208d43ef13b4172e140f155c9929cbf9ab85d2b46781f6296a0817403e701f7bb72ebbcc03ec26d42b6a15270f3887bc4163eddb90a93879c43de20b3304598594c2ea61dd30ec58792c159617ab0ac58567dd77b08010fff85b35371a0a150b569d9a42faaa9ed3d9c824d507da1774fedec508c3abe1e710f9285ffd557a1cbf04d38569c3e2e08970fdb821dc38de081f0a0f820fc3a7e1cd70f78b4cd57c220b330b9987ccc296617f70b298254c3aa608d30f42822ac281609f30ee582ead4bdae73d056e91964153e1eb5628eadb74383216df6c9e856a42c5ebaad0a619531c1271aabd845b82004175a1fff040bbdcf43e5a14ad465e8279417ca1fc70a8093fa41666165304198792c994d8cbd8a93879c43de20b330b9987ccc2966165304a98754c11a6084b045585eac14d61dcb05d587cdc175a16a30bffb9cf48cb20ab5041aa2135cf4acad505418520c2eda146305ce87c4bee7b155f0f5782d7c11bea73cf39efa3741759a73d8f9b8749c29de1cef0a0bbccf5967abe11457685bdb967bd3350a938e9c3e67b1fff041a85b342a4e) (ReplayFast.packedGroup 4 0x9d830a7387b9c2c2e1d170e4b8719c3d2e1de76ec1c714c913d9d8384b885c943e4a1ea30fffb3d14129217a5043282ab4115aa4837541b1a0c2a9a08cd0a668529c122e15ef0b1f87d5c113e1cdf049f8e9c43c7215b50e2985614167a0b333d63a0274509e165305ea85e7c415e1d8b0e0a877ec16d68b70e341c7c95c506da8349418267bb5071f250e29b2a0bd5071f2f04b7a1bf39507d2830f4fbca0f114a1627424174a0e3e4a92838f1ca8a0bc507cf8d04cb68a0e3e4a17ad0f51a320c2fda1d030fd387afc2dae15b5753e6320e29be1f250e2982cf517f2158577c66920e8ed215b50e4f6120e3e4a09570b8f85615ac7198838f92858dc136e17b70b3b825ddd0021d370ecb82cf42b0a29b145fc6020e2e4a1fff778182e4c38caa30cf781c5abc12be1725580182014174a17a515f28237c2e4a1f250f51bb40c15c61f270a538585c122e09b70af782f7c2fbe0a3f5986ab80c28461d050bcf857dc2c72d9ed0a5ab9b73da07c8036d018757d5c0614df0b92874150a0615470f73b0cf42fcd8503df0887abde2061c6104a38209c154e1cc762768789be207e10305afaf80c152e85dcf081c231c284e17a70493826d567b9be03f7018587de5da1ff6f701e97759c05ae03841abfbb39c07d603047bb13b511da1f6eeb01e180c296a99ed7ef6826d415ed8603dd01a23b5f8f9ba03841ab9b73b4070c010b9287c942f5a1dc905e487f24298e15670b1b82edc12eef003058287414140a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa4837541b110b488715af7bc17110fc506f842c221c55bdef05f8438b9287c959bb21c5304a485e9410cab04379417c10e2cdef782d821fde0c165e489f0e2b7810e3e4a17ff0fa38771c104e1f2705538269c174e1d470433b760c144df7838f9285ffd17061cbf0ad38225c10ee1c6f0a0f820fc3a7e0abf0e6b85b7c2b0aa0a4c5c1c7c953106) (ReplayFast.packedGroup 1 0x1fff0fdaa020c3a1a1c8d058685234151ae0437821a110d4886b4434c41a510b688717ff0a37bde0b2887))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 20 1 [21, 22, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scPropC 13 1 (by decide)), (sz.scPropC 14 1 (by decide))⟩⟩, ⟨(sz.scIncC 15 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scIncC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 21 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103)) (b8 : f 8 = false) (b39 : f 39 = false) (b42 : f 42 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 78, 85, 136, 145, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h78, h85, h136, h145, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b42 b68 b72 b103

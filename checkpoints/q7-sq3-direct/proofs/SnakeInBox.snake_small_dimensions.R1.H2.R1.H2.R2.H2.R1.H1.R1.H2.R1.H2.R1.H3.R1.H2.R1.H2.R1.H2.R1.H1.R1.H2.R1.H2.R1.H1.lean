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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059469) (leaf 114909770817677))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579275))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 135802505322675))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 57729796874309) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 59929625501773) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567638062))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))))) (.fork (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4522389) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4522429))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4522431)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4538821))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4456921))))) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 37716295688) (.fork (leaf 39327498320) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40535769206)))))) (.fork (.fork (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 5866179))))) (.fork (.fork (.fork (leaf 48861127243) (.fork (leaf 6046425) (leaf 6128355))) (.fork (leaf 51008873041) (.fork (leaf 51814277715) (leaf 52619682389)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6669093))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ffa2b7cc1008b0b0589816181624058a30819841cc220e112308b3823308a43ff81ec583dec12460abc2230f5ac1ef60a3c21f0f6ac1ef0a4e4527b376519460494052f014c0c20d829e1ecd83dec1ee87a61f220ea38527a3ff81c5e0e3b03900393c0e54072c4397038ad0e60e0dd0e450a4f47ff183a01fa60e5a03a401dc01ec60f8203f003f2c0fd48eb347db2286a9414293dc11860dc4739039dc1d0c0e8b07498398d1d2e8e7b4651be44823a22939149e8c5747ffb45e509280a5e0298016a80b5060923055982c5165405980599039480e880f7a07e303abd0f908fb343f22472d138e0ada0651828680bcc06665c6b972003c840ca602af23e793d408d1b0541837ed0d6d1da2149ee0a33056982903e64293d194782a61e9e07b4bf6160a507cb94a201c8d8242149e89c7c14558f90e990a4f45af2315dc1308b7e06058397c1fae8eb6456d5f2b87d92293d194605e627f42286ac7dc96e115b43e4e149e875447c72286a71ac293d1d8c076c076f03b980ee8c00b0765a3a6d0bcc0a1a08d94fe8852723ffdc0f6864e0531d86287ab01f50149ce0064280014b814bc14fa43ec02939149e8c57702da18e81c9e0e52074301d100ed80f7a03ef03ef80fc45866701d0310814160f9e477d22718b79a8ad2bb676009301683eacc0740fb245272282cc0a08e2a073b9798473f510f81eae6047443181c500e40072a0719b6e44723d810c0fac603e43a55dd0838c039081cbc072442b65de6b01da3e18b74e3bfebba580e60ac16efec06a87786dc896e207b7d80c115a45bcc2def815b03bd580b8b7117c7e0ac176ce08028a4e4527a2d791276049e049f838c81cd40ec603b701dd1c00e85060505814081d368eba43b02271808e88a4f42b6024cc12fe86d446d5a359c0d6c06ca06df0360c089092c504812248df5cc31080ed13766b7103b3a11ce8a4e4527a16b918ac8ffe07ffb79890928092a0495812580a540a5a029817f690c040c0603020396c1cbc0e9203a501dc81ece0f8603f103f381fa4875a447ba271c0ccc8ca6069381aa031c40fd646518f9101f2ca20007d1a15b124a57b7c1f5607680a7d23dc81d9e5f0312dc01d00bf228faa0527a2d7918aedfa62fdf22df818160606072f83a581d6c8fd747cba28680b2405e60f210c528200a293d16bc89c72fd8a29f814fe0f4f07c523a9d1edc8ca3050d5f3dafd5a293d1ed68f5246518179a51e43ec9149e8ca303e32179a51dc3ffd0aac0ad307ab8293d138e483c44b913e204c12885b042b97e48bf2a8714039017e5039853e08473c293d194720a20e5c413e080288e7423a2293d138e5f69440f8218c10d4086b047f812001cbe0e62438b3021511eea6290360236190ccc866846b3835c8194c0cae037e038781c1e0cbb068d8349c0d340d5e068d0b16890ac12c8072337c0439243ea81c9408e7423a2293d18ae88f74333219a1194c0cae065d8346c1a4e069a06af03468be7c8510051103d3c0f68075247b5a286819460a7643722372d0dcc8d67035b035bc0df80dab07070b16818068c02651e171181ea4cedd1ddf0f73be7905e69b195f242f99a293d1d2c074c439921cf9194605e651110a4f45af2315dbe528c0b075b23f5d1f2e8ca302f34d3b83e32eb081d56b9491f0b0fb2a76e97c78be020e7f03e916ea03bd4100508e88a4f6f89a113011340e9603a621cc9279c0a1ab7d70a4f45af2315dbe148c0b030303f5d0f008ca390495b9103a723c0927543949167f3743962d42b480e817c029dbb7bae0ad80ada07250239d11ee87c6676e8392811ce88f74333219a1194c0cae065d8346c1a4e069a06af034681f34840047ffa2cd8b1d8854205ab2966d157c5bca139b81591b7c02bba18840fab0473a293d1ffc5eaa07e981cb01cb40e8f03a403b7c0ee00f6303e003e080fc00fcb0759a23ddacca443e033323339199e8cd2477f232980ca80cab032c0285c0d500d02033e034ec0d5c5bd26f39a17684d3007ca456b97144bb6c098347db3793412b40f466d57230c8719413920ed0040042d723ffd0e805e7745a782d48bd30853c029f038fc101425fc4333232980cc00d2772990e4a0473a23dd0ccc8cce4667a3349194c06540655819600d2006a806af01ac81a7606ae0767816b918ac8ffe2f39a9a600ad485602c8434bcdab52060a060902db918c485ce191f0faa07ab81f580fb179cabb1616ba1d9e0e4b07b903dcc1d045e672f34910f8b7503bdaacca0e4a23970fff42b002cd81c94534cb0b50740bcbd0a4f4735a271aded41f601f5e0ecf2c31231081f565ddd446b177e115a40e4a07b917690bb500f5703b417910a7d4293d141e0b5e6e28891d488625c5b04c1b10d855d41f581c96443e07b983ffdbc0e85602c8422cd80af4537d077b23a081f5453b205272293d1ffe8b4a0beeb78580f2c8c17045314e0dbb740ca6079fa33dc141e09ca0eec16118b2525bbc0785a7754144e474502752165019fe855e432c02a0c1a562bba149e8b5e47ffa2d28142658582f0336180b7b61dd80eea87ec88e8a267242ca1d7caed90f9a8527a2d7914261dd82ded87754248085c04fd90359c180486ca070f0175ab7f43dc8bbbc0ffe072516f7c887c5deb471f01ce81d8c0f4f03d816f887b1c1da01ffc0fae5035977890802881f072b976c039241f58bba45db02ee9877a87255da8872503dc829f491b22ee601da00fac0f9a42b603d5eed8d7742df0c3d3cbb9a1ee208e8847e073fa15b2ed9c293d0ac05bdf6e2e964210af45dbb072583bd91d568a1703b403a081ee607d607d503d5ea3655996c87430c811860c47538808dba21882c78a2ece38a1d9e0f7207b982939bb528a0b077b23ea8b88a0e82b7230adfbb4d39152b32dc6aae6603eaaecfd7684bb304735b96f0aaf05db26a5ae0bb7350bb2e89722e2f8b50c0e7d6e46bb2816ba1c965d8a6e0a0ef68329232a9195e8ca60655819600d500d5a069f16f4c62541cf81de68f8e5c8a95994b8705c6a03aa2100108028a4e4527a16b918acdbdc4499898c0a2982338129089658729205da2e8617438ba665d44460783048182e0f2a42851754418c48d5746ad34121194c0cab033913fb11736061805d3060690f3c85f21292823380f0888df426f0670508b004bc4209220a89c24293d18ac8c5747ffa321c18ec8be70519832190b3405ac464509c9c3124312950a886a846a921aa919560ca6032a032b81ab406b0069181a701a1c0694033a04b86e85411d1149e8b5e462ba35990d688d6b46b3835a80d6c06c006e7037881be60e2706cb81bc0258a0892422422afc1204887e043d0248c092451372dc603ca90a140a765264828cc159c8c7642f904b902e0437f9200173e20e209151b9fb0a4e45af3737cb9e4860045d50606917040b8f1395b713c0f0884deb9ab0e1e47112359c1ae406c0722f06fc46fda359c0d6c06c006cbb5a88200229390b5c8b5e6e6f818010bec0baa02e022e08171e0b6e6e2786d880f088574426f0670510562a3e149c8c56462ba2fa817ce0784463b21378190e0c62428b5042ae68225c8722a5c47b9035c5f16a181cf8b7223bce0aac5c8842ed02f3c20d48bc3037e237e91bfc8d6706b5035c80d800d8e06f101bd81c2c06b81481172c81df57182336219b3031223129734066aa722a56652e3517225b9485c810755a100508e8db8a4226022681d068b1e2a2f0401423a22939149e8c5745978166016640b3303a2031ac1d5e89331ccf8224908908f0e443d0137808248886042701e39b9140fb36e16dc2f858f196787d55c178200a11d1b904886a043581202df743eaa45b43ffae38c1005b7ba8b1e03762376d1ace06b606b3037ac1b0608924224221e80824884e2a234ff41393815a9b5508d2245db832ae7f644e0c336215764663232980d380d570ffe960b0336666aa0e6d6e2a1ffec83b1c8d0fff4569d9898200a2d7909848983442902ec80b808aab4fc2258646eb41b51445236ae10fc08924360236091ace0d6a06ef8378edc7511e2304448c05af4100508e88ffe040f0207c10d4086b047f812001cae0e5a472f9705838d41a691a6e8ca6065581a701aae0d5327f627ff6c1643ff8300141261ffe86160617970950b380b37135589c7281cc16b918ac9a4769be81aa11aa4a6ab45b7232980ca8060a06ab8357c5a00318a1c9770564c531ce60fad704a149c8a0ba24f0401423a22939149edbf542800141814160504028116fe5b7f6844c044d01cd91cde873844e309a7d1b1cda1546b381bf133e510f8b7c23bda149e87320bf72271ade643a08149e89c72df096e280f8cd1271ded056c1481298a4fe5415b04d408d8e43642359c0d6c06fc070f01c18a90d6f34777c25cade641058439c15801d9f6a8e163d2142b71e293eb0b840661ffc0893073903a181d160e8f4749db91ac16390587ff03b7c0fc00fca2b0a0fa287ab83ea81ee56f2218acba1b1fff5bc547ffa2c4e8bcc29391ffedba607d796428b75b45e6149c850002975b888200a2d792032d7a71336a387932209046055d2359c0b98083606cf81b50aa0412b218840ecf07d596ea10ac16966b7223e6ab7223e8e149c85ae462b23ffd0aac5b912dcca16d818b6590947d1a31080c9d6592149c8fff47d596428a2f28c42076796a8c7cd4293d6f9e392258670bea043f195085af22e3c54dce51d73ff43ea149cdb8542835862adb0a2c2c0ed00ffe2dbe16de51ec6d49726ec8f6b87ff03969a92f41ba29f4d4970527a3ffdb2165abf2d831406ca0b850882c84937641d2e0eb743e203e280e9807e42db222c38138f6d8eb6c5637ea0f21f32b20a1f720e8007d407ffb6ce515a65b4746210392c0ed00f5707d503d581d9e5b522da60eab85af22dec0e540e8e03df03f3ac18c3a081f5e0f7307b90392aae2453e9a2f28a4f476301db01dbc0ee603ba23b2d1d36c00b02c901798138f3fa208028a4e45af36b18b5f2596a2d5f96c18b6368a060501053e9a2f2893b024f024fc1cd40ec603b603b781dcc081a03ba23b2d1d36c00b075f21d810b2405e682ef14fa4527b6c14a036505c2844140c9b2124dd92c3283add0f880f8a03a601f901ed658df6af1928e8a0de44401e270ffeb2db0ec603b603b781dcc07744765a3a6d1d74c00b05e701648138d3fa2149c8c420505814100a040ecf2d6b8100111ce85ae47ffa2cd816b68d36469ba195019560cc2034701a50b5ba5aa3429e029ec0a7c080a02b226920575416b918ac8c06060382d8816ce4be6149e8ffe050d81c781ce6076203d303d681ebc0f6247b303bb90f24879c43d423a8d138d6a92b5760ffe2d5f966250ec807c066ec87c487ff012681dbecdd91dcf040042d72684d0a840d37465581a281d9e5989453d014f80ab0862244250a4e462b230c8188e89ef4609483f862b231290c488c12728b0bcfaa1b04014527a2d791ffc59892d372208c1276049e07178399c0ee08817040d016e816f40ecb6cc78b57c7426585f4b0b320f51d74857a034d234d9195609c605e7832980ca80d2f033301a300cbc068e056f9683d0a0004c0436a236a91b5c8d6706b5035c815b406ea06e7837780a9c0aab15750ffe2d2c81cb01cb40e8f03a403d8c1f0407e016af8e84cb0be9616641eb61440d348d364655832980ca80d2fb47b0e4b05272293d16bc8c576cc7227180e805a3945bf031bc0c70072e074b0b57c7426585f4b0b320f5b0ba069a469b232ac1d6c8ca6032a034bc0a0c06660346019780d1d683e0802847445272293db41c88220226022680e280e8e039f2b57c7426585f4b0b320f5179e069a469b232ac194c06540697819980d18065e03471683d0a0005060282014080e648e6f439c29a7d1b1c8d9246b3835bc0df806d6a53359be1fff0b5e462ba3ffdb3e88b7b0639031cc0e54585d16af8e84cb0be9616641ea3ac90d348d364655832980ca80d2f033301a300cbc068e059b59bb85272293d1ffed9bf439003d3c1ef40f6e56af8e84cb0be9616641ea2f3c0d348d364655832980ca80d2f033301a300cbc0678034702cd8b376534c4753a14000a5c0a57056d024cc4f5a86ec46eda37791ace06b606b9038781b06070606d704064112484c2482f8300d086c04a012ce0f0787d559bc859b166ee9a643d5ecdc429390a0c59a03feb59b607255908852736640b03c0fff47250b57c74261616641ea1a691a6c8cab0653019501a5e06660346019780d1c0b3629a62e6bd080088e747ffa2af8945249c90409a210c084008db4451023dd10e60b4302b222b882bf4392ac2ed5776c2fc3928b31487402aee8ef683a0590882ab03928b2dcd97a2cbda3d580b5c8c566cbf230180c08884aa03287422c89a03dacb9597783b103b5c0ee540621ffc0fd2074783d881f7f4076b216590926ec83daa8185659ac3141d881ec4cdd91ed5040147ff02078a0dc396a188407402cafa1d881dae07722aedd85f87ff165541fa40e5a03a403d881ec60f8207df81f82c27d65451f5e07d407ab55db87d782d7918aed94645bd831c818e60e57074703d781f7760de887c5941472f83d981f8760ea11ce8c566c989617d16560b2e047711899407aad55446b034d90ca80cc2034a0150ac8b4239d11ec0a1b07ad011d8b24a0ea356c9387a9425137a50da894ba8e9d0fff446b02cd834268542034d234d9194c0654069181a701984069409708589915d48574460bd29a834d232980ca4069c223c162687ffa2cd8a6f7583e9bb23f1e0c9d45e69bb23f5a149c8fff4327585f852723ffd11ac5282458582c780f98d03045698297aa37429399e3e3ffe08e88a4e4527a3ff81ffe847e03a423a0d19464dd966fea125814341cca08e88a4f47ff1637d08fc08fe074701d210e988e83439b2328c0a1937f6149e8ffe2c34963351d8c076c076f01dc11dcc0ed343ba3002c1d748e9b45e702718867e0b1f9fd10ffe2c6003f4c1cb40f6307c101f801f9607ea47db23acd867e0b1fa505588728bca11d1149e8c57424a110f8b15485100511038f81e9e07b003da03dad0ea487ac4777b0cfc19460bce058fc4f98527b62891efe0f8707c521ee9867e0ca39c830a4f6c4d21f691d64877e43f42285c163f49c61f648a4f619f8328cb126078027208ef785af2315d179c58884605818181cbe0fb7475b2313d163e53369c823e9e149e8e5207bd03ef81f8c07e447d9a3abd1df4850c26eca2f3819460b1f04e301250239686664667a329819564d8309f08349c0d2444e34970938240d6c56730f910a4e47ffa125ac31537643f24293d9bb209c61e05076828bc94fa84a753ad86211525ec2d5596c527c1c4122a2e7ea1c96583a29f506ec46ef2359c1ae40d66037e036ba8abc1400ac28e81a149e8ffe07ffa1f2915a656492b2603bf9acb63ace080286ec46eda37791ace06b606b9035980d940d8306d7061ccb5bc293d138e07d6b05b0a4f47c9b40c0ac98077e6b2d8eb28527214000a0c56141d650f73b05717ad18ad565c456d15a98ad7e07682bcc15e5d0fb00faa077b23a08149cd81d42830eababfca1bf11bf48dfb46ff2359c1ad406b606b901b001b3e06d40705036981b2e06b807ab81005149e8b5e6bd3877619bcc187306012300d14260a0f0224222490bac084e1c7d220d8130489af09710fa745af22a980aa405c045c115ea01eae0eab45272293d0b5c8fff424b15f7d14260a0f059b01e591e7e88a6060b959b016dc86182b390c478200a293d18ae92404eea8359c0824c9bf06bd81b281c0e0e1e0413012a830e604c246d5236ad1ad406b606e10360c1b96070602242224918048c034860810d810ee0bda02fd21111190e064a048b029d9144c28d044e7029391e168f1a44dd15eb9194c0cde0677a70e862b21a601aae0b460631230492d743d5c08028a4f4535829b814e4053a080ca99b530cc07104c88211210d6c08360427129085e78ef687d503a08aeac87d8077b23d5caef484014527a1bf11bfc9dd866f30359c1ae4053805390284c0d800d9f036a01bb01c1406b80601a112111248aba441bb8faabbaa359c0dd80abb458d0fa786b301b280da40e1e0c3984064aeda12fd1f4f0a4f45098283caeb4575b46ed2376d1bbc8d6a035b035c80da00d830383036b8762604485c7d0c03896f0fa78200a1028152c5733157507d8077b35b551ace0d66036501b480df80e1e0200a293d16bcd6ff429c029c8141e0a1307ab95c9d08145733055d22a5c106e083b02e0222491b068d86435b035c81b560e0f04c122eb86014100516bc8ddb46ef21ad81ae40d830383036b8112490c11c7e0c028200a1049ae2c0aba46ed2376d1bbc8d6a035b035c80da00d830383036b8762604485c7d267585af35c200b80854e44b58373d1ba68d6a06b9036081b540da31d89812b04c142d790b980b93133aa99e80e0c8448435b036ad33f43d5c08029873080c95bb9ade80aba441b820ec1124ae1f09850ddb46ef21ad81ae4070606d712628200a1049adc40aba46eda37790d6c0d7206c1836b808908426244f0b5e6b6e015390b808dcf4a36395b8200a2d79172605cc133d09a15084c112208028b5e436001b500dd80e0a055d35b280984883b02e656c18200a293d16bc85380539022491806883705c9837380dd925f2149c8a0b2b5383aad1ffe8b361c8a95994270615764cd883319198e8ca6032a0348c0d380694097087ff4a9740624462523049395d59948e5c293d126656824280029c8142e050a03b415a340fb00fa7458f03ea8ad20568e47ab829390f2c8c1728a7b5858a0523c6a2396d6650777d0d58200a11d10898089a023f023f81d2c0816047d03a0d163d587a080284746b3b210400898089a023f023f81d2c0816047d1587446fc3ea80ed00f57ac290d832c8b06a846a9232980ca80d23034a5666834e21a79194c0cae06938349825c22bae18ac8ccf4669232ac0cb05049542a33fb10d5c5eae0ed1596a142f5852149c8fff6b2721f2115a652b06b261594514bd584a149c8fff69545612ab23a1f191ffe8ad32b1152b085272282ea37558c8ac6c50300755a3ffdac7e56146b1a073e8527a3ffd0a000a170285142391de68eeb4569d0d087ffa3d4915a65612a5610a4e47ffa24a812560a5e08e5a1999199e8ca60655819800d240d3b097081f19a53b4ac2149c8fff424b0b57e39ac545d1b1e86c86842835a80d6c0d7706c1be93a6f3041aa4af423580fad57122bb42d5f134c55a882002239d0b5c8c5647ffa2cd8a592b91527fa140d4a004d2dc27ff8312950a8d3834eb00354919560ca6032a033581a6e0d4b035801a8019be069402d6340b94e6e0b43063d02b0817b608f76ad4815d116dcad07022a02bd8102684a6a7f90cb6432e232981956066608e5b88585272282ea31c3ffd15a652b06997010011ffe8b3602a108a38ab8c16164aed0b57c0d348d36534c032980ca80558434601a3aacc4293914bd4cc208008a4e47ffb525914bc0a52052b8282c0a0805022acba2b4c162c52b04aed0b57c4d3055a84b0b258300d348d364653019500d18068e055f55a7aa3505aeaad18400859b01508939244e90ab105420d09a8a380ab0869a44218329810268d23020a04b86282c210e93e5525ca9f6857a0a7d310f81dec84014527a2d7918aed55f46058303816e40b770319018d01f2e87a4479b22f3c12660ada0b23155ad0da88daa46d5a1b591ace0d6a035b035bc1acc06ca036f01c081b060d9226932112111248a6e08511f9b934aa489d09848d66435a212c8129c0d6706b50b0940e0805fa17ff04744527a315d1ffe8b4a2a8d03ca90f3cd53d533e21bf11bf68dfe46b381ad81ae40d8e0372037b81b2e0710035c0452c76a890190593222cc11bed48042320309c12048c76451916178200a11d1149e8fff45a505938a53293bd036a236a91b5686d646b3835a80d6c0d6f06b301b281b6e0e1e036f0372c1be439fa08a58ed51164c88b3046fa1190119609024209228c812a4e836149e8bcf2a8703c8d12660ada0b230e5242d7e1dd509de9540dca143cfd2c9c529949de81b511b568d67035b01b280e0c114b056d16a98200a260d0984d4fc425a02548801510d05af43ff8a9d80fd307db21f291dfc8f3347a322338163c150416380537c74045285715d0a4f6a7023edd1f2e878043d222338179e0b1e04e30541029be9a56887c54996a5a03e391e54879e4bee857685abe17ba02d723ffd15be0b3605ada1a691a6c8d374653019501956068c06918355c1ac6068e034a0357c0cb812e12a5d02db917360a4f651d024cc2f5285daa973060aa055164e294ca4ef40da8951b2e050bcf2a5283cb90f40964e294ca4ef40da88dab46b381ad80d94070608a594128b54c2c782a082c700c84a260da338914b46cba1ad81ad61f870fc00f23877bb4a0c779c2c4c7ffc3ffda56654924587936787ffb51b115a60fa7699715215239686664667a3298195606a8069dd4838aed05ee84d3006245d0c8c4a8200a11d10df88dfb46ff2359c0d6c0d7206c7036ec1b2e06b8046fa119011960902420922548bedc2939a4b5362e0fb054611f4f0c2f05b7231590c2c3a19063122f6e6dcd4aec23974af611ce85ae47ffa2cd8a6988ad22a0c2355d0d588d5a435733fd0194c0654065581960887c0cd3069381a680d500d020697032a80cf80d3b06690472c0b58d38345a182d08182e060a0609023dd09c80b6e681c82e6c0c4885da05cf853e90f8c8796477b3508d26342cfa52d4a227815c60aff445d811881e7e964e09de94a654986927e0da9040069db23c2da754883e284291d840af8081348a582a39cad429390b5c8c5647ffb50010a540a5a08e5a2d3c0ccc8cce4667a32980ca80cab0354035780d640d3b2979a182818243a19297b0b6e87ff14df4a7f053f91f5d0a4e47ff07ff69dd446ca9f8c31591ffe8c1229bca31891aa68b42515d04004473a29390b5c8c5647ff03ffda7068ca603290199819ee0680034601a800d480abe29cea35491aa686aa432a032ac195c066a066f81a501abe0d37033a016b116860b42047ba3189145c233156838a2194e6e12e705610204d08a804a605b7215d1107c0aa2027202e6c185e057c29d514ed912c404bc42ea226ec5f7d4ec5a7640ef368258eea85e787c6877b23c2d0f2c904b14250130973f51d3a0b5c85da29bd817401dec8f0b43cb227c81e7e904614250593820334d36080085ae462b2311d1894861606178318916dc8b8305c314e251a6c8654066101a380d280d5f056534c1457743ffd0b58d02e457b81ac12204e58e0b5c8fff469381a680d5052ed0b590d3b481a52dca95d94b70ffec29390b5c8c5647ffa303ca06a0c17030503048887c5039063121891168405da02d621a69194c0662033301a580d380d6305b722e6c0b9c0b9f0647b4ba00b009cdf051f02319107c14fa477b21e591e168f3f4b270412c208c284a0d0587ec8833c16b918ac8ffe07ffb4cb8a66015da0bdd0e2152c2cd159465581a691a6c8d2f0653019500ccc068c06a394ccd743205c2060914c0c5b74311d0c2c0c2fa64f0a4e69910fff86aba1ab9194c0658034d033482396585a149c8c5647ffa3189a62e892b052d0472d0ccc8ccf4653032ac0d3406a806af034ee97d410010b5c95da0bdd0e2152c2cd15945b7232ac1a6c8b8305c30330c1a540654057721a381abee62a2a502331730f0c6242e702e7c1684110b6974015c017c40abe23870fff459b14bcd72802d5a18c48c8f42e7062482d723159188e8c4a45cf0185a228c311d18948b9e057b8e58c5b74239d1ffe85ac457da1a691a6c8ae306530195032c4866a0e6fcd848473a293918ac8fff434e234ed194c0cab034d01aa01ab405ac45a182d0811ee8c62451703048a0cc311e11ce8fff681a82cd8a004a8544655833581a6e06b002d62a218861484f03ffb404a199e8cd24655819601a7628546824a1ab9d0cc15e8a4f407d8a55d0fff4569d296852723ffda5088ad3294b346291254092b08e5a1999199e8ca60655819800d240d3b097089a604d7252016373040085af2489d8864130aa52411cb1cb6a576934c416b90ccc8ccf4653032ac1a240caa069d857cc4d30b64e149e8ffe04e387ca82710a4f83e322c782a082c700527a24cca2f05160a4b30abe24e48813858585410149e893328bc1376ca2c007d803eb525985272293d1ffe87e852dc3376519460ada052f014c023968f9343332333d194c0cab069381a4825c20b122704b3b74179c1dfa0a613b7a1eac0faf03ea03eac149c8a4f47ffa53e9138e508f080c945e90c9c5208291394921162d491a0e440e7ba3d904006921147b11025483a080088e7452723ffd101e0432021a0201810160e47456982cd80a8446df42b2229781a36868e6912a32980ca80972034e032dc1a26085e134c0ab787170399a8f64100111ce85ae47ffb4838a3d88432021a038cd1c8e8bbe056982cd80a8405644347234790ca80cab0689941259fd885d20ab104004473a1128112e08ef29008e7e8200a15b01124d17628a6021e8907c11ca149c8c5647ffa2b4c166c0542115c22ba914bc0d27434a232980ca80698034e034d81aa4269805ab2189119142d1a149c8c5647ffb46cd12560a5e08e5a1999199e8cd24653032ac0cb00660069381aa00d240d3b035704b84a38607b6076502c4ca3a0a8546824a5eae7f6416b91ffe8ef368cb34511182e26b942b60311d173c0f8b45b722cd9cb1c3ffd162c51bc0767816b918aca6987213040042d723ffd0a780a7a040501018238c8b5272990ecf07b9029391ffed1a145059468c1626503007c5a15b0a298089268af021f8a26e3caa1ffe8b16a24f0a4e68c9a14100a040ef6533e14600098489834791a233a84843bcd1e54a67ca301518d0779a99f0a300516f28a78f2a87ffa2c58a3103bda1ffe8ad3a2ff5144533e02b480ad8516f28a794600a2fe3caea2ac7e1e1ffe8b36103705ee84d30e5829c823eca9bb23eca0d80927e7bdd0d664a6fa359c08cc08ca03600363a832464259bd2950804a7835990d6894df46b3835a808cc08ca036001af84f7e887b58a70e1e499591a78473211c9115c045802333fc287ffa2cd9cb04e809c574359929be8d670233023281b1c11ad11cd50f003ec14528a7d4363944521b22a24c206b1ca4944dca28851390ef50a4f45af2285c2a084ddb0b23099f04ce499094601248b84c1cb0c96f9e3bda149c8ffe07ffa2c4c182e285446558333c1a160d220699834dc1ab4512703c22137a87942efa836c239d149c8a4f462b23ffd15b4508f5ca48299c142e0508287d03c291e7c877a45138137812840b13060b8a15119560ccf0337019d819e40d0b0699834dc1ab4476d63b70ff054a3a0a3e03c62261c11ee8c6244c72240c18ee0436124c1d449c8b2686c20d486fc46ff2359c1ae406c048db476d42b53fc187ffb434915a40ad303ec1435d1ffe8b13060b82cd850a88cab0667833580cdc0d0b069b835680b5888e7452723c2da0180a27242c4ddd8a7d21f19149ed07c450b8ef6a8451433286043ffd162c206e134c508b87ffa2c4c182e0b36103705ee8188e8b5b434d234d9194c0654a10f0a4e47ffb42382a084ddb285623c490f008a2705898305c166c17ba062522d6d0bb40d374c84a32ac0940af16149c85ae47ffb426016260c17059b081b82f740c47462522d6d4d300b9e069ba1e1116dc8cab0513825295e2c3ff8a11e0efe47a32e808119c190944c1a537cfc042b6a83e4293d142e05080eed17ba4c2d0fff4589d014a6ec87e886ab8357e814436390d908d67035b01bf01c3c0706083504064833c293d12663949a0e50a4f47ffa24cc15b439492839016183ee4539c9bb6106a26790adaa0d74dd91cc53915223c47ad8527a95f412661a1f2825991b87ffa2cde82dc100508e88a4f4499823991124841a0487a7bfa6ec8fd78200216b91ffe8686069381a681abc388a42d6218f915ee05744575a10600b880ac2151f4de620d50ada1f1d0d3b9fed0d5746ad23298195606a8069dcff5820023ffd71928b37031f22bad0ae885ee020a0a8f82d723159185e061639d90fff459b0304a80143ff8a0261f2a1ffe97dca03308e747ffa2ce8466296020a8c15d21376a156149c85ae462b23ffd74220618061702db918c48b3a05153a1da80c1362d1ffc4fe90e5950160f8d0e2f0733cd8b872501d026c5c2cda805d37643e645ee8509a9616431221a69237ce86656f0293a1ffe8b5b434d234dd194c0cab034e0354c3ffae58218accff4063123ffd0c2c0b4202d621a691a6e8ca6065581a701aa61ffd0c490d5746ad23298195606a8069d93fb13ffa9a0e0b5c8d3b1c82a854a6ec8730852723ffd18844f2927b413f1c9fbc8e2f0715a125a6ecc29391ffe876826eca125814bc053003ac01c580e64075a075303a681d460eae07538398c847211cb43aa33b740e9cac268973040145af223589f3ccfa01444238c81cd40817040d016e816f44da0023a2315d9e544f5d27d4139350d6c06bc06c1838180e0c105f04492300d17d6887f463f0243e272d392818a6cf5a062ba1c180e200c024f6d8c038200b3d7c5af429391ffe876826eca12501254092b052f014c09da688e767c413e1d11260714039a039cc0e780e8703a301d289f041cfa9dcc391a0f8c8740072503d581d9f3e069dba23de11ce85ae462b33dc89ee68604031703e1811eea15e033323e8d9c128ca61a4f0f729ed50fff47bf13bb942bc066647cfa329815a7157e9dba07d4239707682793b3d889daa857a26fece418200a2d7951108a7e053fc3dda7a013d5920be86b606eb8376c15562aee9e9c8d6706bb01b001b1c08924473222bc43fc315d0dd40aab055da376d0ddc86b606b781c181c360c024601a314d0c913cea0a9038cb61eea1bb115568d670dd50c5743790387815bc0c7643080320c1904062a43862b2391ad43e9f06f50fa65115e2bca9be539f215a44f1d9e450a4e47ffb3765092c42395a430a4e47ffa1da09bb284961d5708d6276502b68149c876826eca298c14bc05302769b3b540f8c8e4a02d7231591ffeceff4603018100c5c0c5e07490472d0ad8066647d1a3298166c05420693857487b901d0011ce8c5647ffb3bac9ddc0f5608e5a2cac0b2c076a05ab21a69418c8ca603294478862b2317c0c60472e199e8cab065503b3c88f097da10c60e2a038c01c781c840728072b03978239686664667a3298195606720689032a81a7738e61ffeac65591f4ecf276621005103f38da0802882222620736877b23dce5214100516bc8fff42bd02b7c9bfa4e414411812681276049e049f838bc1c640e6703b101d901dae076e03b90205c0b740b7a273e03b2d16244ea7674093aa988f0c83152fb8caaa41c229390a60981a08e88a4f462ba3ae9098086d446d5236ad0dac8d6706b501ad81ade06ca0703838781c240d8306e581c181c36114b03152314d29e00614461b0190018fc0a7645ff217e909b005240481211d1730c890f088d0a4e4503028081d7cc17b0ec10a4f462ba2b6812664e5e02af339a80a9ccdbd27250300d18a68be702b3030d811248c7648c206c0823a237391b9e8dd246b3835a81ade0e1e06c10363c0e180d8a9ca104744376237691bb686ee46b3835a80d6c0d6f070f01b101b060d92070d853c01124cddc11cd06e806ed815382af438691c3686b606b78360c0e0c06ee04492fa48601c29391ffecdd9424a0125814bc0530271c0eaba7088fff858f8392e71ad128438d4100516bcce00453b829f814fe0a820390039dc1d8e07bc07bf03e180818081b05b9816f09be886664667a32981956067206890349c19540692069d84b849c1ece1442f302b6a6c643ffd1edc8b12223c11fd9078c3bc9179c4e07670483db915b536421ffe8b129c0907b84c9f015b26e743ffd44008b3602a144e89cf68b1d99bb6b16a08028a4e47ffa104010444dd9424b01cc9163ef7520f4c07bc23974dd508a80e2651c2e870e46b3835c80d940d939bad0a4f427004bbc4c1c1bf11bf68dfe46b381ad81ae406c006cb81ae1d89c952847bc243c45d41bf12656464e149e8ca307b9cd898a8384748527a29a80a6c114b564701b312a34e2669b7a0c03460122f9c9b702e0c46b381b001b0e0d8e036a0385c258a08e64261218a913bc22ea0e0ca70d435b0232a227c54c87ffc293d5c2a8be706130b8311ace0d9f036a01b800dc806f403840385c09580c535c4ca130118760e1f46b503698097089ae1e2b8a768527a315d14d4053608a5ab2380d9486cc4629a18a91ace0d7207050388818069e56180527ad61e92376d0d6c417e0b250f765abe44788f3d07d62413215580bcc0faa9afd2cfa11ef0d66435c2359c1ae40dfe5a3d0a4f45af2315d9a4a86020605818180c70072e072f83a4c1d2c0ee307b301f081f8607e605b9018c89a680ada269d83ad97e584d4606272313d0b1c0500029c0143014240a1607dba1e010f488f364461822989aa888db4f92138385272e964257c3b4d426f026ec1e24879066a4031391c3486b620e7058e26680fb7870ba1c311c348d6706b501ad81acc06ca03810360c0e0d349a149e8a1a02c9056491c2e8d67036543558585831391c2e870c470d2359c1ad406b606b301b280e040d83038302b687e58eb6292e00740072501f501eac0ecf2632928f51ffecd1a42c40fa7823a2293d18ac8c5747ff03ffd99d285100511838f80e740f4e07af83d9c0f58ad3126680271c15b40eef428612fac2b021fbe0fdbae229198c8cc74332232980ca80cab03330355c0d280d5f0691015a9166c41bd263723c191684286b46312303c18360f2644a7191187d782b681f564ce407414cba8527a2d791c8407265f990b4c499a0071a42860a4090d808d8346c3299e91ace06b606b901bf01b560e0f24630a4e4505056043f7c1fb75c4523319198e86644653019501956065a065f019980d380d5703350337c0d280d5f06914c8b87b9029399964850005050281c236443131ded0a4f4ac08b8581f4e9fbe0fdbae229198c8cc74332232980ca80cab032d032f80ccc0cda034e0355c0cd40cdf034a0357c1a444c8b08d903bd90a181dd80eea84901937e0d670365061cc9490843625ae2110252ac3ff80ad484004473a29390b5c8c5647ffa2cd8837a4c6e5435a2d0c168408f74631228b85a0c0c1b168382db9102684a60461025881544198d4425226ec441c3ffd5a6205ac434d234dd194c0cab032901999d07411d1149c8c5747ffb291115a44a3d446b12e150a200a23071f01ce81e9c0f5f07b381eb10b104c320777a28280854042c09c1a1949194e8caa46530195019560cc6066981a401a4e069a065f8336c199e0d5a095f03ffd987205ac459b271887ff03ffd16860b4b1064015a996e840ee08008a4f47ffa25c80a1809c60eea92fac97d08b4e05a182d0816964c1c4653032d81a4e4b8f42100235c0af84b7510bf04004473a293918ac86520333033dc0d000d57047ba318911440a2e2602a108011864b7a4409b0c991a548827065583359d4a410011ffc08db4663a1991199486540655832b80cd4069406af834881974090b42b52209c1586286b442fa2ba918360842057b90c9909c827ca149c8a030503c3268200229391ffecbb325e912e3d194c0d5725c1a4af80b588d374655819700cc808db420a0229810bec326442101479f1bc100111ce8fff42100230c117e08d7219332ef9194c065203330355c102688f7495f0209c0b58ba944cad8d3682002239d1ffe8cb6066981a6810be85ac441384af975284b56080088e7452723ffd166c059c24bcb2e71084008c3045f8235c864c903b447ba289c105406664667a329819560cfb033e17f8820023ff8971e8ca603290199819b40d5725a8220fc102684141d8808db8200a331894b288db441f02278114c0412479322549c50c392c1d052dbe11ce8fff43330355c11ee92be0451016b1296c236e08008420046b815f01026882b15d54b5c445102b0c11b6857c15d50a4f456f8e34096ba8500028602848142c0f7207d3a1e59114c0ef649c1a1949194c0cc616a288dba5a70fa78473a293918ac8fff495f12d400b588b4305a1023dd18c488a2743908e765250fff82002239d149c8a4f462b23ffd138e394707b903e691f560faf059b12b0095e08b4e05a182d0896268ca60329019980d180d5709c1823dd157c0c62477b228b83baa1dd824df849011e168d6724e7221c817be06ca070f0335919ae866c4c39832ac195c065824df019c019e60d1f06b103c691594ad062429026e810569c3a11ce8a4e462b2331819a60d2706af12bf01dec8a0a09c1a32a919560ccf06ad023dd18c488a205170236d1216857c05618aea8eea87760937e12404785a359c939c259b642901e593f64430f4ceb0a4e47ffb2b69194c069a02d62295814b60a5f053104af928d606ac49c1819501dec8cdb0eea87760937e0f0b4eeb4a6d8473a3ffd0ca4066606ab84e0c257c0ef642d6277543bb00d3664df849010ca80f0b46b3819a8939c06ca070f023dd30e608bf24df1273478d4100111ce8a4e47ffa20fc95104a9a255102209117e091a2555232980ca40d5709c184af81dec85ac4eea929dd140f0c4a149c8fff434d016b114b60a5f0a3584e0e52cc3ffd197c8cbf4653019500d3406ac095f05ac82002293918ac8fff45a182d084190a0b0465f232fd194c065406698329c0d5808134631228b9683c1001149c8fff4531014b00a5c4a7702d622d0c4190a0b0465f232fd194c065406698329e34bc10010d348d374653032ac0ca40cbe03320204d92f6220a080088e745272295814b612be4a358355d0d5c8ca6032c0331819a60cd2047ba2288720888db441381080409c1001196c0cc624bd085f8224236091b068d86533d235a80d6c0d720368036ac1c1eae920b3818a846810892573ba99e93f650c3e1ee40faf94810a4f44e344c7a4de2158094724a3b64cf87529f0b0eab9685040087ffa235815be38d0059b046c815b40a4f47d58b57c74261383077b214301eae0e82940d04004473a29391ffeca071c452e2150d348d366501832ac194c065406978199819d6066a033c0357c130e49ce24c4823dd10268b43045f820fc1086259842bf2294839be88db4571a737a4f10a4e872583e9d93e03bda080088e747ffa1a691a6c8ca6032a019980d18066a034702af8939c49c9047ba204d168608bf041fc9cd8527277543bb0124046b381b281c3c187324df126fc1e348f0b64f08e22914bf26ea080088e747ffa1a691a6c8ca6032a019980d18066a034702af8938e49c90409a1080939c08f745a1c9cd843939048473a293911ee8a3f4b3104004413c96d820021100107e04484409a99e9104e082b8ec7474e25e110c14972c75a856d03d5e4cec1001149c8fff464d0326c14ac0a5b095f2355d0d588ca6032a01a6819b649a742d30966d4b5288a25b17040047ffa2d5d25e888bf048f2236d107eb48a149e8a1a867711b20527b2644932c2887038b01cca12d43ffd11ac058a223b9262e4c7c3958924e3e7e3b981383038d0e51c3bd51ce41d0525f6080088e745272209c0828082a1c82023dd117e08db42970295c4c74e4587cd4153855d422fc0828236e149e8e3e039d03bbd0f548f06428602b583baae3220af4058e07abc96c841585648527b215512e409c7076783dc8149ebe154280014e014240a1a050b01d024aec2b68842d23c01eac492224ab21ca01d0e49230f9d493f45691254110c607141c8b0e47a4a722b7e47243ffd1f460f9f073f81c901d548f2b64a20eb4916a6a33e149c89bb026f01e31210a3c2a1ffec926249b83e8c1f3e0eaa4795a1629c1342b5840323e6e1c788686c925e8e5e03a53916a495a39580e2cb8261c7538e164938e51d704c39be0e8ce45a10c607140723a2b59c8b415800fa80e4a07d781e591f560e4b052723ffd921a8ad2074103aad0b143a59170b0eb45137604de078d24214785c2b68149c8fff6478a295814b60a62095f308d83e6a946b0e8f0355d0d588d5b42c50e36c194c0654065703a89909c8cf6067707791210a09860f708e9fa4288eab8725122d091d448e403e703d4e4745238991c61c9291c80fa307cf92344795c2b5a46f42b5a46fc2b6884da8e7f500c9306862ba80642618855e437e2d7f115240d670631830d80e100e17030a0c4e8473a3ffd1d548f3e421604e0d0b1408a60329232a9194c0cab065d8331819a60cef067d81a10199e067606ad0236d257c484c045f021d8752823de1f348e82728f08e747ffa1580912a8f5603cb23cfd0fa80faf0755a4e0d0ca48caa432b21628166c08a60653032ac195c0cc606698349c199e0d26046da4b84117c0aea447ba2b0dd4a521c491240fab90d708e7462b23ffd0a1c0a1e050f81ec81d46879243ce24e0d15b406524653a32980ca8058a059b022988c828cfb068102a0c09d489d242af2303c12e606ee44f7a35bc18540e1b189d0eae49c1a1949194c14c8034d203d82d7231591ffec85c4603018100eb4879a49c1a19490b140b360453032981a4e2bae1ffe8eab49c1a16296afc21c808a8242e7c2c1c5a149e8ef642863e15860da7379d338796898624005c714293990723a7a149c84de052723159144e476d44a111db813ae8a3e04c3831890c7882ca147c318a08cc104a1ab51b2e1ffe8ad20569a70f826f42ae8527281ad0fa8285e5037029883ff6e5b688f086524655232981956069a066783568407aa2e61f34a4948c130adf03ec48208527a2f380a18222b189f477042ed02f3817842c5a437e237ed1bfc8d67035b035c80d800d8e07050365c0d700f560527a16b918ac8fff63f6a2dac0b6c0c0603020396c1cbc0e9203a503d9c0fc40f96477fa2c488ff0c47843292271c6b5117861ffec7f4456902b4d33651fc4149e89c78fdd05421100246d055bcd6a07d1c3ea8080088e747ffb1f711126044a044b823cc1c540e720745039ed16244505073f246c9ad4439281f560a4e47ffb1e7509b80a6223e1a1ca01d0e0f5b07c7a1df1162404de04dd861cc8df68786478da2b4815a647c215300b0aa30451ef03e342fa80ad8087e03002223d17e699121ffe8b1207b903ffd1decc7ae4767911e188ee8ad205698392c1eae0e8273e50ecf07ffb1e8040d6266c223b88a3870e6869c469da32981956069a0667a16587ffa2b4c0a851c221dec8fff568b81f50149ec78c4537828680f8c8f72157683ffd8ef08e9a622122b4815a7185a0f8c91b207b903b3c080284744527b1de1085c0e4b07ab91df50898089a134f873287ffb1de188f0c477456939f382002a17840d64608223b88a3871664461717d0a4f44e3c76b89c58a4e8527228192965188d16160faa8ec50d830383022491806843605ed0acba3a487c683652365d1ace06b6036a035ac1bf64bc20802922742612b11512cc0dfb420921ad8106c095203880c97d86641b511b568d67035b01bf097dc3ffd8e6e8ad20569c61586f7237bd0df08df246b3835a80d6c0d6f037e01b400e0c06d68c172902537e072487ab83a0a39a4b7802004392c8ddc0e4a07d591bec1ee40740238a11c951dc4075c43b331c988884892e440eb0a28e0c4710638fb11e1085c471d88ef4442238da3d4d440e3a8e149ca2975035813785bc60f0a50af0e9e82a103b3c8e0c470c0777111dc88f244428e014709623c23d5a23bc3d58451c206e3ff905ae462b230180c080c5e22f8462a8527a3bb80e9cc33f0499c44d83a101da81eec0fc2101ea1df10d348d374653032ac0ca4069c034546208527a14308cfc87d407d781d001f560f568dcb0414115704004473b1b5108640434161a23ffd166c054202b22346d0d1c8ca6032a0355c1a6c12be3427447711470b0cc1ffec696633fa2cd80a84206e8d9512be710b0f7202002239d0b5c8c5647ffae3051d9e46a24653019980d18069606ab82af8257c20725c42a57a11a6c8cab032a034a80d1c056444138204d153e042002ac22e0c16dc8b9e02c022d0816860c62447ba18f009042bba08008a4e47ffa334c0d34388a45aba326c14b644df6275259b9683881382d731a0c1f348542103702ac9156e8b9f07678e57516dc92be45c18355d1ab68ca606570346c1a34b40a080085ae429e029e85594b0cc7cd4100111cec6262319918a51c94467342250225c11e40e8a8a0f0eab442d021588cda8f4b07bdc5338200319948ccc081363338e1d223bcb0cc7cfcb0cc3b341001149c8a4f42d723ffd16940560059b015085d8eb0b51907a28980a6c0a66191d0cc68098486d646b7837c8164e857a23208204d126c093a076103b680ebc8a0704531141513a492e15d888cfb8329232a90cac8ca60655832b81a360d27034d0333c1ab40d260a7611569039416b918ac8b6b02db030180c080c5e072d83a488bd01d6a1d56874007253896872701d081f85188a0fa9187a1d5cad6871452034223c387387ffb181915a42d1703e323ffd15a60faa8c2b042e4cd90a4f6307228681eae0e4b07410b3f87cd5182512e40f574e1f1f87147d8c039617099b01ddee7c6149e85ae462b23ffd8ba28b6b02db030180c080c5e072d839781d24074a07b381f881f2c8b1222f401d69143444c7077fb17a84598c47843292881e2f0c293914c4887e0800c5de442d021581026ac33032923e8d194c0d2744010a4e561983e8d4400a2124693a1a5114be0ca6032a019480ccc0cc72aed04004473a293d1ffec4fe446b016288af6459422da210201024089302250225c11e40e720745039ed8a0a0e7e62dd214322c3c29391cd6842e1154213788b5a39ba8b2c45ae438a01d180e7cc5a288850e4a8b59056c5bc545a342d7231590b68063007af83e491df6842e6f6345105616911dc8b3807b60779a3b289c1c100110b40856021701d700ef0204e149e850c8b0b04004200a11d1081c0863047f838a80e30071e0721039581c8cc57274bd45854449c50f8200315c50e280734073981cf00e8c073e623b8b782221410011c9e0e86076b03d681eee07de03e42e29188eeb782080085ae47ffb143c8ab885b405b50394c1ebe0f925c552216810ac08135619819491f3e8ca6059b015081a3653b21c940f568aaf12e103c9222985754100167f4447722a7a3b0c1e9c0f5256f038a4820022939149ec5106292a216810ac45330409ab0cc5d8eb0b51907a14d814cc323a198d01d793220334e0c7c82298140e11a91d448236d1da488c31d7f04004527a16b90a7c2c331763a3dbd616a45055907a22980a6c0a66191d0f2785272293d58662ec7585a8c83d0a6c0a66191d0cc681e54991019a7063e4114c0a0708d48ea2411b68f8e4461879e9c5107c682002239d089408970479039c81d140e7b62828b0cc73f43ffd166c0542115c22ba9257c91be1a4f07400527b13e914343aae89f1120a89da293e08e88a4f462ba3ea8899085100511038f80e740752449984f8414ec937089c72d070421881385752303c113c062a5cf788e686d583868244ec48309850a4e42d723ff81ffe8c9b095f2355d1ab68ca60657034481a36069a06a3034680ab08b57568122af84b368b8305f1221c82b25131225cce5f4244ec4900985073249a6ae5f41b1c8d934913a13091ace0d72037e01c3a241c293d18aec4a1038b0b7dc5d8eb0b51907a14d814cc323a198d06440669c04c24c7c853040c548dab432001ad818ec870608890bfe8200a11d1149eb97d0913a13098920886a0435824cc088c86c046c1a359c0d6c06fc070d44838200ae5fc89068e1743872359c1ae40d6603650364c229608e6621a8472961b8b5ea235b11d41c940f7207ab01f191f564477076783bd94e5810021954a06c70ef0a4f47ffa2c480b0c2d2147a901cf81c8c07c816428f8e87ffb118d16242d2147a901cf81c8c07c882ad0faa07b9445f9c42a933dc4ac39281eac4456472b01d181ebe0f9243ac2881da67c3a081d568a4f4499911383e3431895a0c2dba0d9011ca1d9e0e4b07ab9112471623e9e1c960a4e510383bd91f34a1f945312c3187ffa2c5dc5841558887510e6149e8ffe04e38138877f42b68a7d43ec92796442f29f50a926f61084f246704c244c1a254dbd841bb14452376e08028a4e4527a2d7918ae8ca321f7224ec093c093f076301db01dbc0ee602dd03ae9138c050c026021b511b548dab436b2359c1ad406b606b7836f81c3c06de038101c181c360c03460130ff917ce0c7643240192818a689fa0585816380b2407604769a3a6d14070746149c8c57476722fad19060c7e0315213c01616058e02c903af91da68e9b45038b4c61b441005149e8b5e61ca2390c1cf40f4f07bd03dfc1f0e040c040d82dcc0b780ef244e3014321e94315d0ab886ec46eda1bb91ace06b606b7838780e0c0e1b3cb527ad4376237691bb686ee46ef2359c1ad406b606b7835c81b1606ca0369036f80e140e1e036201b400dbc0dcb0383036481c360dae06012489d098484ac61d821648229608e644ef1592862bb0e8c18ec86480325050d518a68c4f42c70276813b609fb4a5908d3823a2293d18ae8c630519830884d3c862a42c7016400c4084fa04fb89a8d3f3429da149e8b5e462bb0d9517ae05ec0639031cc1cae0e8e02dc01df90bfc89c60286038291c1687064707a359c1ad406b606b9035980d9406d006d58376c1b0c04c24fca01f4186e08592075930d9a1b6410051576855e4f3426868585816385c2c07da4fdf056060dece2a05274293d16bc8c5761aa2302c0c0c0c6f031c0397c1d2c0b72031901e01138c050c1d71a69e88a5bbc8823a30ccc867e434f4240433a8527a271c86780a4f61a0b0d0d0e880eaf42c9024cc27c21e423d411e6342c90eab877d0a2203a74293d1434050c0e9d075242c94154823a2293d11fe0716438d21648138c798e149c88d6216021400140e0a03218003a081c960a4f44e383bd986268474462ba144014440a23079323ce916bc9dd50b2707ec824808c0346b3836f828c805c045c901728c88c77540f2c9fb20601a300918ae9dd81c57249010dac8d6706b78381c1c3c0e1b1a94831d96d300c7e4d3d0a4f462ba18e81ca407440633031ac1df48f2f47a12271885de858e061d87b3c18a6938e1c3704014527a2d7971401dd50954a59383f6406d446d5236ad1b5ca67246012359c1ad406b606b901ba81c0e070206c183778859405c045f5a30e80bac096a055d22a4c0acc041244472224910960a6a13fd04014527a2d7916de0b93055d22aad0bf4885204272d4687d50293d856a0f57215b0271c856e0ef661598a4f82c741c78585c2b287ffa162a157c1430f31c293d7c2a850c2aff42ab149f097220dd03d5e1554271df36d0a9d29f4bac5149f0fb24527b09350a000a16050910948853c427b84c908e7452723159761e39da12972e6dd1d448cab05138250828620ccf033b033c81a160d5a1e282261c0a64898e451f0147818c488f7431e0120813ae8cfb433f232980ca80652034e033994c4429391ffc0556212c83acd1d360732038b03a9c1d6c0eb21cdba3a890bcd098216bc8ada1d68076c0746cbacb0601a300917c6ed3e1ffc07ca4795309083aa4289c128438ef211b0ee3015b439471d550ffe212b1094c799c2939144e4236769b42420f2d0ffe03f023abd1e5ebb0f84850faa074110748846894fa47ffb0910847e858a1d650fff42c50eb685272289c846cec36846a4238163281f191ffe858a0753be1587ffa162874dc2509dd3c1799690c293d1ffc42220759a3a6c0e2c0ea7075b03ac8844885e603aa2a1781d5489c702b62495a0e80f8554524293914143b0f210e2295814b6562616bc8c5747ff0ec2c1c9641f545bd816f817ae05ec07e5a16e01e64bb0742f302b68080285fe47052382d0e0c8e0f46b3835a80d6c0d7206b301b281b9e0ddb070d0361874403f350c3987e501124855e441b854e8a7d22d7918aec1e645bf02dfc1816060605b9018c81f2ebf2c031422b680bcceb8e731c07c660e30179883be0ebe03ca1ffea0ee81da0fff41005149e8b5e453f029fc0f74855c44e38e9110ddc8c22515f0b0b839d2d31838d0a4e45050eab852723aad14143b0f03e3216385c2c0fa747ff07fd43f7c388a4fdba199119560d2202b523ffd166c399a0b59040145af23ff811ac3e052009105c51276049e049f838c81cd40ec603b603b780ee08ee6040b83af90ee8c00b201e03b2d83388b0b058f8a1781da68ece42b6402a85273007114be0a0203b0306010bb40a4f6010824cc138e0ed349d60233809fc8dbe46b38361c1b1c0dbb03720385c11c4c0630314222b809dc25c74a9d0fff60bd83b4d0b0c402271650a4f5f1ca29980a687fce149e893304e38fa447d4a3ec27db90a4f45af2315d1ffc0fb260aca2df818de0638072f83a581fa68ca320b0a16480bccf8961f2eac65142f0fcb00fa4856c12ed900a5cf4c53e9149e8ca3829b0b0b1632acfc823a2315d0a200a22071f01ce80f60f5aa82768ad2056d03ffd827c414520a1b04f07a943ffd82781f221ffec140609e0f93a01b88259f6f43ffd1edc8b12412d40cc08d9096e0826cc03c80bd403c208a22c2c163e412f2096b025c3e443d4980561eb2080284744527b00a1178e2c5a437e237ed1bfc893306b381ad81ae406c006c70367c1b760d97035c1021480de1f9404492112176a2a382149ec0e02088024ce081c11d1149c8c5742cc02cc80f90c01c450103d09820a85da81354025099a4027a07d100dc3db84027078ba1cf81c8c16460d0f90c185e38b1690df88dfa46fda37f91ace0d6a035b035c80d800d8e06cf836ec0d8c0d97035c1021480de2c9e2045a112108e4bb54044382218235411d1149c8a4f462ba144014440a2307a9224cc80388a76450101b911e748d6706df01bf058c82c5a09994027823a2293d18ae8fff4268102d10a200a22071f01ce81e9e07b0205b03d49126609c7053b21b911ace06fc162d02c4a013c17980b24f5a64b70047445af2315d80a685da02f302f08178e405e02e021bf11bf68dfe46b381ad81ae406c006c70367c1b760d97035c1023d0b3007c8604a22c2c163e285e12ed900a47d9c293980388a5f0501100849d7501bc80fc408508a581005149e89c70239211211096437e080284744527a21a810d63f320499888f8200a11d1149e8b0b058f824cc138e28fe0527a271c6b503ede542f0976c80523e6e080284744527a11301134089b040b039bd12ae093304f1a1898471422cc184c08e24314227d84f1c3db9149c8fff4589100b550bc25db058f8e2cc80388a574343040145272293d16bc8fff6018900f514fc0a7f07218206c126609c7201f03db980388b12052f8295c50bc25db4343285a0ab9403b42ab3ede87ffb00a1806e8b120f910fff45890293d0e7c0e4604e3ad03858581648163e402847b721ee950bc25db1c59b8b29f6f2888d50bc976e187608ce11548b07942f401d87ffa2c3850bc3895456925db9ced094b919560ccf033b033c81a160d3706ad01ac2008c4ec4527d001d801614fa4527a328c1f14fede149e8ffe03b82328c3ba43ff81ffebfb45fffa1dc11624285e145cbfbc823a2293d18ae8ffe1ff70ffad0a200a2207a781ec01ec687b407b5ab169138e09330d0806fc87ff03de87f6e1f8208028ffe07ffaff8110440e8e03a421d317ba88b0e1d8c388587ff0ff701e6687947f6f0f7307ff0ff617f6e3f4e080284744527a3ff87f8c886a04358395c1cb48e625f990b169126606fc46b381b00111eac6551730ffe1fe1afedc7e5cfeeca7d423293dfc239d18ac8fff56a20f72c5ad495cd079c293d12660fb25f0a2c5a87ffa2c48763083ce1f648ffe1f718feb41e668ebe03ca3f5c87ff03ffd7f4e876c07bd0f5b83f04239d149c8a4f45af231591ffc0fff5fc1228e814d405325fb2028ac0a2c08f74631216887ece0ffe07ffafe207f20bf8c0ee10ffe1fc683969f96c3ffd1624285e1cc7095cc5ad4100508e884100411011301134fde20802847449128fddd082008220226022681d1c0e961f1688e28473a11d1149c8b5e47ff03ffd7e763f29447d824587d4a08f74515814c97ec83f5f45bf02dfc7adc3f4e16bc8ffe07ffa2dec0b7cfc3e1ffc3f561fadbf2d9632bd6d87ffa2c480b38285e1d470b5b8200a293916bc8c5647ff03ffd093c093e049f81dc17d8407605631028f8130e0ebb46312e93d3a42059e06b383b391c140e1702b6018a97444300e149e8ffe1f960fcc87e6a38bf7e5f0a4f47ff0271c7e5c293d1ffc09c71cb50ffe08d903e09e804293d1ffc09c71fa704744527a2d7918aebf1d46058397c2b248e1756472359c1464989208028b5e5f8a224ec127e0e32076f020687d4afb7216bc8ffe07ffafc3916f63d6e1f9704014527a3ff81ffebef2053b228cc14643f03440f8f5b872d4100508e8890243652365d0d988d67035b035c81c2e0dfb0711018a93c6c84ec04ed8206df6e43ff81ffe86e446e5a359c0d6c0e1e070d053c07c688f8243dd216187164a85e751d0ffe07ffa3b181e9e3d6e1ec714fa43b43e8d8527a315d7d8c86ca46cb21b311ace0d6a06b9036380dc80e1703630388814ec8c534315253c018ec84ee061b811a8471411d1149e890245193eb88527a11907d728dbe46b3836380dc80e171f5088e2823204fc823a2315d120488ae04efa36ed0dbc8d6706b50362c1c3c0d8f0386053c011c48c534315211a9184450ea149e8a3306110b238ac9429d909dc18aa08e8892304910112108e493d21b070474448121b291ace0d760360021fc449415982af4293d14cc25c744572734823a2293d7cde8e43073d03d3c1ef40f8a43ca23db9143405e602c9024cc138e0ada13d6a1bb11bb686ee46b381ad81ade06ca06c183648089088e642392124084f4f9a87d942b5900c4293914ac0a5b719b0a4f450d0328c7c948e5203a203ef81f8c0f2f43e4217980b243e4b04998271c15b41e42031527a810c2406fc46b381b001b9c06ec0705022490abc8c034855015982a7422cd45bc11d17c8688ff072b8397c1c8c85e67c2d0474462baf8e10a200a22039d01ec00f680f5242f33d6b861dbc959f1907c6867b81a0009c827ba0df80e1e3c6d05e602c90f8987c2c8e967c4b0d8e46c9a359c1ae406fc070f01c38f1b42b69db3c100508e88b5e462ba302c1e6c9592470ba1c391ace0d7206b301b281b26114b7c130ada778f0ada3ffd0401423a21bf11bf68dfe46b381ad81ae40d8e06cb81ae008e488e6445701160921c2939139c0a060513825087b5085da0ea4a25f919560672467527479199e06760679032980cb00a56032901a701a2e3de929f506c046c1a359c0d6c0d6659fb0fff5ee521da07b9a8ad20569896e04af48faa07ab846c816160b0e07d92293d14340ca305e10392c1ee63dce4200a11d1149e844c044d03a59e01c91ec7cd43ffd1624e1ce191c8cc27b8e877442f30ecb8527aed5c0f900f9707c983d481edc073e03e62391858b48ca3037e237ed1ace06b603600365c22963dab4268026fc130e098e421b0224915a42d0372e308e745272e6d078bc11d1149e8c5747ff0f609165e0b33072901d100ed80f7a03f021f9119460a1a1ec18e3bc774e07c842c902b68126609c70f210ef090c548672467327479181e0ca6032a0f2d90ccc0ceb06ab819e1517cf5bc7ffc11d1149e8c5747ff03ffd7ac485100511038f80e740ec607a781ec01ec687b407b5a328c14343d6c5ced02c4876308cba1ea48592056d0293d126609c70f21029d93d4094bb0dc90a4f47ff0f3ec1fa60e5a03a401dc01f040fcb03f5228687a3607ca5c778ee9c0b243d301e9d824cc329e1e420f208314d0c54ba890f19279151e8c8d6706eda50c477180d66036501ad81e3e8fa246c1826f8fca42b48149e8ffe07ffa24cc15ae38b107d12ef091f6c85865bbd0a4f47ff03ffd0a742626470f21c411c44994f46b381ad81ae40ad206c7035ac0d9814d507db2161877849439710b0a4f47ff03ffd73b4252e46558333c1a6e0d5a04998f40114e62626470f21c411c449a1f46b381ad81ae40ad206c7035ac0d982c9e07db22c396a243ffd16241a131c5b22b4929842d791ffebce945bd816f81cae07e85e76294b9195625b84667834dc1ab40b1251730f93456d01649db3c1005149e8b5e5e438f069127e081a05bd01dd119460a1a1e580e3bc774e0ecb42c902b6812663cc603b02f2d9181e1592470ba386d0e1c8d6706b7835c80dd406ee06c982aed08e488ce155708e745272315977848672467327479194c0654028f028f80ccc0d57033f023dd4a3e318a578a944406558604012fcbbb8333f0a4e4527a3ffd73b4252e46558333c0cec0cf20685834dc1ab409c71e28214c917b40a3a1e4a2e6390ad80b0b058703b391da6bc1603b024eb07618b1921ffe8c034705a38391ad40d6f06e101b9816240fff542f095104c122d6a08028a4e4527a2d7914fc0a7f02a002a081f0e0b7307c52328c14343c331e25ae7684a5c8cab033b033c81a1609c70499814c914743c5045ed0300d1c1687064707235a80d6c0d6f06e10378c1bd406fa0709038680dcc0a765e2ba2c2c1646285e126482b383dc4315d0c548640028e21851115e14a80af120b248442261d09a029664a230a4f462bae3bc774e0f6e42c9015710dd88ddb43772359c0d6c0d6f070f01c181c36062a5e1a03c59137e0c034601231f8a6bc50c5de1c2b4878600ada1edd0a4e47ffae7684a5ca0964587032ac161607ba433b033c81a160d5a02b6014c90f70bc16079da233818760c534ab705849def22b4877ee3c121f650a4e462b250c4147cedfe080284744527a328c14343c0042260226878100ada0e7d0a4f47ffa8259161c0b0b0741a24cc73da238a77fcac65412d0a4f5dd382b681c8c397145858271d648c293d16bc8c574605818181cbe0e9607eba328c1434222d470ba1c391ace0d7206b301b281b26114b1df102b687cbc3ffd412c8b0e164f0fb78527a2d7918aebbc54605818181cbe0e9605b9018c81fae8ca31116a1c311c348d6a035b01c080e0c09c7111582fac601c1648f214293d138ea2227728bbaa77573bb30200225dd3020097e4ccfa183877708cab067f0788d5e2c29390cec0cf206858e6782994293918ac86724e8f25111194c0520060d94c99dc807c687ffae7681624ec62149c8a56095f274781aae8d5a46ada604012fc8ca60655832b8333e8cef067d819f019dc153d4f1009ca87ffaee400f8c8b12465d0a4f48d903ec91946a222149c8c564a188edf50ce48ce64e8f232980ca80a3e06758355c0cf0098716bc8c628200229390b5caca344bba604012be199f4409a2e0c087009934677a19e119e48ca6032a032ac19ee0d0a067f055042994293d16bc8c5745eb817b01d1c07e84651828680bfc8e0a43832359c0d6c06ca08a5994c82ed0179873623eca08e88a4f42841704844382218fce417010c38e8a2149e85ae462b23ff8762a860206030301c0c080c0a03b903e1816c40fd25d920ec9c1fac8ca31d9b03ffd1f2c8b171d8c222387ffa15580b1408a6046f2331d0ca8067e068701a5013ac85764575a2518166c2a3e1ffe858c0bfb98e287ffa1768763a85e607eb216302fee18921ffe8f96458b8ec603128b81e1ffe8ad20569a5179d288ec34a7d4293d1384e932194c348e300019921ffe8b17513d11b2761315a518a7180d0eefbabb87ab81f59d82c3ffd75e63e4e149e8b5e462ba3ffd75a48b7e05bf8302c0c0c0c6f072f83a5816e4063207eba328c75e00f97458b8afb0752a874a0aac05e6056d0eb911616180d0eef8e96475760f1256f10eb443e9431391c2e870c470d2359c1ad406b606b301b280e040d8303830300d30e635a802242224974922fae1f54eb1275643ffe0df88dfe46b3835c80d70766a1c3c871046b381ad80dd80dfb74470ca31f653abc5d60a17987d941f191ffe8b1715f60ea55c4d41da1d4bc29390b5c8a2704a1060405136bab004bf2ea34ccfc2cd87522c84a11ce8a4e5676ab2f00a3c08f742280ea6c12ee867246732339d0ce88ca6032a032ac195c0cf7033f0342c1994557e09e804f604e92556046d4392c1d04ea3e15a499b2149c8fff428a249c862b2e9d47ffc3dcdd42ce63933641708578ab99e465586768527a284818a69e270c553a5c1d31a1558728e0c5647ffae99d1f348b3602c5022983328158102d62e96474de237a114c19940ac082cd811bc85ac4663232980ccc2885460d831892c3c8b42727f0fff47cd21628166cc84a1ffe87c6458b8afb04a620fff458bb87587ffae639162ee62e1aae8d5a435723298195606580663032a9462c3ffd0b18e83e18ae86da070f2c558c398224908908401423a210f010f610b10825040145af229f814fe0a8207b722b680ab886ec46eda359c0d6c2e0c03830c02856d076c01804ba2b1d17238791ace06ec74470c57463b230d9d1441bf11ace06c0728714ac06272386d1ade06ee056d1330860782f6831f4293d184c0a160c550bdb0c7d0a2e12170b3a031e0ac782d7231590c2c0c2f0631218205b7433195b6619920b5ca6ac18ad24ab735b0664735f0a764527a315d13cc89df461386558273429391ffc0eb3428307ea85af22f18179617020bc80bfb02fe02fe81786660e20328e1e43882359c0d6c06d406fd9f87856987e507cd499b00efc9c3e1b268d720e1d0d8e563ea359c0df8b16a149e8b5e462ba2df818160606074b01f491fae8fb7475b2328c736e222b058f86288200229390b5c8fff452b0296c257c9d1e0a358355d1ab48d5b4653032ac195c0cde0689034ec4a5c29880ffd825f9097ca55a45a98e6f5106404a410760ab38200216b9102684a6421201718559c293d142c0a1a0ea10a3b051f893ec47bc3ffd162674621ffe85885a491ffd02d7231592fee24ab031223129182c0c1305b722e98185617cf18c50c124d890bea322d05ae45c387f4159fe25de11ce8fff4fdba2d0c198c8cc74653019500ccc066a047ba228967d42b487316855672e30ada0f8d1528119882b2d082c22ae0da886d646b3835bc0d940d9208a588e686fda4a249f0c1b511b5686d646b381ad81ade06fc070f01c181c3611460ac80bfe82b603e6940dc2d5f72bf05ae47ffa81b85abe208605ada2d6931bc8ca60689207f82d7215180b8415d22f6e691e0f8c8ecf08ee0e2b1c39c25ac913c31591ffe857442d622ba918860b42044f0318911be86ac445d819501a5c2bfe15d48574460b88ab8527a29c8e76c293d138ee5120c2c318a7246293e0dd8e3da09849f80244f0c124b3708e74527216b918ac8fff4475022880b3833c4446f216b1198c8cc7433222d19191c0ca6032a032ac0c580d2303530342c25c205325c80a14501716307a722c8a6b0537029c80a7410194c3301c411c4486b606b9035ac0d98d6a240307f320b5c8c564329232a9195e8ca60655819600d500d5a069f07ff41894862443050304934d418285b7429391ffe88a2493b0fff44510167011bca1fd15d50836196a89828200a2d790824945c4cfd118309982a1001bf69d7e089138d91c7338d083292195928d68ca60657019c819f61959467d154188d908064403038db1c6f0401839907e513f844c2e1576855e455312d887ffa162839943ffd0b141c5a0dd886ee46b3835bc0df80e1b08d91ea087ffa16280b0c1d5a15be1fc33efd0b22260d0c17188f1ffd3a3118f3470521c191ace06b6037e036ac97843ec95a083e9e138e1dc270e6a18e034e2204d40a60ca6033901a69033c3ff8716438b11f6d21e8149d11dc42bb0b1f5a1108d61c5594fa8261276084c1ce1e42d7446c9c5242f4c0fcce28a140e0a03079924aa43d141f600fac0f57713518f613bf0dbe46dfa359c1ad406d4035a12a983b43897862ba2c6c89fc1f501f54e1ee080085ae5c410e215156e8ab6465582a78153e0caa069da04287ffa2d6d16b48b3702ce259b8667834dc1ab4b5121a24868a4653032ac0ccc0d57069bad4487b903a09c3ac81b80a84b86a1954903442d70f5670d72c331ea7040042d722add156c8a8a02a20204d0aa02dba149eb8254326029ac14dc0a72029d0328c20329866070f21c411c448d67035b035c80da80d6b06fd81b3070a2384a472b03df86b502dd91f3f0a4e4283065555aae8f8a0731099f0fc3c6250328438221c21a1c601d8e35a80ecd05ae462b23ffd5a90382a0c6527fe90cc88cca4665a329819560cae032c035381a6e0d1606ab02d69156c8fb243122988c0ba40c8a1867269807c5039886b503e9a114cd4166f6237ff0767b82182b02dd987d582939701eb818428303e281cc42c3316ce0fa6852723ffd7028864e70251942134c03e281cc42c335bb937f81c05a29390a0c3eca6f9c18940c6527fe90cc88ca60655819981aae0d3716b4a392d619c29390bb437f81bf9a1c601cac37f41cc50a4e476383df81f1485066f5f0a4e42d723ffd6fba8b6a07e7a19380a0c18940c652199119948ccb4655832b80cb00d37068b0355816b68ab742b90c4a9bec8df696f9edf0232aadebe149c8fff4773a19380a0c11dc1be2a2add0a84076642b637cd9be60a4e923aa67c852b029391ffe8c9a064d8296c14c4b7f2149c8fff4773a1d710c9c660a149c8fff59fd0ded86f588ee743b3219380a8411dc156f0a4e452f8141823b816181f4d0adf6f5d096a0b8133fa6f590e4b07b9b7a487ffa56045c2c08de48ee02d6d08a40ae64441374542ed02f3858b486fc46fd237ed0dfc8dfe46b3835a80d6c0d6f06b901b001b340d9f06d9036ec0dc80df3070b81af81b2e06d80388036e80d7018731ad40dde1113c37800ab60d001114c1e62149e8c57450b0dd2414ecb75f063b23089bb6c29391ffeb76e477da3e7d14140542059b02379416253b268b8d416080284744527a279913c4a529027321488148c098b04812dd806cf896ae10f64e0208e88a4f45238292c149433c30273024096ea233fa046f2227813beb6c213c50a4e42d722da81df68f43478f266f41376b1521f56345c1acc2cfe8cb24293d66e4373d4280028586e7cb4f569bd34cf68010a4f462bad72d6c2634cf1a2e0cfe86800846e446f222ec113c08a21b8a228cc14643720063b2d6610d948d9746b381ad81c060e0a070b837ec6504352917fd0474470f238891ace0d720701838280d98328204812300d122cd0c618aeb67b1b8121bf11bf686fe46b381ad81ade0dbb03720385c1b2e071006dd061cc18ec8c226be90a4f45af2315d1ffe8b4a1b5cad905686289160ec903e9d187636dc470ba38691ace06b606b3035ec0d9406f206f5837d81c0e0e1e06c18372c0e0c187302b70169018ec8a7645852148826de05c042aa2d10862badb6549c0313e149e8fff45a5036681b3e0dbb0372037b81be636cb453509b306c68a6fd3c6d04744527a315d14ecb6c446110db08a99c313d13e6278a16bc8fff45a502e5c18440b3e0245221ec10ee255e16bcb6951b542359c0d800e03070503009180685ca02e022eac189e8c2205f5aa120132e224a18ae86ca06db8381c1c3c1873063b23088189eb6984705a38391ad40d6f036f01b99294c2d79180490c13b3704014527a315d1c2e870c470d2359c1ad406b606b3035ec0d940e07070f01b401b060dcb0383061cc18ec8a7648338430426de095742052d108527a315d18c6362c1b1f8d9046cda8e17470d2359c0d6c06ca06e581c19b01c100508e88a4f462ba3ffd169435290601238291c16870647072359c1ad406b606b7835980d940db70379037ac1c3c0d9b036f01be80df006e60c39813980adc1e3644f122cf8164e8a7652612312c14960c96048122c2909148554043b84129a18a22f879fc293d186e0a471b1a2359c0d940dbe0c39827ed14ec89da5efb0a4f43720385c14ec8c4f4c39a27684afc365a08e88a4f45af23ffd169406fc46fd237ed1ace0d6a035b036680dc80df307018365c167c1873053b26499149605ca05f5a2409132e122a149e8c5742b60806069ea34de5af80d7f56c0286fc46fda359c0d6c06e407050365c1804987332410a4f5a822d7cd14969c364dbe8c57437e237ed1ace06b6070501c40211e300e4a52313e149ea6cc138212c88527a315d0a6c0a6605198276c6bae0c76470f2387d0e208e2246b3835a80d6c0d720360037b81c140708070b81bd81bcc06cc02b733d987ffa2d286b9c86fc4f6e2359c1bdc0e1716490b279a8221c194402d5aa6b748e174386238691ace0d6a035b01b281b6e06fc070f01b781b9607060c398d69d0ad84b226b0e86fc46fda1bf91bfc8d67035b035bc1ae406c006dd81b901b2e071006dd01ae030e635a742b61f948527a315d699e345c19fd0d00111bc889e04510d66014ec89df44f3213991844655a11ce84744527a315d1ffe8a330519031d912048c87048b023dd25e806664669232980cb0d09608e88a4f462bad3cd18c635261a678d1706aba8a6619fd0d00108dcb52905190d5a818048bfe5a18a2458117c0902479fa1b29186e0d670627a380c0e10cf7a1ffe8b4a070521c191c1c8d67035b035bc0d940e1e071301be00dccb8ae68b834005a948293d16bcb3fa0237223791176089e1a808300968628916045f03cfd186e0a471a32a18480b80b53c46b3835cc0dc80dce053b2153011160932142921078096c9efe080284744527a3ffd16940d660365062e530e60902425b029d908248dca443b835a81b3606fa059f048a85af2315d0c90b256149e8b5e47ffa2d280ad834f51a6f2d4111c14870647072359c0d6c0d6f0365038781c4c06f80373061cc3c6c8b27461b0313d0c2405c042fc0b12d14cc0a471a80acf0c113c33fa11bd0c024964217e0ebac293d1c148e0b47072359c1ad40d6f0365036dc0dbc06e60c39990f85272d3bc2d74d15469a4856c100c34e785b50b8211df68a6202970137831282df61e1f33a5462ba2f9c18ec8e1e47112359c1ae406c04dc30a4e4ab60cfe811bc88a603af03bad5c2c21d2426f062505bec1e0a699e345c1a63b4008527216b918ac85ea05eb0b8211f3e8a62344104744527a315d1ffe8b4a19fd0d17008dc88de445d82278691434a043090308818ec8e1e4388238894d988d67035b035c814d40d9a06dd837cc1c0606dc03660277d167c04e64523024090914887b05f58d210601c2d7918ae8fff45a50313d0c5489e65a32836ed0dbc8d6706b5038781bde0c764593a3cfd0c3808be02e02d0c417c6300e16bc8e0b5271835a80b8086de4b2f0b5e462ba3ffd16943431448b022f81e7eb4654309030880b808c76461d0938c1c3c8e1f43882314d17fc8d6706b501ad80bac0dee037b037dc1bcc0b2742d2015b858543ffd16940c4f431522799187606de4593a35a86f7c29390b5c8a5f0505047700eb82e1e0ef5047445272293d0a6c0a6619d7a38791c3e871047112359c1ad406b606b901b001b0e0dbb06f70380c1c14070806cf01bd80db80de60366015b867b234170601ad08114640902448b0d0c514143bda11ce8fff5a118cfe811bc88a2047ba199919a48ca6032c04b680d3406ae295d0a4e42d72d06c62b429390b5c8c564ab60d0010bd40bd6170422988d134293916bc8c5747ffa2d28190633de0627a18a9164e861c061d82c08160605c042730cf0c17cc33f31a002b8211df684de1e1f33fa046f222981e56875e15f40eeb87ffa33190cc88ca606558355c1a6e83f2080284744527a28c813c68902444f022dd124e88de420d0221c198c866444492ced8194c0cab03330355c1a6ea2e6149e8b5e45c902fad0a30185208e88a4f45af2315d1ffe8b4a02b60300d3aea8c024641817c80bac0bab0627a314d0c288b274519024096764112267806592149c8a03050507768473a3319198e8ca6032a019981a460694047ba2b6d0fe429395c108f0f44dd0f1e823a2124809202c2a149e8c57463b228cc146e0c830320055b0189eb3a20c550c0347052359d36ccce5418068796445302379198c86644653032ac0ccc0d57069b83ead45cc11d116bc8fff45a5038291c16870646b3835a80d6c06ca06ff81be012048b27448b015e80c3805c045cd22a0c0f2c88e747ffa229811bc8cc64663a32980ca80666069181a5011ee8adb22070a4f462ba143058662ec7585a8c83d0a6c0a66191d0cc6831f2191019a70cd4018ec8a370641819004d3c84c2423a22d790da88dab46b381ad80d940e0706c181c1812048bfe59720446862ba318d9a5c386d1ade06d609850b5e426121b511b548dab436b2359c1ad406b606b7835ec1b5e06f206f5836cc1b840e1206c181c181be4056e02232ccc9664e24cd0b810401423a22ff917e6098b02670147108f8044444270212d99042d791ffe8b4a088922e48164e8c364d3d0c5747ffa2d280c900c9317f311468200acc0d1c3c8e1f43882359c1ad406b606bb01b000da806e006f7038281c2e06be06b5837ec64fe044644c1a4bc0084cc90208e88a4f45af2315d64be329346b3835980d9406ce03690381c0e1432ca4631828d8146e0c8303200240965c68dab436b21ad81ade0d8303830386c088c8bfe534f2221cecdc2d791306ac450fc00cb510e188e1a46b501ad81aee0d8303830b45817fc8bae0971040145af29a790c5485d8025c21881084c084f05810927862ba31d9658c12f065770b5e462ba36a91b5686d646b501ad81ade070203830386d9444260d588a1f80195621c311c348d6a035b035dc0e040d8303830b4586504143517fd0b5e595022dbc175c24cd47092384d1ad406b607058381865042ffa08028b5e462ba170109708b9702e5010984d3c84464324036194daa2ffa16bc8c5746bb01b000da80dee0701838281c2e327f063b2ca0817fc85f8032401701172e313e16bc85ca04cb0beb823a2293d16bc8c5747ffa2d2818c60a36051b8320c0c800bfe534f218a917560b2742e022c08160604aa193121ad11ad68d6a035b036780e080d970bff05fa8200a10495a2c260e080284744527a315d0df88dfa46fda359c1ad406b6036001b500dc00e0a03840385c0d7c070406cb811191306842618d58412c64808c63051b8320c12048bfe444385fa823a21471584a047c05ff226bc2224293d18ae851805198c8990df88dfb4c7ca359c0d6c095304ed8380c1c140e17038802fac4d3c8c7643240bfe85af2c85112a609db04a90170164328e1e43882359c0d6c06d406b59f87862ba31d90c340c4f4ab6b16087ffa2d2983c43ffd16b6989451f104014527a2d7918aeb0cc18f5229a830e6a6cc0365236591b2e8d6706b501ad80da80e0a03840385c1b4c070406b58260d098492f01622876083f0031ab025c217010814136f05cb8518918ec86484d3d04744527ac3e06298b17218e5a1b511b548dab436b2359c1ad406b606b7835ec0d940e07070f01b101b3606fa06c18372c0e0c0df2070d8111914ec8923188a8c41c48142d791ffe8b4a04c1ac6411ace0d6606bd81b480de40deb070383878588a1f8002b70c690088c8d8246c1a36191ad406b606b901be81c240e1a07078c6ac097085c04a6b2f8e85af2315d16de0bae02ec093355d4c2ffa080284744527a2d791ffe8b4a021301111097089230249012400bb00bb2053b22c281b9686b6037c03869382c100508e88a4f462ba1b000dc80708070b8111914ec8923021301358088886be46bf235fd1ad406b606b781ad01c3e0da706e3810493f0004b84293212a818c6933608e88a4f45af2254812a605c058b02359c0d8006d403720111913069f87453b2248c12d609675c45040147ffa2d281acc0700070f076083f0e841246d5a1b590d6c0d6f06c1837c81c3604464f1b22138622e2c9e080284744527a2d7918ae8fff45a50130931ec06d446d5236ad0dac8d6706b501ad81ade0d7b0365036dc0e000e07070f01b101b360dcf037d037fc0e040d8306e581c181be40e1b0223229d912460902588a81111620e840a0213021383c6c8a9a0593ac45c0b80861209b782e6958a431da3f32061c4d3d0a4f45af2315d1ffe8b4a05250136018ec8bfe463f02f8c4d3c862a57f685c08200a2d7918ae8fff45a5011110814045c024522cf918fe0c8209b789a79222c2ffa149e94911874013090da88daa46d5a359c1ad406b606d7836cc1b060dcb04cd264a822342d79129c04a802e02c3651acc8d6b46b381ad80da80db2038401b600e20100b619d12af097821b511b54903306b3835a81b5e0e1e06d98384813161380499b04014527a1bf11bf48dfb46ff263e51ace0d6a035b035c80d8006d4037201af81b2e06b804c1a61cc088c8a7642130135968841005149e888b04450c2110df88dfa437f237f931f28d6706b5035bc1ae4083606bb01b001b3e06d406dd81b901c060e0a06e301c101b7406b804c1a104912cc04b404b581398610a0a7658472265c17fc99260bf50474443fabc9108f8090f04a989a8c0a4c8beb324d04ca5a2d04744527a3ffd1694301b57148c1d914cc0488028c021fd12a404c2571b06d498392bd75129c18f81acd0401423a2293d16bc8fff45a50c1211acc86b446b5a35b91ace0d6a035b035bc0da806e406f70385c0d8c0dc6037b01c401bce09834261229d93c6c856e041b0254c164e887f42e0211f00c38096b04b50259c176408d213410b0a8200a11d1149e9f87436a236a91b5686d646b3835a80d6c0d6f035d01b281b5e06da06db81b881c3c06de038101c481b96070606f90386c13140a7658110104910fe847c0487824485f3e8bf617d4a254d2cbc100508e88a4f44a90106810ee193f13bf0401423a2293d16bc8c5747ffa2d285e3a2f3817ae8bf9508140836043b813090da88dab436b2359c0d6c0d6f036501ba80de40deb0703838781b96070606f90386c1204856e053b252c8124c05240525831d926de05c057f602ff918fc269e431521870593c2d791ffe8b4a0a60a46f017560b0a164f0401423a2293d18ae841257e6a359c1aec06d403720518910fe898342612b11414ec8bf603250244812d62d4d02fd231d92a401c1208e88a4f45af2315d0d7406ca06d781b680dc40e07070f026285ee0847c04890be391b548dab436b235a80d6c0d6f038101c481b96070606f90386c14ecaf9f45fb0bea517240be3134f2324863b42d7918ae85c045f5a25ac18c60c7e026d09a791874149a16bc8c5747ffa2d2817fc864a08a3231d9164e8c86460f81701175c0bf202eb0149908d0214e149e8b5e462ba260d0984ac4504b581701172e05ca17b8831d95ef60bfe43250192014ec8c4f51008dcb8527a315d0e0c8e0e435b035bc1c3406e6134f2324853b454409b7c11d1149e8c57443fa24091aee86bc46b501ad81b540dca0705836880984ac45053b212b11496136f18ed0401423a2293d16bc8c57421e04bc110f60412436a236a91b568d6706b501ad80d7406ca06d78381c1c3c0db306e581c1812048a764a590292c0a480c7644c5817d026de099b45ff21701255e05d610a704014527a2d791acc86b446b3835a81b3e06d40372038280e0809834261229d9106c2f2444cb812a0245a2ffa16bc8c5742562518916de064a04d705fa8200a11d109102f1246b32359c1aec06d4026121328106c21fe5e188d6706bb01b5025e02ee210ff0401423a2293d18ae8fff45a501b280d9c0e07070f024095de2843c097825244146c041246d5a1b5918ec86b606b781c181be413624593a233c8be4bb8810fe8d77435e235e91ad406b606b7836a81c160da206e181309588a2d470a39040145af2315d1ffe8b4a041b020dc09848daa46d5a1b591ad406b606b7837081bfe070606f90386c51a0051c45ff244690c800b27534f22e68893c100508e88a4f4eec0b9a05ceeaea5429b012203baa124046b381b281204aeab02242110808248836021e013091b548dab46b501ad81b84070614680c0386c1299e91ad404cc06e128d0863f0c4f8200a2d793baa124046b3835ec0d940db706df01b881c0e0e1e0c398272c5d1486b606d1036ac25e009834261220d80958841242e5010984cf41122080284744527a315d1b060dcb03830112114ec8c034601243041246064a08dc211110bf484260425a4b78920275ec3baa089246c12360d1b0ca67a46b501ad81ae406d006d58383c25e0a3ee5c7a1f850200a11d1149e8c5747ffa2d281acc0d7b036501b880de40deb06fb0387830e6056e0fc3a36ad0dac86b606b78360c1b96070606f90386c08908a764601a300921821e36449181928164e91b84222216901876046804270b0a8527a3ffd16940a660eea849013f0e8d6706d5a1b590d940e1e071301ad81ade0dcb06f90386c3c6cac9d164f0d7646bba359c1ad40d66037e036a8fc3c1ad108888d6a0d7d27d91b571a13503701508410c8ab245cf82db9170657a22b18293a0af40b1b08b20a29d0c548c03470ba2f9c1ace0c5746f58387829b031da452e3bee0800a00904bf212f9465e8cca465703458156c8ab7421220b9862b2318928d60d5746531ffa85e72c3382b602fa85bc28fff42ed0b169319486fc46fda19911ace06b60655837880de00d37055f82d6d0b34645a1f348bea13180c03842d02158409c19c95b66339e5b240f5607cd2100111ce8a4e47ffab721081008120225023cc1d140e92074ba398d1cf6864e0283057c4c844293918ac8fff56da218b81cb60fd643ad219380a0c18e243542354d1aac8ca60655819600ccc0d370665987496d707c68653032ac0ccc0d57069ba07287250b5601d9e0eab4200229390b5c8fff56cea14f014f407c44559219380a0c0d164c6618c787d5881b81f648a4e47ffa19380a0c26980af886284c59c61a45b743d581c940eab56b401d001ee42d8a0f8d042011b70400452723ffd10b4085616be2193814ac0a5b052f829881fac0ee707e795ab82002b5d81d9e204e149c8bdf028b098f85272194919548ca6065581a680d500ccf06ad03eac5ad28fd6428318e290390f9a820021d080ed40f76101ea3e3d0d34885a042b143d8329232a9194c0cab034d0333c1ab481ca1eecb556149c8a072bbb074203b503ee81f840fc7501ea3e3d2ff61f3a16bc8d9f0711812b1172e321a59e6b50226de12b20a44604e11863cfe426a3ffe1ffe8ad20569a6f4820023ffd312818c70237223795a4888c203332204d194c0418034d02ac915f42d6a149c8a56052d8297c14c412be4a358355d0d5c8ca6032c0331819a4046e567b88de820a081387ffa2c480b141d5216bc86d4070b813090c548c5345cb9127858907c68200a11d10814042602232122043fc100508e88412441b011191246111210c4840208612c7d58ed086f29790bdb0306063e858fac3f8585acfc87ffa2cd8accc17b9198c26884c3c15b101541b20a6ac293d1434b246149c88720515890b82002239d3b241d6111ef0fff466321991194c0cab0333214182002293958ce9d1e0a358b35d194c0cc6067d81a1059868532445184af9102686ac44af8195012ee95a346810273cffb41001149c868006ab84af85136853246852342d0ca80cab033f01990598688a302360204d12be097744e789ee82002236908c0081344a3025dd13d6274a080085ae433323339199e8ca6032a032ac198c0672067d834081954067c1651a5504333e995942e802e78128c0813423002369139e27ca0b5c897e425f27791128eb166163e5356149e8b5e462ba14d814662c4b463b230d80bf00c4f430905c0861b0c4f87ffab21c0b0c3e3a149e8e17470d2359c0d6c06ca06e595e98527ab1c458fa2c82429b2c76963b2293d14d4114b4af8134286c72364d1ace0d72037e038780e1c46a6261c047242330464c234e46a658b486fc46fda37f91ace06b606b9036381b2e06b829c11d1e0a359de485890fff861d823384fdc2939147624b644ad87478257c84be52678d5a89490b5e8657a12c00cb00d3e16dd1d1f18ed095b097d0444088d0a4f45af2315d18c60a4705f5a1398a56c11d1149e8c57453b228c81466601a08028b5e44c1a130912ce096625810a4f45af224cc261c150404c1a130927c2062a4629a176097ac391d0ad824754dc105ae4b0605850fefcabb477b43bb91d46842e0f510f8b42170eaa874d210b87654a93161142d790da80e0328dd0474462baaf711f5428b1450d8144014440a230289038ec1ce40ec307a703d6c1ebe0f67031b0afa80f54ac0c155b0eef852723ffd265021ad03a92125858068b1702172be88200a2d791ea4ab0c0ec7a30090df88dfa46b3835a80dd80e1706df838580abc8abb4629a2a580bac04124553021480850a7821ffe8b1757d10bea043f19448527216b91ffe8ad3142f281b814c41ffb0c508821816dc8a8631d50401462baae68572c0b5e462baaef90c6c0eef55e1a2738554486fc46fd2aa001ace0d6a036a038280e080983460122eb82fd419f019fc50fa56220f26461307e1d297a18aa55a21edc100f075e018068c024a522385d0e188e1a470da359c1ad406b606b781b281c3c0d77036801b781b0606d60c39852b01124aba34fc3a8fb8200a3bad573a8837041b022d8aa8c2d7910fe9db62fb709720200a315d5706863a156883cbd516e8c26045b018a908248e17470d2386d1ace06b606b781bf00e0c06d6037704969575c293956f68f6703c427ff84080201e026f291b87250293956ee84de1e170f56052723ffd56d68f5f102007ff8403c075847c921258085ca47e149c8fff55ad239981d86076a102007ff8403c0e9a476521d99092c0a0a058b810b815a6897656aa2b5644e703d5d4c14ac455a24100111ce8a4e47ffa204808940e72102007ff8403c0e63473da39f9092c0b17021702b4d154411d118ae8fff55892acd10a200a2307a704e9c515a932803a92ac7c113c0b1702172ad29020080783af00c03460122f680bec1161470ba38691ace06b60365038781b0618730847022490890843602202b058200229391ffe8496052f050301d5c0e9e48e5a333d19560caa1396252e95862b0a837e27b711ace0f26470b938c8ebc276b47a94300922c28e1746b3877403e3429391ffeaaee424b014a814b40a5e075703a981d3c8e9f48e5a1999199c8ccf46530195019560cef067b094b91326897309a92aec42170eab948f8eab852723ffd1c9e0e86076b03d681eee07de03f103cbd516e8f0e554581f213f0e089e045981e391df48eaf44dd02828085c0496058b8a3c5154411d1149e8c5744e70a60916540b2f02cc02cc816660e4f072903a180e880ed607ad03ddc0fbc07e206358271c540607c855260a9c41df4aaae4a48818a918a6aa73437e2359c1c14149218050401555121bf131f28d67037a038281c2e0c024a4da20ec083815e224808d6703850aa4d0d6c07060601a300922c2870c470da35a81ade06d0036b28fb85af236ac1c3409834629a45e426d405d80c410b5e4601a300917e4116142e021c3117240b9306b5037a8a39c10050df898f946b381b000da80e0a070b8260d1804949b44d7820d844747b4125ca4bc2149c8fff45030a9390a600a62026f026ec1e1c878e508c03e7915a62a5e153003abd085ca962149e8933533706c046c32359c1ae406fc0707907887ffa2c5c495618940ffd882183ff48b5b45ad23298c6f4a6685400a9161acc86b846b3835c81c140e1706ff135985272293d543e0f0e4513825084a5c8cab0667819d819e40d0b06ad04af80a64aa310757a24cc28ae2a2f1e850fff458ba4ba8473a293918ac9431028f028f8130e08f746312263941649d21021b02f681f3ca687112504014527a3ffd42300f9e542f22c5c161c0eaf47d9a24cc534208924224210f05410041246b321ae11ace0d72070b837f88bcc1005109c0466023924e5c58341005149ea9fb16bd04014527a2d7953be07c84f67876c018049dd046b381bb01c2e1d9a4f1922aed0abc8c534535037e90dfc85d6054b035a81ade041246df838581b740aa60429010a0139604fc0c41040045272293d0b5c885b02170215c1d5e8813449981949194e8caa4657a515c194c06540655819601e848672067d81a6819ec0ccf033b035681a7c1ffb14db03c39144e09420a35a12f10a3c04b0027a051f916dc8c1a13a70fff426308460130c0f9e4569881c9161c0fb354d0811210880106c03c72a66d1acc86b846b3835c81c140dfe20f106c046c1a359c0d6c06fc070d1179883e0401820021250239686664667a3298195606720655034ec531a07c8539629888f67876c03b348c0246b39dd08200216b93ff6159304bf26e7825f42939516228f50fff0a43d12e40a060527a271c3db8201e0ebc0300d18048bda0a522385d1ace06d206db836f81c3c09cb084709c644080291b14b28eab843924de852723ffd092c28f214af83d594a74100111ce880e0407810c81ca60722471b238dd21108cef433c232980ca8069c067307fed44d4293916bc8fff548f83e2d0f088f1743db03b281cf60f8f07c90289c128428f04a18816200f3c8f8e461d8a4c849d48ca6067b81a7051328a3a147b15aa8200229390b5c8a56095f2747828d6142e46aba75b5302004ae06530667d10268cb205c30228c087020ce1ffe8b17119722b4c7cd4293918ac8fff462f0396c1f2c8fa343ad22b4c092c042e058ba32e8527a271c3db81d780601a30092948870c470da35a81ade06d0036b28fc8200a11d110d4086b111d086a0435888f877b22d790984926228b9069a53680d3785d727148200a11d10898a2fe085c1f1a50bc95e63db8201e0ebc0300d18048bda0a522385d1ace0e1e08470a31051c0a8dd07b907fdd45241e310f14285e1e2f0f720527260343bbe28cf14692289c128420b2544da26884bbc3c2950bc1e122482315e149c8a56052d84af928d60d574357232980cb00cc6066917f087ffa1c601d94a25d456987668200a11d1149e844e047d0271cee4c2b4840e481ae08e88c57459782cc81e5e8c2642390a4f44e19fdb8994862a88d885ac823a2315d0a200a2307932309898fc300922c807ba3af10ffe0759a1d511d4e285e144e22cc942f0874915a495e64da8293a4bf416ba149c85ae4513850b951209d1e04af075490b842dba149c943104a10289c1394053244e9a555c6854293d1434806a50ba293a11cea86146632331d0cc88ca6032a032ac19b40d2306ab8337c0d280d5f06858a1ac31e205744575a87f00a8c0a8e0453023dd331aa54a094d08e7462b23ffd16840b430631223dd466288a205610aee8473a237947d811ba4e703ffe145c23314563090b86eda1bb90d6c0d6f086f94f49400a83c869d8354d425c293d14d4187344ff253d46cb45ee82bb41ffd18950d6b4ac696398527a14e814d40536029c061cd4d9819191b2f0401455da4cc1109c400a1ffea82d538da32ac1a6e0d5a035802cd8149c8c5647ffa9d604e6e05ac53c10c478200231591ffc0fff459b072393ffa8bb705dd81a711a748d3b434f234f9339c0ca6032a032ac195c0658066f01a101a4e069a0354033d81a940d4f0667819d81a4c0caf02d62311d130c0c8a139902fb81026a0980257030cd12ee8af7359104004527231591ffea7a94201020a8105627bd13ec27ff5176e04ba034e234e91a768ca6032a032ac0d3406a8065f833d81a94067606ad0311d130c27dd5064022090b588a3f059d013490c88318a149c8ffe04d1a9d0c4d341ad86c1c293918ac8fff462521aa11aa48d534bdd232980ca80cab065f033ac0cf4069c06ab834fc1a6e0986139fa2e390ac40bdb02d629d086314100522a811d24f6c1ffd139fa312917bc0d524ace8b8e834e21a79194c0cae069381a680d500d2613990c478200a2d7914fc0a7f157504004527231591ffea7810ffe831290d508d5246a9a1aa92f748ca6032a032ac195c065203330336819d6067a067b81a901aae0cdf033f0357c1a6e06740409a21080840083f025e29d744e9605ac53aa29cdc32b4739e08008c5647ff03ffd0d388d3a469da34f92bb48ca6032a032ac0cb0069a03540357819b60cf606a50333c0cec0d5a065783129188e881345db812e80840083f13ae816b14eb00c8a04c302fb84d34239d1ffe8b4b059d84c552c1c31591ffe85ac539b925b852722618094c93864836014a013942690422a04ea8527216b91ffc0b5f025102618270ca57842900bee8323083200a40269e0b5c9ffd05b72312912bc06aa4c8b84bc8569a0b885272145817be18fa11cc9cd813bf0fff459b02a380ae885ac457b8adb842b992882d7231590d380d574d350ffe07ffa1aa11aa68ca60655819981aae0d22069b815a9079c1828625434ec3ffa75263092293a1ffc0fff434801a68c014100513f489fb4427896e8cca8ccb87b9a6fe84a58993823a238291c1e8d6706b901b281b0c12c512050b2718a70e0a47072359c1ade06ca037326c58725a6f4861d8b278360236191ace0d72037e038781c1e267c25910a4f43ec03a081f348ef6523a899f04dc08a6b0537029c80a7410194c3301c411c4486b606b9035ac0d987e523f1a26d946b381b001c141f944a8712c88365038783f28991d25910d721c1f05324a3581a111a168ca60655819980cc85fc2149e8e1e47112359c1ae406e40366061cc53b4315918560c6246aba35690d5c8ca6065581960198c0caa2b0505ae462b21999199e8cd24653032ac0cb006a8069d81ab80c488c4a4609a69b8527231590d50a690465301458a64c66a9177466ce149e8a33061109e28527a24cc46fc293d19460bce189f0c160631230ac5b7416b917740bb616dd0a4e4281014100f4892a91e6d08e7452721aa11aa68ca60655819981a1611cb22bb209a1b05083b09592672533e190c86178624823a2315d192c09260a4d04014213098285af2178933741b011b0c8d6706b90383c0df80e1e080c82d790c008c0345d502f282e0498d4527c293916bc8ffe04b90982509b804de04dd81da00fb007d607b983d5c1f540e82072583e691f5c8f0b478d22fa810fc263845f982fc84c5026441314882ad111e86c046c12359c1ad40ddf037e0378c157e05c045c78acf85af2315d13562630131d0300d467004ce49c001720a8fc293d14dc6452149ea6300300229ac14dc0a72029d06198449438291c1e8d6706b9035980d940d863f29260e149f0a4f429b188f8527a94ac62bc1b2848143159198c8ccb4653019601aae0d56062521891185c0618063121820c59c16b918ac8c4a43122305818260c2e030c1cec8535829b814e4053a0c33088f85272976d14bc97da080085ae424d038bc1cce076203b203b5c0edc07724bd90f4b07bb11cb825f2564c12bc2dba2068472e080085ae47d7839281f5607d407b903b3c0e800f5608e5a1999199e86684653032ac195c06720689032a81a761ffb04bf212f94aa80b6e523619b48527295e914160a0a07ab83ea81d040e4b0527a3ff80ed007d803eb03dcc1f348eab47d923eb9138e0ca3492904744527a315d14cc0a460523824090d9486cc46b3835c81b760e2202782308863b4293d16bc8ffe05bd8395c1d1c0fcb43f42328c138e921a1ffe8b370a1c05ac8627a2f1ce8dc100118aca59b52d1a3189114e657a08008c5647ffa96451684086e0caf0c6285ed09938473a31594b043ffe4b0a239e0c24279a0dc886e646b3835bc0d84926e11ce8c5647ffa2d0816860c6246aba1ab9194c065806698334901ac199819b4091e11ef0b4205a19275847ba2d0c2d6453d44fdc293d0a740ca345ed0f7207d5a5738200219480cf40813425709a687ab01d00149ca54f452b0296c0fa81ed907d784af93a3c146b06aba35691ab68ca60655832b819bc0d12069d87fec12fc84be4725016b93a92255212aa02db948d8129a08009b000b5d04004ace22518cda41da1298c293d13be8a76449988b78527231591ffea51d02d1067082994239d149c8a4f462b23af949740a27074da14c912660a1a051d03238091c0a764631223dd18ee09030a390f7307ff0945c7d7434ec3ff67526144e14ca0ca00c9e18ed0a4f453b2278913e6139a149e887e028c025584cfc388d466c1c4a08a80c1b13af08e747ffa245c1234048e11a005ac872501f50149ea36d46518271d25cc239d149c8c5647ff02508144e1431126f223a849f685de0ffda1a710d3c8ca60657033ec1a8c24ea467d017c10c7850fa11ce8c564ea4a754949208cab03392339928888cf20653019500c780993467b819f809045fe2149c8672067781a1012eea0b244d10532862ba382931b28d67061119408473a293949ae1ffb0ea4a75491956924a11ce8a4e434e234ed194c0cab03420333c8aec32ac1a767fee18ae8c76430a01868627c11d118ae8fff45a50244c0c842cfe2296237e16bc8e0a4705a359c1ad406fc036f0655c2e0460452574392c1d04928a187413fa149c8a3b04ad814c93a3c04be434225fe4ffdc16b9301a1594434e234ed1a7c8ca6065581960198c0ccf065797f0876789190490c0f5703ec2499851581670485c35980d947e521f54925a1ace06c011250f9a4755a91ed1784881e199e115c3a3d08e74527231593a929d6d065583189199e0d0b02901ce08527a2d7918ae8bd702f6031c818e60eb24300224cc1434591a16bc87d80755a881d178e05c0437e237ed1bfc8d67035b035c80d800d97035c1f948200216b90ce80d16025f225f9174e08320ab504004527216b918ac8ffe07ffa8f804846840211b6090b8097c897e44178129010640943041702379198c8cc7433223329194c06540655832b8197c0ce20675819e80d000d0f0352019a81a6e0d1604c3016b10ab4a0c805d3862cd15468c0703020302818b4222145f70242d0a5009a70fd989639213090a9194c069c46dd08e747ffa33180d348d86199e8cab069da36e8200231591ffea3fb455708ff81026a40b433323339199e8ca6032a032ac198c069a0699034ec08dc85ac4ffda117811840c5a168d05ae462b28ffd194c069c0ffda30180c0815764663a19500d2815d2198c55da195e8658069f236e82002239d1ffea3eb0409a194919548ca60655833180d340ccf046f211b90b58848c3f3b05ae51b9232980ca40666034e060e4097ca3e104b118a791e985ae82d723ffd169623a545af81778477223d051b9232980ca406660c1c812f912fc85c6402904004473a16b9102686524653a32a9194c06540655833180ce40d1203440333c11bc846e44bf2241c0b8c08f742ad222fc551c100111ce8402025202a2c12fc86724673219d1472c8ca6032a032b80ccc0d0f0659833281546a3430c54046e820028df908040faf11cfa62c4ffdc10010b5c98b351c6a2e9c472c097e4419020bd00b410010ce88cea46570196019940d17046f210602ad4239d097c97cf0c37819c90ce8980d0653032b8306c86520665011b9122e183c30bf18b111b703ebc0b5c8b6e51aea8d4912c40ca6025f261bc0ca460e608008cc603390559023743ebcffdc84387d94239d1ffe86724673a19d1194c0cab0657019981a6e0cca02d62237908dc889f252b040042d72204d0ca48ca60663019c81a2408de425f22e9ce0ac10010b5c8672025f22588108c042205b7234e91a76865406558336c199e0d5a468108e7448381210419c239d149c8c5647ffa2d2c0b380b370a5a08f786d9236cd1ace0d6a06b301b281b047e5225c4293a091c2d1a401e1002149c8a4f42d7231594598864c0651829c814e6053a118d22dac0b6c0c06062d83a4816c40b6707eb2282d11143eac080085ae517108bc04602853c053d039081cec073c07a703dd81eee07be03e103dbd1564901942b603459343e0cae075323328c63c8bf50e84076a1063203d912508be9421c3a5e43a42096108701f901d6e8f6b073101d300fd00fd739db0a4e4505865551f8e07c4074b83b9c1ed60e6203a601f900fd00fd7104b1ced852728b6d14160fc703e203a5c1dce824a080085ae5169214f014f40f7603e222ac9177c57fe459e874203b520b8912508249455c3a5e080088e7452728a5d0810081204498112811e60e2a073903a181d140e8b074903a4c45500e6350f408acd156c3ffd34268b3602a10441469b458fd3ff6869c465301a68d09c2ef8b1fc29391cfca20710878e978ab70c538527216b9141408de466323329194c0cae034e019d01a2c1ffb04bf212f9156e8ab642e320ec8200216b94514853c053d03dd81ef60f83055923449194c0d57095f11dc8200229390b5ca247438c01cd01d86076a076b03b681db60ee20771810100b64224a46210897514be0a0a050303a6911ce8fff510381d990a841a13459b01a691a6c8ca6032a01a301984068e034a01a982bd0a25f0577222ad09047fe218ac863c183d0fff4a96a19c919ce86744653032ac195c066606ab834dc19942072095f02d6d16b4929903b32881c74d429391ffea1101dcf0a4e4527a2d7918ae8fff5111a1808181606060637818e01cbe0e9607e181f984170209610e901f491d6c89c71115888b41fae864e0505a2248527a2868627c385d1c348d67035b035980d940d833f29210e1faf0faf43f32210443d220411cf18ed156522124427040045df03129339c06a8435523298195c0652068b08288409c881c7d1c684d2374880208008bbe062526738097c86aa4212032b81a2c2ada149e89c702b6215e833301a5843fe23de0d6c386a41663ffe1ffe88bf3b2111b3198f0fff42ce02288575c11d1149c8a4f462ba82541f5620b803ea086a90a200a2203d80271c43a4075244998879d14be86e2149ca1e410878f6b8527a286814ec86e446e5a1b9923b8215d06b381ad81ade07ac437e038681c1c0b1f031527b40629c29391ffe8a0a10630843443700b5b45ad24a7c4386a0e64653019c841e2994b30ef040050298204d30ee92994653033290d380cae0ffd819d1033c293914ac0a5b095f274781aae8d5a4653032ac1a240d3b41e30a4f446b028690a942939149ea1065099a140014be0a5705050271d0cf4477042ba218e430f0474462ba477042ba218e10c38864d165e0b3307cf28460787485901d640eaa439901c59089c100108040a8a055ba2ac90bb816303ff7040042d72814c42d6081350bd232980d381ffb055b22add0aa0054416dd0ffe07ffa32ec0ce40cef034d0351816b6a067459b816700bbc097602f8010e84c9c3ffd0ca48caa4653032ac0d340d5a41e70a4f4499885541c960e8207cd2806104e416b942a21fdc1029884f03ff60b6e42a20ab7872b83a382c8c592a16465032429286664667a329819560d12069d87fed09fc3ffd42781ffb109fa34490d148ca606558355c1a6e84d60b5c9fdc10218ab787ffa1a711a768ca6065581a681ab40b5b50938b5a87ffa8318421a21225073232980ce40d121078a34ed19560ccf41eb08e7462b23ffd16840b432529040047ffa814c1026a115507b9ffb831522bc90e188d6a1bd50bea0601a52e0c8b43ffd41ec829e4030209c10058e9e83270282c177c74620ca48caf4653019600ce40d12069f20f185272840d14163eca1ffea0c610758814c41f68ca606ab84af8c7243ffd0ce40d121078a34ed19560d5a095f02d6d40d42d6a0b5c9ffb1001812f9156c8ba716dd20e64653019c81a2420a21f6504004473a293918ac8fff433301a701aae1ffb095f02d6d16b4a0d4047ba167812140c62464720cc82002239d149c8c564475012382c3c8c7b0299274781a16a03812fd08e7448d8882820021a691a6e8ca60655819480d380ce7034507fec156ea0a704bf220c8409c82494068203d434d25fe504341508ff042508ad244e243474239d110488f7465fa195066742fa810fc19380c8f0c0382002339c0d1404be42120ab682002293914160bbe055ba20c84bf4293d143480a61ad40de30ad10a4e451d9d799049206b87d5881ad0fa8206e0ffd88218411886665044a0539039281f11aae8a8706530344855bc16b90d348d374653032ac0ca4068a0c3482add150c2dba0800a07246aba3569194c0cab03390344819542067102708e7462b23ffd257c57421a7695da465594c282b60f9a8473a3159239e3ffe080088e74527216b918ac8fff455ba2ad90aa00424025f225e914be05c605ad22d6d16dc8d3b4655835688e7c10010b5c86664667a3298195606720689032a81a7608134ffd82add156c85500212202c85458b6e85b722a2c409c293d11ac0a1a3fef08e7462b23ffd1656059616af0832065581a2855bc242c47bc239d18ac8fff4595816581f740b574cd59ffb85b7217184bd48060149e89330d0f85918259086fc46fda359c0d6c06c006cb9f948ebc07b7018049fd7259105923cc715190dd906b848239f8d846f263342ad410010848084602ad26334237411b911bc88460417881385f5064e0ca5419d119d48cae032c033281a2e63260b5c86720689025f90b8c2ade2364798e26e416ba156e9fd60b5d0cc6068918c9855f0564859194238f0085ae834d27f5069bc11d1149e8c3b046702c7c18a68e17470d21c391ace06b606b901b281b960d9308a58238914ec88ae324f0b360ae91fdc05b721778c6d41770b0ac7b703af00c024833a52d4a52417780bb82dba194c0cab032901990fdbc16b90944097e45c1898f8d0d87e510d808d8646b3835c80df80e1e070792c88fe08fb28bfe06fc82c7016481f5e7eb211ce865246552329819560cc606679fa082002237908dc8452259708c309f10e0a43832359c0d6c06fc06d59f878473a51ac257c8d574357232980cb00cc6066907b691d348ed2446f211b9117e08a211ef12710825195308250486116f0c5746110312c18ec85f817670401423a261cc258a0892422426888481435991ad68d67035b038280e204b22244e9d8209850d67248104014549012a83cc82aea080293b316bd04004473a293d3dba85380fb707d81089408f2074503a481d2e92be450d0355d302a398e11ce8a4f423d0394c1cb60730495f22868142c0d574715a1c71194c08a6302908e74527a31593eae8a1f076101eb80f641e1a1ed50a4f4fa9a3b9d0a187b66149e9f4347af83d9c1ed6946b095f2286814240a1606aba1d491e748f26465303318effc293d0b5c9efe0f9aa16c016cc0fcf43ac228480a180a1607a1a3bed3e501e62149e85ae4f84228480a180a160f6b27c8d16c40b6703ad23bfd0f3488a60c06823793bd6943c198d1d1e0a3584af91aae86ac46ada1ab9194c0654065701960198c0cef067b033b819a41db50abb01cc80e9c87504ef227880130c0e9e4f708421474fc3f581d6e946b095f2355d0d5c8ca6032c0331819a4769e149e8a1a09d5214280a100e6203a603f581f9e0f3747a52747828d612be4ef22355d0d588d5b465301950195c0cef067b033b83c4009860789a7b84210a3c8a0b5c895b0ebca1738ad1c7b0c7d94798462bc2f9c88dc55d8755c3b681dc41d1e2a5b0f2347a383a89114c12be497f88de8f4c8b5e85af235990d7099ff46b3835c81c140e1706ff030090c549e9718a7047445af2315d3cc68a1b02880288814460e3b071f039c80e740ec307af83d9c18ce0636095f251ac1aae86ac46ad21ab9194c0654065581960198c0d02033e033482aec07524f4b0794016bc862a4629a79151bb686b603830300918068bab2adf040145af21bf11bf48dfe46b3835a81ae406d406dd81bb00e100e1706df838580d70055e455da18a918a68b9605d7830a80c2889ce0272079a01dde9e71079d279d008248852021404fc8200a20ec08b0277e0800840144f3827bd0c40895f05530204d104c104a0802922742612254810a4104a18ae9e55437e237ed1ace06b607050385c0e200c024601a18a918a68c7e22370b5e4f192359c1c3c1e4a470d2386d0d6c0d6f038301bb890e418a918a691460f22a516c60142d790abc9e2b15771e3d08030401437e237ed244848361c36870e48f9a35bc1ae406ee06c991e585af2315d0c549e2918a70b5e43760385c0abc8abb43152314d172c0baf0b8106120611116885af2315d186e0c3a22e309d744af822a8409c16b9128414310caca261c170656920a180eee4527a16b914340a12050b03a8d0f3887924efd877fd198c8cc74665232980ca80cae034001a700cfc06740a9e8779116dc8b9e02e809ef82002237908dc88a3302d05ae43292329d195e8ca6032a019600ce40cfb0681034f82a7a0b6e4258012f9173c27be1ffc1de445dfa35090d448ca6065718088200212f912fc895f04a308138677a19e1194c0654032901998198e5fc21bf69d7e2d7f08bf123d0d66435c2359c1ae40dfe24810d66037e04585260276460e68073249c18736862ba3ffd16941d7806012300d29488e1743862359c1ad406fc070f037a80df412c80a5602bc9190416820b94255e149e8a1a050b01c592fe038ea1c148d6706b3038290e0c8d67035b01bf01bb67646080088e74527a5fc008dc88de479ba28381e948460045f061a8409c2eac2fd41b000dd8040142af22aed152c041244270448845f846e8967040185a18afe8601245851c2e8e1b46b3835bc0dd406ee05af22aed24b412de02eb0aab8200a2d7912a40953255706b606cb987385c9855e86b381b28c39c256c269444c0269091e331810b5e470f21c411ace06b60705037ec224c300e0b5c8d5746ad2329819560672069d87525097c897e471ba2578987c227c965c16b918ac8672433a23298195c069c06ab81aa818c48c4a431221820185e2dba12fc84a20200216b912fc84be44a182578095c748219540ce7069d825f90944747618ae8e1e0ea0074b863b411d116bc8c57436501b481b5e06da070f038981204898a063b22fcc28b409b644b7a12480bb0325e17e61a0d46b3838281804906a46fd237ed1ad406b606db01b601314747e10e453ce33802dba17e626ce2854293a0b5c99c116dd0d9f06dd8255c4f341001149c85ae462b23ff81ffe9cb14ce3072dc39dc8936024e038b80808152d43392339919ce867446530195019560cae06ab819780cf00d470685834dc0d54062446252304818c48c8b0645014c90b588a2b059b017c0087413220e8073a2343e406616dc8c62469da32ac6ad43dc8e6bc29390d508d534653032ac2c3c8d0b2625131211ef08e74527231591ffe848e0521050cc2d644dc436f4735134700e4a346704004473a16b918ac99ce05b7212f90d388d3a469da32980ca80cab03540338c19ec0d5a03122312918240c62464581910185c19f844330219c101609a712c705ae45b5816d81cb60e9205b399f88527a16b918ac8fff4dcd0723916d60c0603020396c1d240b6205b381e2131c49afc0ce70270c0d508d5246a9a3e5912fc8ca6032a032ac0ccc0cdf034a0342c1a6e1ac8459b03e8d15ac6e12080088e74527216b918ac8fff4e2fa204808940896044b8201c37da86a846a921aa9194c0654065701a701aae0d63066f819f81a1c0694033a0345812fc84be4df7015d915d685c6059b82cd816dc84a6463122a3d174e0ba605d1813a9156c852805a58c8f82002239d149c85ae462b23ffd37d6880f04030202c11d604780df6a1aa11aa48d53435523559194c06540655832b80cb00ce2067b8341c1a46069c06ab8358c19840cdf033f01a081a1c06940685834881a6e0674068b0332c12fc84be4df707031166e0b3606312705116be0ba705d3012c0174604a644e50707516960c8e05a102ad80a6492e10547813a02bb429391ffc0fff45ad2323d0a50056a427522b982ad429390b5c8b6e44a3828bc0a648520051f096382d723ffd0b589c0005b72251c0b8c0aee42ba222ad15b6857c08dd0a4e42d7231591ffe8b5f025802578094c9bf2464702d080a6492e102740aeb85272315918c48a432877060a2ae10c4a43051b3782d726d6437c48ca6033901aa0097c862445d31a81862b219480ccc0d23034e0355c37701bd8062526e70bd5410010b5c8fff46a92354d0d5486540655832b80d280d37033a034580b58897e425f26f0410268962021202db90b8c055a35150400462b23ffd105e0832057522bb915b68c12220d04004473a29390b5c8c5647ffa1670166e08f746312290837388d5246a9a1aa90ca80cab065701a081a1606740299225f9097c8a2f44a38251833682dba0c488c2b35030a4e462b23ffd1dc4152d43392339919ce867446530195019560cae06ab81a081a160d3703550189118948c12060b9b168200216b91ffe9b590d8822d9c3470097e425f22e9812c40ba3031221aa11aa48d534653019501956065203330348c1aae0694069b8204d105e08320db1016b115d48aee456da3048cac4239d149c8fff42ce02cdc31ba08f74951a2908cb14100111ce8a4e42d7231591ffe853c029f03e0c10140b630d9ba1aa11aa48d534355232980ca80cab0657019981aae0cdf034a0342c0ce8097e42532305c0aec85744483813a0166e69b6149c8c5647ffa189118948c12060b86c8c094c097e43392339919ce8ca6032a032ac1aae06820685834dcd8b4293918ac8fff466f2337d0ce08ca6032a032ac1aae0d0a069b0341818c48c8b0645014c90b58859c145f040042d726b1135f81a81435421aa9194c0cae032901a700ce80d1605b7225f9097c85c60252015690848204e080088e742d7231591ffe8c0603020302816c418e24ce701aa11aa48d534355225f9097c8ca6032a032ac195c065203330336819be067e034a0342c1a6e0d160d642167011ee9ad60409a6b4d08480b4b156d04004417820c82bb41001149c84a64409a10880848084602ad2247915cc052809d504004473a2939353a3ffe080088e745272293d0b5c8c5647ffa6a290c040c06030201dc81ece0f8603f103f3816c407884c7123e59335419ce0354235491aa6875a44bf232980ca80cab04998199819be06940685834dc35280fa3459b016b115d68574420c0129908a804e8047ba1238299421f8112486c046c32359c1ae406fc070f0383c2032683a1ffe9a690d40a1aa11aa68ca60655834dc34d6639211ce8a4e42d7231591ffe8c4a4d23a182818240c1702ce02db90d388d3b4653032ac1a060684066783568aaac23dd2aa4318a1ffc18001aa708e742d723ffd166c1a474354235490d548d56465301950195c06580329019980d18069c066101a380d2806740665855d8157c0b6e44bf2251c0c1405c605c50129015dc8aca424108ab82d7231591ffe862446252182818240b6e434e234ed194c0cab034d0356824b616b20ce89a2f4657030480d54312a0b5c84be4ce0a2e98afec31590ce486744653032b81aae06aa0631230ac31242b680ad80f924d100f9f843d01108209415088e1c38791ace0d8e087e10da8365247d01b2e86cc435b035c81bf60e22341d0fff459b02b4c5adc29d91ace1b9220d44b221b5e06da2a2904014527a29b820328e1e43882359c0d6c0dbb06b58279908b0104a1acc86b846b3835c81c140dfe08350c0382002239d149c85ae462b23ffd339c097e425f2250c33a08ca6034201a680d5018e203122312916dc8c12069d234ed1a7c865406558196019b60ccf06ad032bc18c48813464583228108c04220299216b1123c090a11ef05ae434e18a782d7219c90ce88ca6065701a700d5418e216dd060a025103129323e25fa0a2c318a336e10021a7c8813432c0caf8339219d1194c0cae032901998c1bc25f9097c894304b108138305031290d508d564653019600ca4066632c717f90d3505ae4ccea3298198c06a80c7102db91a768d3e465581960c55416b91ffc558e0b5c8652033301a702aec8b6e4665a63890cb0355a0d308d32465301950198c0ca70667157682d726565194c0652033301a702aec8b6e46652645ca654632c5af410010b5c8fff449b024dc1d84076a076d03b881d348ee744bda19c919ce86744653032ac195c0d37066501aa811bc8c4a44510304815ce161e0b591965061f858282340b06845108de86659576862b2355c1ac60c8f18c50d5a4409a32ac655419503354148063143ff8ab442d08951c18484f14291c63b454c42fdc3c0a0802841a041b04f2855f8acf838821ad823d0480a23d0485a206834ee10fc056c0601a383d1ae40d861125099e4c770c03834e2624869dc387863b4649c2734100516bc8a7e02a001ee117d4642e08e88c57443f015b018068e0a4705a359c1ad406ca06f1861cd165e0b330ad10a7644d5098b842d8813852309028527a315d1b940e0b053b219285ff4192853b446f433a4223d1c1e8d721b0d105f4b2301ad81bf6419e195c19d20ad8087e0ad1099e480ca46106d9463d8278463e070f4277d14ec8a4709cd12e50981056c043f151c8a8204c282d722379198c8cca4665a3298195c0658034e034581aac0b6e45db02ad90ba418920df88d67036a04c2836f235a81b54130a17d40ad6180705ae462b2181056dc4bc4705c1001312818a208dd0fff45ada2d692c2c18de465315cc85ada63745ad416b918ac8c0606038c478b140fff87ffa1670166e587a150c2ade1c148e0b43832359c1ad406b606db81b781c3409e24627a30e827343459195c332a31801702318e0ab64c530ab787ffa34490d148ca60655819981a6e61d20df88dfb46b381ad81c140710080c86008527a36dc1b7c09fe44ffa28384e5c16b916dc869c469da34f9194c0cab032c03318199e0caf2aed08bf11ef0faf16dd0400446f211b90830084710270fff45698625030d28d12434523459194c0cab0657019981a6e0cca30e9065246552329819560ccf30ef0a4f45af214e830e686ca46cba359c0d6c0db20705037ec1f34856c043f02fa830f2899e4601a172009880f7303ec05c0843f02fa84cfc3ffd198c069a0bdd8b5b823a2293d125e0932120506664653033182fb088a611bd089f11ef040047ffa2b4cafbc293d0d8086c246b3835bc1c3c06e6300308e74527231591ffe84be4c238339919ce8674447ba195019560cae03410342c1a6e0cca0299211b9145e848c063d85ac84dd81378781c239d149c84be4673a19d119560cae0685833280a64890611bd0a4e426f012f90ce88cae0665157682002239d149c85ae47ffa5f61194c065203330358c102688f7444f823790cc88cca4bf5a32ac195c05d205d1034dc0ce805ac425f2167814a60c8f25470b5e45e9217012976380a08c0204e194c0cc611bd0daf036d14cb8c068293909bc094229950672433a23298195c0652033303328bf84240918ec8c3605a38c9782b50b5a880c8a768655834882b542409110e249e1ace1b020d3496264653069c84e509d2835423559194c0658032901998199608de4a9c846e85272141814161d3a08008a4e4663a33290ca80cae066f819d01a2c04be44bda156909bc0832094d0fff456987c68527a28c808b4279a08008a4e4663033780ce408de425f225ed105e5ef208008a4e46aba35690d5c8ca6065581960198c0cde0339032a819a408de4237212f912f6882f0a9c8137825344a645ad43ffd0d50962d1aa70c5647ffa2cd816b6869a469ba329819560d5706a98189118948c2b06090c628200a11d1149e8ffe03f621fc11fc48fe343f923f991fce87f447f523fad0fec8fee47f7a59c11266176e0779a1df80f000eef038d01cd81dfc8efa03bb23bad15b416460bbc241a90df88dfb46ff2359c0d6c0d720360036381b2e06b8044921121218e0412422c10b08bb883bdd163c118209b28539c232659c60b5c8c564b470fff87ff03eb908e88b5e47ffa2d282ea4950c05e782f281e54879e472301cf81f260f9707a9017010df88dfb46ff2359c0d6c0d7206c7037b81b2e06b82e0d0c5747ef25bd82e961749463785bdc7cbc391915b45b9e18ae9745463905bdc7c9c11d116bc8c56462ba3ffd2e348b2f02cc031ac1e5e87c847a123f6d15b4164e09de83f690b8087f844a983fc909848ff3436a21fe91ace0d66038505c08187c0fb34617831191fbe8c1203ff031891ff60b4207fd01fb90ff80ff71fed047445af23ffd169416f7079521e791ea4164e09de8170112a604c2436a21b591ace0d6f06b301b281be417020593011c926bc42ba0800840142bd0233825c208df444f0116015d4841245471384856d16d98200a11d116bc844c044d03a381d2c0e6f446fa36391b248d6706b781bf00dac4e420802847445af221a81cae0e5f071d222490d808d8346b381ad80df80dab27210c574b5f85b5118dc16812d2b047445af2315d2d828510051181ec01e4c968102e021eb112a60c2f0261231191b548c0f06b501b78278459182c945ace080286fc46ff2359c1ae406c0036a01ae01124844844c1a4b1826142d790b808f3f49de85aa4130684c2425a0172821b44ebe0da88dab46d72359c0d6c0d7206bd81b280dd40e1e06c18372c1bbc101904492112118048c0348638423884ec16b918ac8c5747ffa18e01f6e964606178311918240c6245a10323d0bec0ba205ffa442d157c0bda02b80ac7862ba2c7827c21677431c03cd90f48950404670537c954c59cd1e7488ce09de84728a8984d9420324cf216bc8c5647ff01c580e640eaf03a903ac81d668eb603a8253e40e9c8ea243aa22b682c9c05c044a9813090da88dab46b381ad81c0e0e1e03830406418048c0345ed042380bf48c872af106fc46ff2359c1ae44e2216bc8c5745eb817b05ffc43c4875c100515b40bcf08c1022492154104a1ffe963c059b0b5b869ba32ac0d1458621acc8d6b435c2359c0d6c0d72070501c401bfc419e1a74865403440aa38653032ac1a6e0b5b45ad22cec1674587a080085ae434d234dd194c0cab032901a28afd4239d18ac8fff43330355c8e6c35a835a4150855bc291c53b458047ffc2a7855b431591ffe869c469da32981956069a06ad1604862b23ffd1a24868a4653032ac1aae0d3705ada2d691674441a16b6927d16b50c564adc0fff831221949194c1aa22be60b6e45db02ad9156e855005438813854302ee855bc2a18adf4293d0df88dfb46b381ad80dc80d9708a58a768200216b91ffe8b3602a10470d16b68a7b055f21a69194c1a32149c8f37428307508473a31591ffe869c469da32981956069a06678356816b68b5a459d82ce88e6c10011ffe8cc6068901a6808dc8ab245ada2d69108e12994551a33390ca81a22149c8c5647ffa193817740ab7468921a291a2c8ca60655832b81aae0d37035502d6d16b48624459d125b8a3588138527a284813f4937d08bca55b46df4555852743ff80ce40d4204bba12f9128e2efe0ca834fe0b5c8d574acc0d5a855f0ac78653032ac0ce40d3b05b721778aa14293d143418aa149e8c57450d11158a4e1019852b0296c14c412be4a358355d0d5c8ca6032c0331819a455da0d34957d1a6f0fff42c5074e8653032ac0ca406660332157686312304831f4100111ce88de42372228808a454d6182e129a172417021bd68d671c2f0a4e4a9801d39140e3bae0ce40d420a6502efc4bf4211825f42db9177e869c46530d4285272145008a00532446d2274913d4272a198e86540cfd0a27131f08f74631228bc148414ca149e8fff45a502858184c062a4386235a80dbc0dea037d0279922ce0af3451905a084a3897e84a3854f512ee84f4139505ae44a38274d0b8425fa080088e74451811401026845e11ef150f18ed0b3a0c7d152a149d0a4e4503028283a8410010b5c89372a4b0a0b05050eb785272304c145418fa080085ae449b025dc3ae44064964435a870fc31d90b8093ad0e2114b9159f0d671acd0d721c450d67037e12d48527a238d0a7011c2131426ce149e8a1729cf0466160d13111c1709024711235c836643ff80fc08efa45e787c88a82100b8473211c9115e4712149e86d4436b24ae51ace0d6f024c035980d940d9229ab0ffe1f5d0ffe03a721d51179e3ace1ad436fe1b2411ca149c8bdf028b0992862ba18a918a68c22225105ae462b217a817ac0ac71f3f06ec43772359c1ade0d66036503648229653561acc8d6b46b381ad81b1c0d9708a584728a620c5785f98c7689b78b3e8200a11d108e488e64465011981204845608250e1748b1930e84c509b28a6305ae86ab8c6287ffa1628757425f90ba025de0c900c930b050d5a257d0a4f428601309228c93290dad08a712170d670df9118420330c0346f1a35a8705c4c1c69bc461070bc24791484318a08e88a4f448f8248853b44af85adc172827842d7918ae8c2303081061823a2293d121c091314ed0c5743152314d22c286100324037ed18ec86b60e21062a48b0a3098184606fc46b38367c0da804ac0985148b470ba386d1ace0d6f06b301bf0a37c2d7918ae8c5348b0a1920175606fc46fd2359c1ad406d403820402c2fd4239d149c8c564655232ac199e0d5a047ba31890a280a3e28d70474462ba2cbc16642bbe0dac4bc217d685ca09850d6a1b550a4e4329232a9194c0cab034203568a12425a8187427ea16bc8d9f036a0382809848bfe42e504ac896507068200a26d9084c26ce0802944e09b52385d0e1c8d6706b9035981b26511e080286fc46ff2359c1ae40d8e035c011c911cc88cb24ff06724673232980ca80cf7033f027284e9c204d194c194a145414ca186e31da1956339e0c7c8d36432a0d5f85f9817e025c43189237c1a6a149c895b051d82939144e094204bba19c919ce8ca606558355c1a1612be0a6504014527a315d1ffc140c07e9839681ec60fcb049984f3d193c0650063b238790e208e2246b381ad81ae40d8e06b581b30982c100508e88a4f465183d5c27f4886a04358395c1cbe093304e3811190d808d8346b381ad80df84d12149e939509ab0314d12660a4f45af2315d279e8bd702f602dd818d409c709ef22ff913ce0e0a43832359c0d6c06ca038501b2025fc18820df8923d46b3922c8527a2d7918ae939509e8a2f5c0bd807a245ff224cc0e0c93c4435b06c88527a24cc24a44c121ffc073645e7074887ff04f1c1dfc85e61de70ffe05e7017a03e5411d108e488e6446581190115e12871205040145af236391b248d6706b7835980dac12274261212d012d44b021434050a1e6f1019180713a31f6706b61bf70760461d8ed38527a2868142e3c0a08e88c5742880288c991411d1149e8c57459903abd1e8487e44499830ec119c04724583a36391ace37ae16bc8c57460583ad926ac18aa098489530b810d6f036b12a98613062a8501028ec29941950663c1b500d704aa619d6067a2693083e102704004215010b0409c293d0be80a36133d0c57437e237ed22788d67035b0385c0e200c534315230d8889c2eec98dc35a86c7c1ad86e5c2d7916de0c57463182f8c99642d7918a693580c550fff458987dc8388243690d6c47a218ae914605ff217d09524100511cc8472422b0232c209445846014308c1874170208028e1743872359c1ae40d6603650364c22964c1608028474422602268471c26184d1c38290e0c8d67035b038781c3445ba0d9486cc46b3835c81c2e0e2223530b5e42af22aed154c0552090b017011726300e1ffe85861f670fff42c307ac85af215791576854a25dd05fa17fd0d670233114c86b78e1b85272282814160a0603a923dad1e4c8c260459818a913c4870c46b506de85db8b6e8473a293918ac8a2b028b12758527228fc0a4049ea145614ca1ad40712190d04a216dd070e48bf119c856b02d790abc8abb454912ee86558664856b12c2892b12808947849a0260010062148386e24e04a02237c331a24ac456e16bc92ed25bd0e1e0383106787ff0350c1aa605e0188d0b970b8108e7462b24b5c7ffc35a86d9c489d255e130a0aa417021bb68dde435b035c80e0c0dae24650bdb0304063e89648706830f017e064bc28b831f410010b5c853e15b70b1a02af2100516344b361ffe8b361f350a9308250b3702ce1275893988f783762376d1ace06b6070f01c189644157924b40a96082508c2102706b61bb706b61b570c0348800c02841b12c18527a24c8087c224a0a90157a084c104a0b8084aa08250a4e462b23ffd19340c9b18c50474436a21b591ace0d6f03650364822960902446504728200a2d790950094f02e0225ac20941005244e84c2425a025482094444863b416b918ac8b6605b38c62868923459194c0cae03330332811ce88de42372241c091823de11ee859e18c50bc705e105c086b5841286b3235ad1ace06b6070b81c408b741ad81b2e452e080286ca46cba359c0d6c0d8e06b5823991164104a1ace1b2a1ffe8b4305a10239d18ac8fff459d82ce811ee8c62466921960357421dc481449a008e49256446381b29224a0d67070b916e86c72364d1ace0d72070f01c388b74293d16bc89c60913a1309180484aa245b0c8a18c50b5e455da1579154e45be08e8847244732231c88f4100508e886fc46fda37f91ace06b606b9036381b2e06b8023922399115e08b204812231c2094320c28e42d790da80e0a24650401437e237f91ace0d7206c701b500d7008e64261210702094300d18049227426121728175c170208028d8e036a011c9109e0a4f44e3098384998a4f86b381ad81b1c06ec06cb82aed2296042808e50abb42af23009180685d605c985c08200a38290e0c8d67035b035980d9406c806ed91f78200a1bf11bf68dfe46b381ad81ae40d8e03760365c0d7047de08028e1e4388238891ace06b606b9036380dd80d6b0366015790824914b23d30d671c150401470ba386d0e1c8d6706b7835c81acc06ee06c990ad841d08e68200a1b201bb6047242140abb870521c191ace06b6037e038781c34451a11ce8c5647ffa34490d148ca60655819981aae0d3708e582d6d16b4859c059b823dd0b44318a11ce8a4e47ffa24a8125623de196c0d12236108ca12050fff459b02d6d158e91011a6d0ca61aaf0cae0d550b5e42eb0aaa834a2195069b4293d17ee108e02930a768689a195034a4271c527c32ac69bc2ac90ab08bbe10bd0401423a21160115c455216bc917518af0401423a238790e208e2246b381ad81ae40d8e06b581b308c44100508e88e1743872359c1ae40d6603650364c8c44100508e886fc46fda37f91ace06b606b9036381b2e06b8023922399082488ca228f0d671c3d0a960abd04660553011c9214a2aee1ae4046621470a4f452582d1c493c2d790c548c534611912783152314d186c061c063b2307c2e0415282e042d7918ae862a4629a18401846110e18ed0c57430803208579c451462bc359c0d94452e16bc862a4629a308c88b414c9147e23de08028474423922399119408af04590240908248d97435b0d6b870f244951ace08ca06c70472823a2293d125c0498120504561205111d18af0e0a43832359c0d6c0e1e070d018a918a6861022510c57437e237ed1ace06b607050385c0e200bfe43152314d0c20446e18ae8e0a43832359c0d6c06fc070f0386888ac30d863b418702e0417c82e0411d11c3c8e2246b3835c81b1c06cc221b08af12050c53488d0192063b42d790c548c53460f82eac2e0418a922240c7e18ed0b5e43152314d1724061a0b810902445788e6862b23ffd0d2c0d57057da2d08631419500d282baa0b382baa195634aa0ca81a3a16bc8c5742f902f9c830c100508e88e1e47112359c1ae406c00366011211124884b218b04014707a42fd1ae4084b06c304488200a11d11c1487064707a359c0d6c0d7206b301b280d900d86219d047446bf0360c0890849008890401423a238790e208e2246b381ad81ae406c006c7035ac0d98044844492104908340877046fa1240481411d111960442046fa243c48142d0c47bc300d211c300a08e88e0a43832383d1ace06b606b901b280d900d86046fa11211124890f02210902843b8237d08c8240a082488e6441d055e8200a1068106e08e642af236491ade1bba1b2611ca08e888cb02210237d115c240a149e8c57484aa17e018ec844446418291853b42d790b808b9302af22ae9163c2aae17ce31da16bc8c5745f902fcc0b808be318ed0a4e4513825084c9c100520e686b606b5837ec20f08e0f46b903618089088924443010f020942d7918068c0245f302fc82e0411d11b060d97022422249110e087b12050a4e44dd905285af217901786170216bc8c574601a300917cc05f402e0217e063b411d1149e8d8306cb8372c0e0c044844492300d10f604cc04812248c53b429391476095b134704004473a1f081f8640de08028b5e44a7812a0801c35c86ff410051c3c871046b381ad80da80d6b02612260d129e04b4082504004473a3d381eb60813447ba32a91956333e08e88a4f462ba1b511b548dab46b3835a80d6c06ca036d038781b660d8306e58405420320a7642920292812048c76443d817d0088c89aa133d0a4f462ba327c194431da08e88a4f462ba1468146c0a660481231d9110e0bf3136f040145af213091306894f02540259812ce05c04209237f91ae41ae2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20773 24868 == pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20773 24868 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b42 b68 b72 b103

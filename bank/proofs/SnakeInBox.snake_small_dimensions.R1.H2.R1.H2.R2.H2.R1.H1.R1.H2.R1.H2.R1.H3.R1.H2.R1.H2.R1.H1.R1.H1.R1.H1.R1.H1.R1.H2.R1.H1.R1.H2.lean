import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (leaf 40133852274697) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 26939175854093) (.fork (leaf 26939175854089) (leaf 44531361898505))) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 82209907356971112272592904))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 48932092846103) (.fork (leaf 48932092846101) (leaf 48932092846089)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 128104984289417))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 131404458746023)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 92487031319406406334308370))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325255864341) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65424767508519))) (.fork (leaf 34638307680279) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968418983) (leaf 105015642742935)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119311039013001)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109789777520525452)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 53331750395921) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178546321)) (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))))) (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653084887) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010329681)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313297) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 65427854778423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4489633)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407767)) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4473319)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 131953073193006)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b0b2d85d1415e61ef30bd5833ac2bd60b350b4f823842dc21f030ad68550415b615db0bed8267c2db61ddb0fed8589c114e08c713788b4c43b3d31a98b0182ff417b93ea98570855042fb61fdb0ffe8240c118e0bdc9154c80042a813ca98ea28559259532e4904cf4d2a62f2224a98f8887922715309ed0f244a2a63e5230a98f76898a2415317ab04358bca615e615f30ac58242c143633298f8e85c747a531d89066882b443e520bc90f244a4a63bb616bb1070484a62c4e0a529f14c5b6c15752e298b7682bb44c531d890f2982db43ada22298f2485b4c3f1617f30aad490a62aca09530fff85c7410360af30eb587a6c2fea1ff5066182144179e09c3055c85acc3c460c33042189d8263931fa904b2487263ada16d29f64c78cc5d9309b30b694db262d920af10aa04eb26193a1e7b0ae38dd2245930c010ea38231c2db61fdb0b9d879ec2fb61589042c8bd262f8215409ba4c2c8c1a462949042c832f416fa0bdc9ea4c30042e761e7b04c482e84529315650adc87e6242930bdd040c821c25c9309650f2987ffc3f521e6d1e588e2c43e3a0c1b0f7982bac7093169b05268c1262c661e429024c5b6c3bb6173b064385aec136a20e10bd082622471309b50ada8348c16461d7d045e82f7253130c010ae382f1c2db61ddb056d82aec3e7616871c844ca2618021d470ba38231c2db61ddb0fed85cec190e16bb0bed8e4225e130c010b938229c194e16db0eed87f6c2e760c870aed87aec721315b50aa0883844ee121098b6d8571a7c130ced1f388ee042e3926098600825943ca61e7304b9855cc2da60cdf052d8596c15e61ef30bd5833ac2bd626f10b1382c9c2db61fdb056d832ec53e20c61059a885442d3d29f184c48562418e20a310f66820742c9926f18b298294c2b460ae30526820742d992cf186008589c1a4e0b270b6d82f6c3fb60adb0f43832ec670127718fe08562276e30c010f9d85a1c46e309890bd0826d25ae315c705e385b6c3bb61d470b938249c55413e71867685fd25ce30adb0aed85f6c2db61ddb0fed8589c114e08c715504d1c615b615db0bed85b6c3bb61fdb1fd8c589c114e08c7169849ec63b121e530bd5821ac15e615f30ac58296c143626b10f8e85c744363156d04b68bac63c9236b18af685b4a4d631d8904b2876a417521e489158c7bb42da53cb18f36832443e3a20b10aba4e2c63cda1f1d04ba882c646820c1a9f98c2bcc14b52f31857587bcc183527318f3282252766315f3050d4acc618020b890bd882ec457c12d31864e8834412a52531860082e242e4e08a7065385b6c3bb61fdb0b9d8576c3d7635d09918c300417121627059385b6c3fb60adb055d832ec6ba12031860082e243a8e1747046385b6c3bb61fdb0b9d85aec2fb635d184c4856242a821ef119b04c7462f9a1eb490e8c30b45da13ed18b6d85c9a5da309650ab28f9443f520b39055c87ae4179e1d4f04288324456a208d09468c7f6c2be22d809068c594c14a60913058989d461866176305ee4ad462c161e0b057987bcc3ad6166b0ffa85fb42ae929518af98242a62a326c106194854611c23a509f28c55946f422a51047988b0274a316e10aa04a94618023f910ea385d1c118e16db0eed87f6c2e7616bb0bed89b827f230c011df08ca4467221e231ec88571a67230c0112c88f6462db60adb1970855024b230c010b138267c165a0d2d066f85a7c554216e104538f7842a8132919a488ec443c453c918b6d82aec41c1349186008571c178e16db0eed82b6c15761f3b0aa08838445c13b119c888838415761ebb0b6d87f6c2c4e0ca71d504e4461802099f05968337c48222aa10b938229c194e16db0eed87f6c2e7615db0f5d89f8248230c010b1382c9c2db61fdb056d82aec197627e191708550277c335e111604af862d92154111f0c5aec7bc31ddb0aed4b7862e7609889af0c300470c21627059385b6c3fb60adb055d832ec4dc31541107088b8465c316e11e5048b86171209890ac4876c42d92099f0f78828b43b3d20e185c48559410d20c690b6449d861466174311b08753a66c31db10b6448d863b1209650f2987ea411720c910eba829ac2cd60af30f798562c14b61e0b060d85b4c11a21e730f7687e4448c338c1058e4e186193a1653052987cf417ba0b131a604de861712156504a98ca8410d20c690f8a85b24157616bb0f5d85b6c3bb61fdb0ae38589c2e8e0ca71a104ea8645822aa198108254a6543392104708f2862d3e0d2d04cf4d28612a615c705e385b6c3bb61d470b938249c678137218489830ca4e430c9d05f687e1c2c4e0a8d05298550c6a430b1305ee494862a860bdc9c90cb30412a609890b9d87cec197616db0eed87f6c3a8e172705e382c9c7c0234219ae08788c79820cdf1810c294c5f823fc18fd9830ca5f830c9d0b298294c2ec6157d05ee4cf062ca623c196e082ccc18652dc19f60832726b830c9d04a98eb0418663cc1066f8fb062ca60a530f9e89b063c260bdc9d60c254c166616531160c337c79830b2d04cf4b3062be234c18ecf828b4133d38c185b68792251831e5304f58296c2d9a2f41857685b4a6e831ef305758593276830af3040d4ad063a860bdc99a0c22443c9123418f79859aa7a830ad10b3587bcc3c15254185d087e62728316eb0af9879aa62830b890ab28327412a616c9061482ec4112a1fb9053985f0c3cca157d05be82a1270830c9d04a98550c16862c809fc0c5bb43c912f8185918d6041a4527818b7885b227703081b0579875aa670315410ac487f042b692d81865d826226b030c9d04a98770c17860bdd04a1830ca7d030c9d0f0185ff417b92681864e8254c16460d230ea185d0c59030bdd1a40c570c186524818400876243ffe091f0aaf829fc66012f0186008327417d217e91c004ac063fb608c69980c26043c9209f31680c57cc17153501867e8220c19060cdf0b4f87cb42e693e018ab28254c16e61f7306194e80618020c9d042c87e6417d217e9064c82a6470030bdd1400c5504600308c71000c7f6c2fb5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df30bf982aac3b360bcb04b58236c2fca0b590bba834cc2f0a173d0eb14e6d612ca089d0b04858c43c6217e5055587bcc169615cb05ad82d641a660d3d0af44d2d6113a1e5304f68c994163a1d6d0b6987b0c2f661fd905068acd62ff21e7d050948cd63cf617db135c4b4d610021d8904b2822743ca60cad17ca8cb542e220891136a82bcc1816160b0ead833442ec209210f108fb543c921d8b05c585e2c3f161ef30af9877cc2fe6082b068d87b2c2ab60c590aec82f643aca1da51fa28f3127dab096504f6856945c4926d586798562c12962514996ac20043b120965044e8794c11a2160b0f058242c15e61ef30af9833cc2b160ccb0fe58246c14b60c4b0b3582d6c10b60c59104a856943aca0b650ed28fd143c9217c90b698fde412ba16c305ec834642cfa17bd04c08564c3d823f958b1985dd25f2b08010ec4822743ca60c9104688582c3c160af30f798562c12961fcb05d5875ac14b60cdb062582d2c2b96166b05ad8fa14163a1d6d05b68fd142da61e490f618d612412b089d0f29889942fb20c7d0f61825742da60c430eb682c7413ea0b74928ac20043b120965064885c44112209810f24827b42b4a0ca90f9088992442b08010ec4825942c160beb066882344155a0c090b888224414c209810b79827cc3de615f30aa582e2c74ca1e4892f2c200412ca1f651e3c8296c2cb61e5b04ad82bcc3de615f30ef98582c105609f30f658334411a20c910b8883164130209210aec4dd9610021d8904b28206c2c360af30ef9833cc2b16094b06858334411a217110448826043c921e211d32c27b42b4a0ca89932c27b419512265866587f2c50492c658ab285d0c3e4a0ad89c32c8a642e3928658b8e8ee9410361ec30579875ac141927a58eed82f1a774b1e531b52887246b4923a584a987b4c128636c49ad2c22746d4a3c79058e8206c15e61d6b048d8b2926d4b089d0b2d8796c3de615f305b58346c594b2d8505064d29610021d890bc88764413020cf304f982bcc2be6160b05c58cd0415a1332585df82cb4147d3d258af7828b417dd3525862585f224a4b2b410f114e4961802158904c4876c413e215409712c889419513625860082e242fa21fd10f444c8962ee20ca89112c552c3a961ef30ef982b2c18562825862c85762604b0abb0f5d85b6c3fb6162706538b4c2778b0c9d0ada826d4186a083514c482f74117a0b229ce2c5f9c145a1de698e2c78fc145a0abe9f62c77bc145a17ee9b62c5f0c3c4526c58b6d857c45bc12ac59f148589a658b15b90ab248b1617b60d269e62c5b0c598b16d31fbc82572498b1d8904b28794c184a0a2511144fd1612ca15a50ed2898a24e8b0c250bf24ed1614b21d5895a2c762412ca1e530462833142fc9354584b28794c2fda1eed0b69828942c863f790eaa85dd24c8b08a10ffa4e916164e28d119184c9163f1a0d329122cd114788b0cad0b96822fa688b0c77059687dda708b15f30f454a116184a1f110eac48116113a1e5304c18560c181927858acb85cb43dad2b85865b82cb43dad23858685877cc2c352d858b61825726b0b1fd9050685ecc19521f210b3e87f527d0b1d8904b28794c2fda09ed0f76879242da616250be48590c7ef20b590bba834cc2b8216790af44bc162c16090b0579857cc2b161e8b1ef448c1642a20c009e82c76243ca617290af685c242da63f31054548416137a0bdc9f02c20043b12081b050d8586c15e615f30ef9833cc2b161e8b068585c243e1217290f24858c413922ed89bfccabe47592157b0b6d8776c47f3172705e389a025bf309ed1c604d7e63ffe0c9b042d827f4132531f9842c887e62fd20bdc9f7cc5af417b92ef98ec48f5e43ca526f984bd8ebe613b60cfa957cca52465f333b9042c48be612ca0c91045c82b4269f3083505ee493e63c7a1e429c7cc22443ea215f50aba483e611220ad09fbcc310c3b460d329bbcc99e4178d27798b12834ca76f30801044e826543d1923798676828fa7af3096d0ab6888a26af317f30fc5495e6190e168714bcc5b6c3bb6172705e38e9e25cf3157104c04d9e63bb61686933cc776c2af53a7985918e1041a45327985ee830642a813c7984b28794c3ce609730b694e1e617121e7b0ebd85b6c17b60abb045d883842d921ef104c44cee618020c9d0bf482fa46b730bdd04cc855027373160b068582bcc3be60a5b0b0d8a7a43e3926b986008a52410b216990ff48550279730c010f70833842a8124b985c48559412a60bed0f62827143a9217490b3482252767309530b298b9c447821e229e9cc200415a20cd1066082c84130129398600855942d060917051b8263c2c3e1e5f043f833fc2dfe0b450f70833842a820adb0aed85f6c2db61ddb0fed8589c114e08c7067685afc2d5a2d309eecc582c15162f689aecc22743ffe086b064d87cd4166a0c3d0f7e4bb6613020b210fa849b661906160e9d6cc200412ca089d0fff83254152a1e9504ca8239c15ce0b570fab8283c15de1f9f052f8597c2abe0b5f0baf85c04133a179d1eb485edc2f5226e917cc8c1643e3a171d122c8d4042f560c6b0579877cc2b16098b1ef44916612ca084504418337a60b30a1b0af9821ac6a012f99860089a642e3a0a1b0af9821ac166a169f0f70833844c321541056d8576c2db61ddb0ae38229c48512699964c8562c15e6081b114cc7c7413da30a8964cc259441320af30b0582a2c10362be8904cc7c2c14b61d8914f487c7418360a1b0f79857cc2cd61e8b04f6833b43c92211904e4855d242330965068487c243b0a0cf0930cc30047c0208a70eed8576c3dc21540960cca5443d15341984b285eac10d60c6b0579857cc3be6158b04858286c13162be98f8e8f7a43dca3d289ef4c76243e1217090ee48e7a62e521e4894f4c76243ca609ed0f768bba63c92176d0b6949ba612ca1e530f39825cc2bca1de50b698d3a614b6155b057985fcc2c160a8b0fc58bda63e12170913b4c762419a20ad10594827243c913d698600825942aca1e531654859cc3ce609730ab985b4c19be) (ReplayFast.packedGroup 6 0x3863844e8562c12960a2b0eb58246c14b6095d05c8833443c16090b068587bcc2be61df30585824ac2cd60b5b042d8586c5a4536a38f3d85b6c15f53aa3905182e6255471fff059f4ca8e2aca1d450ef08216470f21d7b063482f6c117609889051c5b6c3cf53f238f3d8bc8e2db617fa9b91c25943ca61ea50eb885f94195208251b584b48e3b121e531c118564c64461e4904f682c743ada16d30f598278c2f7231829911c25943ca60b6d0fe282c747ef222b09c11c2274147a1fdd061e8e60c5f871d8904b2879243d6209ed0ebc82de42f721d650eb8832a24b8708010ec485594113a1e530fff87c8c11460aa3064b85cdc3e3e157f0f4e82e742ea609ff0fef82ddc2b7e15af0adc8320c3bc21d4513c187bcc16161d8b04958a10c15e6094b05d5875ac3d3609c31121879243f2209ed050687f54140231829121c25943d921fc51c3c825e415d208589421c7ffc3e36179b19c14fe0e10021f410ba0875e24f071fff044d87e6c670709fd0ac948e0e100209810bb0833cc15e60c0a9cc1c2db41122177498c1c20043b1209650f2487ac413da1579050687594114232649e41c792459070af30ac54d20e13022f5d119e4e20e12ca1643051287562410708010b058a5f415e616e918ee4ec0e10a225e5110a82bcc6ed93d038527832b4156d350385bf832b42ced3903866f832b42f6d31038b1f82cb416fd3e0384288eff25c0709530b298294c3ec637209501c792416da17c904258592c15e61df3066582f2c44f930038ac585e2c15e61df304e587b2c44f93bfd9bb28b4d257fb080104b28227416d21ef7047b85f143cf139fd840082274152a1e950ea7832442ae936fd864387a1c2db60bdb056d82aec117620e117be4d3f615b615db0b6d8776c2e7616bb1fbec838413112f7d860082e24131215890f78857c42d921db10aa04b5f62c4e3c911d22495f62b4e172d0ef34a5f62c161e0b057987bcc199615cb113e499f62c7e172d0b3b4a9f6133e172d0bdb489f614b215589e3ec796c78f12c7d8ab282d1410b22aa1143ec8b143af5307d8400876243ca6160b0f058342c15e61ef30ef9833cc2b160a5b0625859ac2c3609811e3c82c742e221eed04f685dd42da61e49049988af6116217c89e5ec2274193a1e5304a98210c2e861d43061982f742d6609bd0b69825743ada15550bba48cf610021d890568833442e2208910fc88cc02627b0c010b5087a841a712e3d8b6d8751a6c7b1f910468498f67da23e009d1ec7c7453d2171c991ec25942bca34e91e3c4b0f610021d89040d8586c15e61df306798562c1a1609810f248344415a12bdd8b8e8342447bb3845050d4f776112217c896eec2b4419a217111a524e77615e60a5b1e3c4c77619e6098090eec342c5e0a1df30b0d85c724dbb0ca905d285b4a55bb160b068582bcc3be60a5b0b0d8f1e470c938dd85c48559415521ea9044a4fd7676621f1c97aecac742c15375d9e3c87c724ebb1ddb04534ed762c4e0d270b6d82f6c15b61d4714ae4d5762c361f1c92aec558412c2087694aec75ec55f1315d8ec48562c129632650f244d9761002285d100e8260419a20b4104684f1761a16201d0ef9825cc3d5617e4942ec259419e609f30579857cc19561e5b1af64ee763d32171304424ce763e861e230ae382f1c2db61ddb056d8751c2af62af890cec327410f61e7b0ae3821643c460cbd050c4ca7618020b4704638276c3fb616fb0bed8fc742a81309d8abe8324a413b367905e34fc76180209390ed0878e24e3b17b904bc4ec7613022b1d8579833ca663b0a65049c48c761a660c1b0f7982d6a6a3b0c9d0f4c8c7e2723b23a505ee4a476113a1f6b048d85a3412ba09d5146049876178615c30acc4a8762da63f31040d4887612ca0b790f15824ac15e61ef3052d82aac6bd9201d84b28794c2c160d0b0579877cc14b61eab1e3c85b4c134a17e49af6cf1e42fc925ed8ea388b242db63d4898f6c7ffc11060b3e9f76c7ffc11060a830bef49bb618020c9d0b9d822ec2db60bdb056d875ec529208591476c5a643d3232789076c9e94124d3f6d85ed875ec4d71376d84008762412ca089d0f29833cc3e16158b04a587d2c3f961d6b048d85c6c17360a5b066d8d0b418361e1b0f7985fcc189615cb0b358566c16b609ab129688ab43c920c250be4886b42da61eed0ed287b0c2f6617e5050687f6414fa0ca10efc87c62435b089d0b2182d642eea0d330b3c82cf4189a1d629156c200412ca089d0f29827b42b4a32651e9685b4c144a164305ac85dd413820b3d04c08228477493d2d844e87b0c445a17b29296c7624113a1e530eb682db47e8a29e90b69879243d8617b31932888b6141a1fd905668acd2685b1d890f298e1945b9a3f4d067682c743ada0b6d1fa285b4c3c921ec30bd985d3464c92dcd8ec48794c3cda0b1d04f687bb43c9216d312628590c519a1df304b585dd42f1a0b8d0be4834cc3c9617f3046d4a3362c961f5b192285f227e9b08010ec4825943ca6380d0ad28759416ca16a50ed28fd143c920c130b6982c742c86250d0bba82dd415ea09f513868fc347f1a0a010b188230419e217c904848312c3de6168a9fc6c2004113a1fff04c088a34631a0d33049e825743aaa097d0ad5877f43de6089a98c6c22742eb61f5b0af9877cc3b560bcb0eaa82cf416b1228d844e827641a321d5904ae82f2c127a1df30fad834ca7e1b2575055687bcc2fd5270d840082274126a1f95042a8257413020d1904be494361002089d0f35825ac2ad615f30ef985fcc2e96164b0fad85f2c2f920d3305ac834f42cf23f749c06c20043b120965044e8794c696a1e4905b683094163a1eed0b698590c64ea25750f7982aac2fd617e505568bdd43cd6096b0ab5857cc3be617f30ba58592c3eb617cb0be4834cc16b20d3d053c8fdd62d8215e897bac2004113a177505ba87e5410aa09f504ae826041a321fd892bac2c2c189615cb0b3582d6c2f920b590bba834cc2b82167904d84c9d612ca39b50be48312c1496164b0f2587bcc2be6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89d0f298254c4f7615ef049f85cfc117e174f1c3285d0c4326081b060d830cc137a0af30f7985acc779527bb8f3687c7410360c1b050d82bcc3de615f306798562c12360a5b05ad87a2c5576293b05bb825dc6e752abb8ab28254c3b6e094f0f8485d0c43261731061982a64125e0a6504a28b4aa6e77089d0f298254c52761f770f5b85d0c43260c3304de85acc5989293b8400876243e121709049882cc46555263b84008762413a216d71a2d877847a352c3b84008762412ca1de11e5c82b6c2bb617db0b6d8776c3fb615c70b138229c118e265b11228eb6c13a215d10b6b8265c116e0d090f36855cc4a3526db8fc88bb2a75b70801044e8aa6c4eb62d5b054a85a543d2a08ef052f82d7c2e02179d0bdb89ba45f31275b85fb85a3c2f1e090f055b8c8f446352d5b98ad879b42bde093f0b9f8e0aa62b709650f8e824742ae62939152d4996e2aca0b451d9c4a96e193e0bff1c154896e15a2171104488e1aa68b70b2d0b96822dc132e1565118285d1415b615db0bed8d2842db61ddb0fed8589c114e08c71be54966e3a8e17470b6d8776c2c4e08a717014ba6e3e7a0bdc9b4dc5594460a17451a384aa6e10021d89040d8586c15e61df306798562c1a160ad1066885c4411221f9105c88792417ee08ef04c048c6e3cda1f1c9e8dc265c3e121e6d128dcfd743d15391b8ec485594113a0c9d0f2985eb43f5a0c6d0f8785e7c2f7e1e7f0b1f8c7ac2ce608f31f0082c74620608a7040d8586c71621ddb0579877cc3caa1747048d8342c12ba22f904de8ad043e9d31eb844e832746ed6091d040d8306c2c360af30f79877cc1236166b0685825d445f21e550fa7825743a8609bd18954ddae2aca3103133e828b4460a17451a38832fa5ad70d0b10ee877cc6ab9396b8f2487e4413da204490b5cf0ac7c013e6b84f687e44163a23850fa84e9ae3b12158b11558c57244d70c471e35c5b6c2c4d2c6b848d82bcc3e35246b8b8882b4270d708010ec48794c2da6285d052d8556c13020af30bf98582c3f16326306684b6ae3b12089d0ad882db4139217750eaa824f4187a17929b55c20043b120d310f188caae130222ab85388792279571e570477876dc568a0cab0b5587aac15e615f30ef9833cc3d160d0b1595c7c247a7217089195c269c195a16969695c2e643c721de90b2c4e4ae3ea209c90ad84c4ae17ba08c70fed85f6c7971362b8eb6834ca4c570c0104a987a845416313c9115c22443ea13c2b84538776c2bb63cb89215c2e441301382b956e8a72a505715b10f844c0ae2be6085a9015c25942f46082506994df2e2aca17451d9c4ef2e12360a5b05ad825742da61d6d1fbc4d72e2fca25cb8f0d85fcc135529cb866882e44467921cb8ac88fb2e2e2209809765c2e44587936cb8eda833d24d971f610aa04eb2e3fb60ca69565c5b6c3a8e25789165c55943d12091505444d32e2aca16450ef887a22519716590f1c4c32e2aca1d451b7e4fd2e12ca0bb50f9787e144b860801060082e242aca09530fff8e7cc14021d410b888aacc4b160a6d0b368285c3fae0a8f062f831fc2cfe1d7f0f3b82afc105e15df0adc875143bc22ff304678e8043cf616db056d8311c2a820c350af887f324b17298b17f9887ca53170c010ab282fb4741609e7056b87a7c3c1e0bdf041f87b7c2f9e09ef043b856e43a8a360b063087d8415a21541056d8576c2fb616db0eed87f6c3f0e15c704538231c7c023e0b05a782a344d013e0b84b285f144105360b97198bfcc169d3a0b920588912541716fb0f7d8276c3bb61f270663899ca48171de10f6b8802c5fe6174e9005c256441e53ff38f2185dd25fe708010ec4825942f8a20830b7488cf411a230030ba087e44540539f384008fbcc4706348290f9c7ffc45e53ef38fff8c6cc10c617a315598fdcc49e622f38b3f875dc2fbe1de11b99493ce6ce61e3f112287b5c41e71def15194fdce3b1209650f29832442f8a25b30b058342c15e61df30ac58296c3d56161b0b6985f9417660ba512304d9ce18c22a729339c23f411260c329539c22743ca60b9106688582c15e61d6b048d8296c12ba16d30bea87bb415860a0c93d9c3004193a09e7056b87a7c3c1e0bdf041f8faa24b67080105688588411a131b384008964c18c216210690890cc69662ab395518cace190616de9159c7ffc2cfe0c830aef4d2ce3c7e37330ef78d8cc448930b38f11820e411b13f338f1185d0c186537338ab287ffc2bfe1717049b82e3c1a3e1d5f047f875dc137e0c2f0b678751419722e339bc98e8026c671ed712198a8ca746734f90f5a4a8ce2aca15b90ea28567c664a343386878cb4a486709650f29832442f8a08d10b058782c1a160af30f79877cc2b160ccb0eb58296c18960b4b0ae5859ac16b61eab052c8e20c7d0a17e50b69876cc141932d38f9f830041712156504a98a14c142216110f088345c18ce166710a98954c3cf6097b0b6d8276c15f61727067d8d14a4aa70c9d14a482164153221f890a9c559412a61d4705a385d1c2db609db0eed823ec2df608a71a29cb19418660bc3198e4a14e6f260d3f0fe78e8042e9d2f93854c82f726f2715650f3d875ec70f216db05ed831a415b60abb18c94964e113a2263054e8a24a632708bb17be4864e193a0adb0aed85f6c2db61ddb0fed8571c114e08c71f0089492692709fb0bfd87ee43e09289385c885f546e260b1914b18ab8a6e27096505c885f5419a2160b0f058342c15e61ef30ef98562c12960ccb0515875ac14b60b0b05a58572c125615ab0b3582d6c2c360a590bdc8ef8c13d20c910be28d5143ab20b1d043a87fd277c7096517e187f1412f123e3860082e242aca1fd104188595c10ae1d450ef0822642f4a36250f828bc8c2e752ae38ec48259419a2160b0f058342c15e61ef30ef987fcc2b16094b052d82d2c12561eab05508dc8c13d21e490fe2825e417f217e49cb1c2fa42a81296384b285f1445f21e0b100e87bcc3ada164305ad834ca64c715910f244898e70c60af30b058d18e17220cd09231c278c2da5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b13178216a723f1e530f3687c7410360a1b0579857cc14b6085b05c985e4c2dc60ba30b694b07e1312392513c04907e3be226ed04c44a07e19da0bd50b664807e3a8e08c70b6d87f6c466927ef856d8576c2fb616db0eed87f6c2b8e08a7046389a0273df08010ec482594113a1e53116b82d347cde0881064087f8410221f510b058782c12160d0b057987bcc2be61df3048d8296c2b36086b042d8586c514e1f1d0b8e825743cda1d6d057e85b4c13662aae9f37c2004113a352f054085a0444de346f0b8e489be113a3baf0f8e8d1be10360a1b0579857cc1236086b14538257415fa27af8b6a87cd2775f089d0f29875b4715e1f950b3a8e6bc15fa332e9cd7c2274655e1f350b6a8257412360af30b058eabe17ea1f509557cfb3c172532af84b2821ac5b4e15f30f728242c15a138af8f298dcbc116a17ab05798296c4561372f844e8794c15fa16fd1997c25741a3615f30f2d88ac26a5f0801044e8c09c685e0a950b4a82cd42f56086b1317c2bcc2be60a1b1917c7c742e3a3c2f85b6875b4581d342f84b282274699e36cf0f8e85c743cda0b6d0eb68b03c15e617ab04cd85e6c514e095d057e822d43e6a0855053e8d69c7d9f09930fc282d8a6d9f0801044e8206c14360af30af9833cc10d632a69a67c20043b120965044e8794c3ffe1e6904b4855a416d217970bfb8303c111e1e8f0ec787e3c3c020b010ace87e74421e228f0b8e8206c18360a1b0b0d82bcc3de615f30ef98562c3ad61e9b0b3585a6c10d6085b0685822d43e6a22f9154d87b943e720b930bc98ea3c6d1e1f510f7a87e443c920b6d182482dd26d1f1fb504a883032751f1e530fff8ca3e3d6609c29147c7624461e1f1d040d8286c2c360af30af9877cc2b16086b068587cd413da0bf5111587922461f0b6d0eb68b03c15e6160b0bd58a03c2cea08b49087c559419fa15b91bdb879b416da1d6d10078b03c15e636c69607c76243ca6158b052d8bac2501f1d89145487d42401f1d8904b28794c2e3a081b060d8286c2c360af30f79857cc3be61f0b0ac58252c2e561d6b052d8566c10b60d0b0f2485b4c45f20ba5047b8300412ca15650f2982fb455361f91193287b943e721f51063882bdc18ea0c0d066187acc100a1d930afb823c416c60a45044c85e943fe20c791a4985b6c14761e7b0fc38571c52920b990546877042fd20d2305f087dcc4b8d37b784b28794c3ffe1f1d040d8306c1436161b057987bcc2be61df30f858562c2e561d6b0fb587a6c14b60cdb0585824ac2cd60aeb0b4d82d6c3d16086b06858ede445f22de7059a8aa6c2eca0ce50f7287ce443ae29d704488254462ba2a37052682e8c2d2616d30f2185ecc2dea38b0951bc794c3ffe2fd70b698790c12ea16f50bd985a4c13c609791415823c25faf1e530fff8554c13860c0d053a834cc405616930ad8820143e1208f094ebc7d443dea157490ebc762471f238a8976bc762415a20cd1044887ca43c9132d78f728aa6a45af08010ec482594113a1e530fff8e65c55ce1e810ecb87e74161e386711b38206c18360a1b0b0d82bcc3de615f30ef98562c3ed609eb0f4d8296c16b61e8b0685833b4592e08450f8485c244ed21e71067287ce43c920b6d049885a3415aa0b350f9a85b343dc616930b698270c1a6617b51f044e65e1002089d0f808220419020be711b38fd9c514e095d105382bf42f2a08b4964bc200455ce1e810ecb82c04161e23671c338206c1836161b057987bcc3be61f0b0ac587dac13d60a5b05ad8342c7bce0ced1d0b879b42d1a35e711f34e85e47ce17950f1a85a343b1209650f2985b343d9a0be30f7185a4c3ee20b290b69833443ea20ce50f3a834ca47cf0ad5059a4f79e116a2de78bca8243a6bcf1d890f2982db43ada16751714879242da61f51059487b8c13992ae78400822745cce168104eb88d9c514e3f6704ae82bf413aa1f349fb3c794c12360d1b0579857cc10361e5b18b348d9e3ca617ab04358d59e15e615f3052d8286c62cf1f1d0b8e875b45e812e6798138c19c1002089d054a85a543b3e0b350435857cc143638678f8e8b8a42e39306784b2822746d4e1ee513138257415fa2da70f9a822d410aa35a696d3cf31c3ca535a78400822743baa0a7d04c082e4c19e60af30bcd4da9e1002089d1c93882a4654f28a704ae82bf4594f1f35045a8775410aa09809453c7e542dfa08b49053c227412ba0afd04ea8578c3e6a17ab043582bcc2be6291d050d875b43e3939278679827cc15e615f30b058206c171633289313c7e544d8d3a27917c83244528d32278ab28751c2e8e16db0eed8781c2d762827907082252604f1d890f298246c1a360af30af98206c17161e5b11e3c7c742e3a0b6d0eb68bac24b8f0c9d189e88d1c2df60bdd04ed82d1a5d8f0bed1ca34db1e103638649363c25943ca615730b7e822d4798f17ab0435831ac15e615f30ef98296c14360c5b0f8e85c7417261d6d17644ad1e78d617fa99a3c57cc1a5523478600826844c552d4785a2855926a8f0c01057089b2a728f1f8705464a51e2c161e0b057987bcc199615cb1da24991e2aca17450b294a91e2aca09530ba28cf02788f1f1d0b8e875b44561244784b2855cc3bca1f77064f82ffc2dfe323c9bc3caa6c70c927878b868fa1a770f275d1f004ae1e3eca16e50ef28f1e450ba0a5b0aad82bcc2fe60a8b0fc58a4ea7d0f08010ec48e46c710e1fe10408830442bce1f510f368d21e3c16234105ba4e21e12ca216b161d8779419ca1ee5045c898ec460e24069583c206c640e0a1a9183c55943bc222451e5c82d1415b615db0bed8d2842db61ddb0fed8981e2c4e08a704638996a640f0af30af9833cc2b161e8b149d4901e1002089d0ef08f2e415b61edb0aed85f6c2db609db0eed87f6c3cf615c70b1385bec3ef608a704638d6044cb624fb1f3d82a542d2a1e9504778297c16be17010bce8be642f6d24fb8f298254c17ee168f0bc78243c149e08f71c32879b42e86081b060d830cc15e61ef30b598296c16b616d305d1834ca7cf7) (ReplayFast.packedGroup 6 0x16270bed856d4136a1653055e8338c80230c0114a4821643fd24fe18fd085502efc3095336f099f863a8e17470b6d8776c2b8e1627045394f861a460b230b298294c16663fc0b6f0c3274e4c216db0b93947848bc3092706938776c17b60bc70f4388e22a3c3165305298aa84dac2209d06915bb862aca1fff04ff82c5c2e2e1e37049b8763c123e0d1f0fbf877fc167e3c79142e8296c2ab60af30bf982a2c3f16293b0ebb85d142b5a1de132b09c984d2c216db04d782aec41c255610b298294c2b466d610f438261c17b61fdb045d82dec2b120859051882ba444396d61864e856d498c209b4aab0d79841801656186008751c2e8e204919445a586180272610b6d82aec2e4e20e13d30979861a4e0b27167882f6c3fb61e87065d88dc2f4c30c9d04a98594ca8c20a52b930c3274190e16270ada826d42ca60a532630c2af42efa0bdcaa30c238c3ec63150a230c327412a60d130b8989d4290c308010f8485c241a62389ea030c200414c267a0afd0c2b6c2fb616db0fed8231c759167a184b0826028f4308010ec485594663e17090f8482ebc188a1f6f04b8859c4db432c9f04c0536863ce21708bad0c5bb4139955a18600832743fd208191adc566867c5216c8b4d0c76f412b949a1864e85c9c114e16db0eed8571c2e8e2521059153a862c622e78bb50c2f0c3c7156a18f7685ecacd43095d0b698346c2be61e5ab550c762412ca081b0f0d82bcc2fe6158b04d589d143c914ca18ec4825943ca608a905d28a8741a3958a185d291082d14309c90b5852286113a1e5305c985e4c3f460ba304ae8246c1a360af30af98206c3cb62ec9068e56c86161a6b218bca8e2c296431e6d064885c34690e43218b8688be2fa4317910f24574863cda0b0d0f8e534867d023a78ba90c5dec15f628cab290c30042aca16151f0085c9c114e16db0eed877ec2bb615f90bd885502dc430adb0bed85b6c3fb615c704638fa0416455a218ac58262c52754a218ec4822743ca617ad0fd685efc3cfe0d1d04ae8ac7c103554219baf83272c84320a928a0510863ca60a5b066d85ecc2da548218fb5827ac2d1a09ccb010cf2e455f140218f48824a2ff8308a70eed8576c460a3b71178455f061236339f068d51f0610a217cebde0c214419a15bc18ab28327412a617830fc187abc3c4609250ef495d02db830c01064e8254c2fd22f0105ee87d843a8e0b470ba387d1c673a16db04ed8776c17b6173b0f3d8781c17761ffb0b038271c2d7615fb14a48e80441c21da105d0832242f8631410539831cc2b5154c1857883222c9830953056d8576c2db61ddb0ae38229c69021e22b060c582c1a160af30ef98562c2c3639b90b8e55d063b8e3af9046c51d062db615c7059156d066f260858b5a0cb67ca2814b418b768e302e683089d0f2987a0c2b061d74bea0c762419da09ed164f88462ea83089d0f298328c3d194541868887922f28308010f849560419821f50b8a0c33b42e39514184b2822743ffe1635125f90804166a0bbd23409a604f082160b04858342c5ad60af30af9877cc108a0a5b064d8586c3dfa1f1d0b8e85a743d3a29e8bc20c20043b1209653bc087b9419a20ad10660834443c920b290f948af72ef0367813ec087d42cf0308010ec4833041a221f090f2487a2c2be60a1b04f685c72fb0355810f45857cc14360bf50b8e556063b121f090b84858c416521e48b4c0c200412ca158b05798582c1516081b0b8e99a043dca1f0906608eabacd030bf5066851a0612ca089d0fff82ed49102160b04858342c5ad60af30af9877cc108a0c9b0b0d87bf43e3a171d0b4e87a74785d48818ec495c0415161e8b0579857cc2b160a1b2780c7c74ee032df90b8e55c0610020965044e9b4042b3a43010f728e49c19a2172104c050c0610023b9f17cf85c22da03080130808ee7c2e1208a104c085a3c2f1e3865050d857cc19362efeb080c200412ca1fff0f7282114724e0cd1056887bf42e4208910f8d8260472fe0af30b4785e3c645d4201840082594113a0c3d0f1a8b6fc176a1795042a88bfc10360c1b050d82bcc3de615f306798562c16161e8b064d8bbfc130225ff0f728334415a208911cbf497fe10021d890f8485c24663e0b211c954bbfe113a1fff0b4785e3c3f3a39ef0f7e48bfe10021d8904b287c742e3a167505b682b443ea21ee50f948ee7c3c92158b057982a2c2e120b2104c085a3c2f1e38649cbfc20043b120965044e87ffc10360a1b0579857cc2b161e8b064d879242b220b2904c085c243f3a08450f7e481fe3e3a2cbf0b8e4befe109a1f1c9bdfc79ec11f630b305cc4aefe113a1e530f918228c3b252dbf84b2822742c16090b06858b5ac15e615f30ef9821142c3635d90f8e85c743b3a0b9d1e174b2fe2ada096d1607492fe3e6a08b516f38200412ca1795042a8c4fc4fbe1ee51dcf89d7c13021e8b0b90857cc3ea20a1b0b3a87c72627f080104b28582c3c16090b06858b5ac15e61ef30af9877cc2f0a0cf3058587a2c2c3609810f8e8228416da15b1068449f7e1002392706688937c15a123df8ab68fe027bbf1f0d10ef8d77e19e609f30579857cc17163dd890efc200471be1e8b04c5857cc3be6090b06358334415a21f35045a8937e2e42379e9c6fc7c242e123d390485857cc10d63b5e9bafce57c17b9275f99af8ed7e3e6a285f045a4cd7e2f56086b0579857cc2b160a1b10cf4e57e3a8e17470b6d8776c2b8e08a71f008248a4cbf156504fd85fec2d0a1e85062287ee258bf1e710f244d17e113a1723067f8257250bf08010f8485c243d822f9f8450826026f3f0ac104c049e7e3bf615f89dcfc33cc13e6339f8579857cc1716299e96cfc21ac683215f3050d85c72533f0a8b040d8867e5a3e1f1c9f4fc300415b6177b057d855042cb23f1c994fc5dec15f61659049c4b27e2c621e489a4fc2004161a2ca69c4fc25c41301289f85798c27e15161f08904fc25943f8a0b6d054885f224e3f081b1b678ac7e15e6091a998fc7c246d5617089e8fc24344f5d2d1f9ef485c726a3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49492f24829a413c23a451bc987e6410b225ed3ca4c594c14a61f7d1f7c525268b2230253e38883841a462e71362457926d492174704638776c3fb616bb0bed883846a8e25ecb524cc094f8e220e1362482b6c5ce216db13908788ad893354717be8e9142e763ed132385112610021d890ff082044149216170f7397e241a5a15e6bfc4cf1e4f7115f898fa88582c1a160af30ef98296c2c367d88bdc4c794c3e3a171d04b688ac2e7130ced056a85c7477021ff4bec4cf1e4bb133c470f295b6262f761e07125c5d62658324320aac4c9ba4d681658984288ddb28b1308ad191e99082b313162b069589c729313287d0b295c62690e26b310f8e85c74fd130af31e1757a2670ca6db12744c206cf6120a1aab44c235413b61f06a344c5c345bb97a898f8e85c743ada3d04a544c76243e12170904988e7a28513161b2bd85f2262bb63b8713f75b22618022be105c45d22618020c9d0aca876542d69788984b2828942c860d32a444c22743ca6091b052d9442281130c890f0287be2be130801044e827cc1a3609810f74825728e1308f904295ec2615e615f30ac587a2c663d730984b285ce4861163098bd19c422861309650b529e822ba131565059287d8c3df1750985c485594112a0c85069289e02b213156504798220c10a571098431944262da616e304ae50426113a16fd057e82572dc13096505c287e14ac13176f135c876ba8c130821050c5e8262fca285d0b558e11490c17209864e87ff412060bdca104c2084ace17c098ab291fc412a56c09844e8794c2f260b93043185e8c13c61de333505a0263ec616f8a404c25b4463a0d1ca804cb20c103560098ec49dfc43ca57ff18ec48562c12960ca90f245dfc615da16ed111459fc63ec60852a3f8c5dcc3ae60c32adf8c762412ca15c90ab6858943f8a6930a1f8c7a44804236cb0b6c876c4ace175f184a9830cc19c61e1304295e7c61712095305f6878a4196608eca8f8c8384191161f18eed87dec2cb17ef1861297bc62ada17c8b778c762412ca1e530ff6855b412da26dd0f2456bc6174a0ca8b578c9de412c94af1ae90879b42f2a3741060d50bc644d60a52be78c794c2c661562b678c2bcc2be6158b052d8286caf6144f18ab285d1410a558f18f45857cc14360b6d0f8e543c6bee21d88b078d0c04166940f1ae908bcc482e15f718ac5827accee21e48bbb8c2b5419da16ccb3b8c79c4eb4147718ab6824c43c995b718b299744414a54b71862a82572e6e30cf304f982bcc2be6081b0f2d87c749762171cbab8c296c14364570b2b8c796c8ae31f1d0b8e876243ca60aed0b768bba2a2e37ab104488f50282e317952a985f9c610020a8b053587c2419821d74ab38c32743d7a1f54a338c762419e609f30579857cc2c160b8b05688d2a419a17c718ae382f1c2db61ddb0b938249cc8e309ad1698511c63b120ad1066883444bc614871844e8206c14360af30af9833cc10d66fb19a4f822d43f2a095cabd8c76243ca63c7911e35eec61a36302735d8c57cc78f94bb18ec4886c43ca553b19e3c8e8f2c7631655045a50ec612ba165504c0576c63ad6080cb6d8c762419e609f30579857cc10360b8b2780566c61642080cb4d8c76243ca617ad0fd682472c363246b0f0587bcc2cd676b0b758d5604fa822044bb58c5c4410aa7340b358c582c73ba60c0bd58c224416da0b74b558c20042c1617ab066885c843e6942b18ad6922c4460a0adb0aed85f6c2db61ddb0fed8589c114e08c73d30522c6cac26960b858c5ab49e62172724d085b6c16262128b798cab2c190d4f318b56916445a6220ed269051cc62fb62b013e6856cc63b220980b598c2a2c2f563b5eb998c57cc143668d0b198c206cca620a1abe98c25942fca25cb0f8e534c63cda2a9b0f8e554c63cda0a4cb298c2bcc2be60cf30f4596f42d26315630ea6524c63b120ced068682474408a156d2f18c7e443c916e31ac18822fc149e0bff142e8f1e414b6155b057985fcc2c160a8b040d87e2c52761f770f5682efc19da0d0d048e833443f222ef8ac18c22742d5a15ad36e8879742e7e0b770adf97f46560e68d0b7e8c762419e609f30579857cc15160b8b3f6856f4610021f090b8482cc45cf153d18f8d82a6c15e61df32d1057746797264d0b6e8c762450ba3c79052d8556c15e617f305458206c3f1676d1048782adc161e7ed18f8485c243ce209310f245db4610021d89296887c242e12293b051f855c43ce26da0a968c31dcd1a20a76a168c7f243f617cd1856d8576c2db61ddb0ae38229c74f164d194a49568410b178d186008a3b4193968d18f36923463c1a0ced048e5434610021d890ab298144e6a2495104e887e24106e0d37045b8f1e42e8a0a5b144f8265ae6a31d890ab2831242c2e1f170af385a5c78f217450aa28296c134e1e67057985cc4613d49518ab298544168a0c9eb0a8c5594bca20b450527579462aca5c512b2882d142dfd56518ab282d1417fe1f77142e8f1e414b6155b057985fcc15161f8b23d0571462aca17450b22822fc17fe16ff0fb78f1e4403a0a5b0aad82bcc2fe64b90b028d8e44117e0c9f0b4b822dc17fe16ff1e3c8296c2ab60af30bf98582c9723081b0fc596c42a72336fd1de258e46c2226d113e488f2e43da216a70aab828dc2e6e7990a2c8d9f8412a579919e3c8296c2ab60af30bf98582c10361f8b2b489da44b6220c76a748c2d0c7f817691868689ba2ad2323052d8887b5a8d230b230ae382f1c5ae216db0eed8e57c2e4e09273d305f24610021d890bf087a9c2f4e1767048b8325c50ba3c79052d8556c15e617f30b0587e2c1a1a0ad1066882e443f22454104c059c4615a20b110f888e1aab6231e6d0b868bb5c12397311840087624182215e725908219aba235211064e5b446193a0adb0bed9b8842db61fdb0ae38589c118e0d230b299084414a56111864e8254cefc21f670eab8574cf82245e13308c32742ca60a5336b085a1c3bb60bc72908c348c164642118abe8ba6af8230c9d0ea38231c2db61fdb0f3d8321c3f8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b052a82bccd5620980a9dcd74842bdd63b9840082274116a1f35052a8315413021dd504ae596e6937215eea2dcc77a415f179b98ab282914128a5ab8a4dcc20042f2a5d21040d8286c15e615f3067987a2c10d617090f8482cd416622f9ead5cc5ebc90c2092ea55cc2594c3b25cb90527855cc2ca26b40ae5cc2594113a1e53389c87a0c130615830b7f855cc108a3b9f2f9c89d7c13161df3063598f62be730801364c87c2c2b161d6b369c98ce42be61e8b043582cd43daa6eb1218058ce63b121e6b050d9dc0412e96d398400876243c6a085504068260418a20b210f24963c42e11713984b2822748fb24fd90af282d9411ca1d8504229eec470ca081b060d8286c15e61ef30af982e6c14b6166b05ad821ac117e17950f3682cd42daa0ad504ae82274153a1fdd041e830f46bb20a1304ba834cc2dea5098a7ecd0b64488e57c12084822fa8fb373d904b28579470ca7bb124385cf669bb255d8a9ecdb3c43d1563d98f9a822d4100208550f6a826029bb309650fb296762abb33b9f359882bcc12367188acecc25943ce609730b7287794db3161d9854985944ddb25588af6cc7a6417b96ed984b2822743ffe0a5d0b4e87674127e6b410af2877946bbe3ddf29e887bf285b343592e6c5f36613da2ef8ae6ccac1cc7321f0913d887c741662084d30785e3663b120b890ab28254c164a0d25061985b242d660d290f248bbe42b161f8b057985fcca6b17b59864e8254c3f6667c8a5acc20f497320a4ca9acc206c2ab6375ca1acc2a2c3d160af30af98296c14363c79103f595662b161f8b057985fcc1036155b1e3c85c72a2b375f105ee5856618020c9d2c848594c3efa159906498768417420bcd0ad45e966193a095304bd855ec3af609db0eed82f6c2d8e0bc706939d16298b368590f115d166d0b21e230ae187eccf0b30bdd0b5e8214ad0b30c9d065e85d64118550598f8e8ee7c9d11405984b285e143b0a1e2eb7ccc327412a6155d05be87df4ebe26b990f1156e66187217c2b5ccc2ccc10a54b99856a9d502e7331e7b14bc855eac7332b8704b250e662aca09250ef482362db331e530b698a17414b60af33598516662e3a7e8905455666615aa3e08b4ccc2db413da3c82b8ccc2bcc2be6158b052d910a2fd331d610f3082602dd331d89062491122ed330801044e8794c18ba0a5d05698585cdb620980b94cdc464889152998bba82db43ada1e492e8c85b4ad9330af305458a67c2e121d8b0f7982dace13209812180966c2e13308553f38542663ca616d30f7691082fe33349f04ae57c662aca0a6505e190062ee3308630bd192222ce330af30af98296c14365d88b58cc200413022dab0f1082c22c6330a430b2192224bbd15d198f5982ca414194d1984008775c3e1e179f34d88277c10361d610f308ec72e2331ee705b08269ac233099705b08335afc3308012d0c825dc16ee0ab70bdb821dc4aba1661360c5686694320b610b4f5286610020b6112ae829842c1e1fdf0eef9b06613024c198679827cc15e615f3040d82e2c3cb657b0b40cc7bbc16c21db6b80ccb8f43cf550198bcf997a2c03316172ff4500667d3e21090f1157fa63b120965052487c5c2d2e1ee70ab98e7baf7d309970b3b91da2d7d309650f8e9a6c42ae608b7122350fa62e8e61f1194e577a6113a0b930ec98aefc107a0b62b2f4c775c3e1e17bf0f3f82dfcd362271f04ef547a6193a087b0553828642d7a0ab2b774c2004113a15690eb48776415ed46e9854587a2c15e615f3052d8286cfb1152e984b2879cc12e61f650b7285794b7926710ba74de5044bfe0980b274c2594113a1e5322c487a0c3b060ccf117c832443c16090b0f79857cc2b96086b0eac85b94a281476984bb82ddc3d6e09a7117c9cda62c160d0b0579877cc2b160a5b21445b5a6115a162d3ba45d5a61002089d0b4a85e7c75b17969844e827543e6a1dbd0b665c5a6113a0ced056a85c7410360a1b0579857cc3ed609eb04358d7642d1a77710ede87cd294d309650fb285b942bca1de51e3c8a17414b6155b057985fcc15161f8b3c34c5c24f0521f08b434c200412ca1e730fb285b942bca1de51e3c8a17414b6165b057987bcc1516081b0aa5923444c521e71193282c2418a27da98ba082602bb535ea920305b6a62f8a7308a6d4c33cc13e60af30af98206c17161e5b3be45a6a62c160d0b0579877cc2b160a5b0b0d915c2bd530cf304f993aa615e615f3040d82e2c3cb653b0bd54c25943e727bc0b554c34b42e5a0876b954c32743cf61627042c8594c14a616bd1a90532a676ba1653052982c4c122670a9157c8b4c47da21e7ab854c254c3a8e0b470ba385b6c13b61ddb0f3d8571c138e08a71d00830cc166636c4b594c776c2bb63546b994d3b2499920a1524e450ca63fb67d298bed8d51aba5315610b30826029a530c61117c5d4a69d924cc8aa94c582c1a160af30ef98b03c2c360b1ca494c2a444579712986218298c1a6561298af18a07a82530b2d0b6f5f8a63b12160b068596f2415e61df30ac58586c3c9208a9058e5a8a61622242aa514c7d0c673a354732608864a8453089d0fff857f4153a1dfca614c28b4d1a1742984b285a44184a17c8a214c286ca76178298400876249b424ea10f245c0a615e615f30ac59d5c280530af30af98562c14b60a1b3be4cf1e48ae157c9b3589ef02cf9315c304298238c17b95bc9b46482592d793080105688334416225b30b1e4c344c110943c98ab28589c124e6dc98b6d8776c15760d071413597262d4a0c6ea2e4d3b24d3920a1535645a726d59249c98ab28205441c23227181250726193a165305298238c6a414ec98b9d832ec2db61fdb0ea385c9c164e2d30b564d332495933547056d8576c2fb616db0eed87f6c2b8e2606a664ce914131215f11018894c45a6178c98f89877c4190968c98b058342c15e61df3052d87aac6bd97f4998d483272be933c5d04b25bd263eda43f0a7a4c2ec4ba1177498441828fca6920c76a3a4c3004193a1f99042c82a6419323278a9a4c5594193a) (ReplayFast.packedGroup 6 0x73159b4d9cc12a62b0953056d8576c2db61ddb0ae38229c7e6575158453954567bc22304b28ac7cc4413d451590708bdf4a22a0c9305295245619626014b88accd1c3b95511585c4855942c8a2c1ebf0ac55943e061745068688742ec2b0c9d0b138349c2db60bdb0ea387a1c74654a1584008762414b61e5b0aad82bcc2be617f30b05827cc3f160cd1107c82b4443961e48b40ac34348fc94815857987daae02b2b47052954056560e64c4b00ac25943f8a5ef0bff2c32742a860b4328ac53f962aca1e450529911842ca547e59dcf9bd12f7cb172d15839f3e2d7cb08010ec48bb5c3c920b1d0ac88ec7410355de584b28794c2fda1eed0b69820942cc679e58621834cab3cb16250be45a79610c60978a4f2c5c24565643213772825442e22264504c05bb96113a1fff05ba893e42ae966e5b672878242c120a0914e58582c3c160af30f799499418960b6d1eee5b396dcca40611bc35d3963fea0c0d3872821f43d66095d3472c764c91cb083d05c95c3963ca616d33ec4875b418361ef30ad5859ac16ea15750621875528ecb171d040d82bcc90416b658f298582c1a160af30ef98296c2c363166aeb2c76243ca609ed0f76888a2aacb1d8904b287bb4163a0b6d0f2487e44b5e17165b4d085e4aa2cb0801358c82d0411821774af32d0184dccb170d260c53996113a1e530f718578c2da61da304ae56996a7b20a8ab532c2274c6121e52b932c7a2cd34952658ec48562cbc62315cbe32c25943ffe1d770422877fae8cb0c9d050185c0c17b944658f2987c747d92171cb432c780c14460823061185ff4a84140658fff875dc195a1dfeb7d2c22dc195a0996bbd2cee7c5ad674a4b3d2c5cec9d9216db0ea39fd22d74b0801048d8346c16360af30af985fcc2c160b8b05f99d696d90a0cd0aad2c5c34724e744539b48acaab34b0bb1057c5a696125a7868a4d2c7834bd1171a58b8693064e6d250592a529166490c16ea58f2985c34983273691a8f952942e3a1f1d3d4482e4c13662628a952cd24c5e023aa2a152c34344dd266b120528ee7ce94b38652a52c200418360a1b1f028ac1c3de615f332ac82c2c3d1674e8a052c25943dca3786af92c7624b7a216ed054585a2c15e61ef30ac58312c3c9209313a145cc9640566af10bba833042d617d2584b28318c8f8a0b790ec982094911165258f3d875ec2db60bdb055d822ec41c21588a892d3064d28961258ba38a4a44bd97e258f3d855ec3af616db0eed82f6c3a8e172705e38349c55422a470f115c8962aca369b3994588962f56086b3e12c2bcc2be60a1b20e2530967a3e1f350f6a9ce12c84b17750aac8790af04b091b27548346ad04b089d3dd89306490e21f1d0b8e8f0bc15e617ab37d853f16113a1e55041e82932cf8b391f245051f163caa09630ea656f16193a78d131e28324cf0b153c5844c8324ac78b0c9d37cc87df4cfe15dc5844e85e54166a0ad50b6a9d50412ba083d20785671613322948b4e2c5e7c14be0b5f3f629cb12c38b0c630b5850716121a4504bf62c25943eca16e51e3c96f2414b6155b057985fcc10361f8b2d888267ae58b0d0d1bc354b163dc616d2b162c58346f0d42c58b869cda419a15cc58f2985e4c17260ba312315531617466008b262c3434f9f144c584b2824c4fde158c5868695f22d18b0c911d815231615b615db0bed85b6c3bb61fdb1fd89dd12de8b26e93a2293112ee8b4745063b824b4147d47458b96828b414ed5b458aeb828b43dad4b45b71894342e68b43450ec454d162aca1d4505cc50d162c160d0b0579877cc2b16161b0f8e88f7c2e394545b3c282002f28b764534d4828fad28b0801322287622e28b26db3e7c545163b1229cb154d8582c3e3a69990b8e53916f88a5a44bb22c582c1a160af30ef98586c40fd5a45844e8794c6f0e72458f918328c3fbe40f10b9f5f116113a0c5d2ec28777a988b2d6b15955d11615162f290f4559116e6d220f9066882b442e2209810ac8879242b16655905798206c61521f1ca7c2c2e447d9577858ab2826b48b91678586689a8a415a17b858f8e85c745bf21d88a5c2d7d24d79173858400822741302095d208498ec2bb0b089d0f29829743d0615830ece82004cd0a51850b0582bcc19e65684a8c2c3344a2e21d892f1882004171615f304f995a16c3620980b342c2594b90a15731a318242c2be61ed51aec54a16508a0964b142c762415a24c85125457216d642093eb642d11c448554c8584008334415a21591058882602f10b15650fff82ce4c10a15b90fbf542162b720b8eb042c55942b727f058ab287ffc3b1e091f0aaf829fc197216b9061785b3c8ce2736935e45cc16135a7528a982c7fc4b2096305842c956843f317d0584b285e143b0a5608a682c5e143b0a1eaf135c875ba8a0b158b052d94ec2b20b1d890f2999be410da0c6d0f8785e7c2f7e69b1040d8306c1436161b057987bcc2be61df306798246c15d6159b0f45821ac1a1648050b1f98ee482120965044e926e482e26b210bc29fbe2900b09650af28779456556005840082274edf261f9045a87cd42be609d50aea827cc1a3643b0adfcc200412ca42d921ac857944f624cf9045a87cd4c7720a55048d8260415e608a1040d8befc1a1169f98f8e85c7412da156d3004587e617160a1b32b85fbe63fba7cf0af7cc25942bca63990f1f5dbe62f567029043559be61002089d2a7c82a542d2a08ef052f82cd42f56719904355f3e63e3a171d0f769f36299f309f316809cdc2a9f309650f2992ae417ee0c1f05a9989e42ae615e50ef2857bc96f20cf305798582c2f56081b0668879b42f2a091d05fa82cd296f31e6d0bca8877c113a5e79059a85eac3f560c6b057987bcc3be61f6b05758566c13161f092de885cc43d1a4171041e8558abcf30801056a87b5413020b310f8482a2c2d160af30f7987dac15d61e8d0b26589e612ca089d0fff996e4108a53b9040d8306c14360af30f79857cc3ed6091b0575821ac193648710af7879b42f2a0b3505de92d643df967b9840098ee4116a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cacae56d44d43dad6cadba56944d43bcd74ada97497cb46f0d64ada45697744f15b1e7b0ebd85b6cd89948ad856d8576c2db61ddb0b138229cf4c15f2d86169dcb43bc24f54bb96df8b43ca643210648928545536160b0f0582bcc3de6158b04a58332ccb1215cb052c9a0b471067c550b699559418e2412d3ba2923148392287d2ee8504b6ed2a0988bf16c751c168e16db04ed821ec3cf616270b3d821643f323787060083274185a61250b298294cee8a16bd0f8987df44b360a190ac0856643db2682da19083244a26a402d0f97580b6a26a08bea016c25942f8a3a2710418290c2c862a72abe6c55943ffe474d0b2782b7c2efe1e970eff82a7c3dfe0cb70bff8320c2b7269cd04c28345479521f77112290734d02969cda26698b34bf424ecd061697332839b09650af293952bd9b38651da08ddb29d9b0c9d3e668751c2db6087b0f3d8321c2b8e08590591832f48b6962cd8ef088914b9997ccda666973361a1a52e91bc353336448a539105df99336145a08bea266c55943e2a3e010b938229c2db61ddb0f3d8576c2e8e3cb923a4858bcb18a0c2d3fe0889128e9b15650fff8fbb4a21a15ff0b8b824dc171e0d1f0eaf859fc11fe0b453526859cc2e2a1f153e0485c9c114e16db0eed879ec2bb617471e5c95934185a15ad2f86875daac9b1fff3fe082cfc3aee172d2f865a9362aca1fff3cc682c5419720c2f26269d7543aed6c4d916298952989b0c0104b2832743ffe15ad0ef090ac4cac255613fe0826bce4c21653052993f942f8a16db0ad19b58416de0a7b0f438261c2b0a16a505ed87f6c11760b7b04c4856241462221d057485e643efa0ba10acc5e63618020c9d0fff912343aee15ad0ef090ac4cac2430d0b6d82b6c1576433510708594c14a66d61054387a1c130e09db05ed87f6c18f608bb05bd8562410b217c10b5e82862891b1fff3446962362e5a0b3eb446c2594e58a1f650b7285794ddc1408da19085c34d3515f0d84b287ffc10b21f99318291d24f1a24b0cbd86c21643f326b0d85d08bd22961b09af05b790164db520c2ea186c30043cf60c873930821643f3215b504da8231c10421fa111545a43610b21f993886c2064bdb1510d860085594193a095304799e7d42ed21f690474833a4101e0a8f0ac78313c3eba15b905a282e643cf6097b0abd875ec2db609db0eed82f6c15f6172705fd85b1c178e0d2705918348cf7ea0b43061987ecc14e676a1052985bdc185a58c4bdfac259412a608c3045982ccc2ca616f9061685ab42b5a09f70b878343c2d6e178525349fad2f3eb0c010ab28327490ea15950eca85b9c11ae16ef062f8257c11be1781042085d7419ba15b905a2983d43bc21fb7267a830b42d5a0b9f0acf929a4a4a94cf584a982ad4190e16870f439e3d62db61ddb05ed85c9c178e0d2729f0583d6e9120c87054385a1c3d0e09870b6d8276c3bb60bdb0fed834ec15760a7b0bfd8309c2e4e093b063d82fec1a0e0bc7045d8349c16f60d2314a48216414327e750ad6883842b120cf913235f9d612a65275061987ecc14e6261d05298214c2d5a1779047c8321471ba0bf0a93ac2e242aca09530f6982c943ec659090b2985ab41926090505829742485a20894a43ac5594193a0953275a82e0c2f060d170b1b875742c4615b905a28571c3b8e0bc70b6d8276c3bb60adb063d855ec2d0e3cb9042c916d42b5a1577375a926d28b6b0c0104da856d480224608a4dac30b42d5a6d550f5f834fcfd6b6fd1158399552dd6b4d0504b253ad62aca0c9d04a99f4d42d461ea305e985f4c152e1f3705ae8274c2b720b452c848589c3c4e0927069385b6c13b61ddb05ed82b6c15760c7b0b6382f1c3af61e871e5c82c8c10b208c3219a85ddcfa0a4b3506169b554d0294b3584da856d480220b55050c50cd641c25714be9ac2e24886a2d472a9a82b24f86955358ab2856e4d26a170d2c9ad44d43bdd6935ab1a878fc2e1a5135a19083244942a52e9154d8582ce6d22c8316e6558d6946a6235368885c34b46b432106169cda2946b77e10616856b486a962359e5c877842b2d7c3585c485594199215a70ad6856e43bc277e0a21ac2e2412ca15650ff89cb54130a15e5047285e143b0a51d53eea9b754199209670adc8783419223787061685cb4125a46911d818210c744d7dd593c29cb12bbab3f2305425b7562aca15b93cea5d756b18a172d049685c34d18979d5b8ea830b42e5a1def3faa5c7562e1a6ce4a8eac5594142e1fd70557825bc2b721e3f256a85ab43e266d1105298f2e47eda0d26a56ad4954157d72d5be6a878fc2e5a639923aa5f356e9aa1ed713c298e64d02974d5b3aa9dd5491aa55a4a26ac5594168a77e136888f2e291ab0c2d0b968779c2aca15b93faac5594168a77e127aad231479717755b40a85cb43bdd67558b8694ba28eab1e0d3df25ed56c7325014adaac334415a21f9105c882c443e222480a1aac3434f7d17d558b0694ba4c5896d55b1cc929a42dbe16ad051f595563cda5f25068e5e5562b5a4b94acaac7c4c3be242f104165c55692521e48a8aac55943ffe0b8f04798593abcab1ef136445b9562de21f04a72ac25943ce609730fb285b9496897a558f3685c34aa516a558f899dc5294ab79451c939af22a4ab0d0d314a589563a8e17273d305f1562e760cbb0b6d87f6c3a8e172705939e98288ab161b16e65e15618020b89064e8254c2d461daf13238589c164e16db0fed82b6c15760cbb11828838481297b958ab29c894162a7314a5cac3004171215650f8a9f0242e4e08a7065385b6c3bb61fdb0b9d8576c3d762305204a5a656118e749538cac7f6c2fb62304b0cad33e4d3f27345040d82bcc2b166284bb4ac5594102a0a15058a88384644e43c90f5d9725475967a60b14ac28b499f2734522a257256193a0803068182f72e92b0c0105c48751c2e8e08c70b6d8776c3fb6173b0b5d85f6c812b09890ac482ec42f6236c8a78ac7c0c3c1d7715b80a9e322ae2b15ad1182955828e2b1f11248a5ec562aca0d150f8a9ff047c01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5320c187c8c11460ca30adf9ddc413d60af30675905c28307089d0f29979f4a9060c5d052e8260c2b0616170ece85afc19da0ad50bfa82dac2ed61ef30af985bccda3a35d8a641c2bcc19e66d1caa41d6c0c3ace0bf704779020c17dd6883844e87ffc3fba095d163587bf281070ad50bca9a34410360a1b0579857cc19e6086b368e82cd2b60708010ec482594bc061fe104088304417ce73890fb285b942bca1de52de4823428a071e6d0bca855d414d6166b057987bcc14b60c1b1e3c97482bc074d1d23be9980ce0fa78252d015980e1002089d054a923f2b407737d040087624113a1e530f3685e54c9fa53fd1dbc988f42e8209810f6a858841a6a525d3e7c903c410360c1b041e82bcc3de6497d0ac5875ac14b6166b0ade8283413da1eed0f2485b4c13923f94a9fec200412ca089d0f2987ffc91a20ced056a8206c18366559069a82bcc3de61d6b04f587a6c17360a5b0625859ac15d6159b05ad8f1e4fe3a09810f10858843b9a0a0d0f59876f4138616d304ae8204c14c61fdd0b529abc4ffe164fd844e856743f3a0b0f056a925f291fb0801044e87ffc2d2a099d0bce8767c1a6a1efd0f8d900a41935677d9e3c987e28efb17ab1cee89ec2b6fb0965045c94ba49c89737d840082274c44a6d7d054a85a5416696d7d844e958743f3a0b0f056a9ccc46bb1797d8b1082602b2fb09651ae59a7e292fb1fff3112834d43dfa1f1b3e128326abcfb08010ec48574417a21f89041b8275c15aa0ced0f66827ac2bd60af30f798206c2cb67f88ae3ed16f4c0fa7bbd388c9846416c217b7055b825dc3b6e4d1d368e5c1f63ed64ea90475581f6113a1e530b2e879743e460ca3066987c5c1a6e60bd05bb5eef6877a17b7055b8269c132e09770edb95872877b08010ec4996f413a215d10fc4820dc8c7965bdb74c99be28b7b1fe70eeb879fcf57969bd8ab29aaf4175a1fe7060b8775c2fae081f0f3f8277c1a5a090d05a296f74f57b1677268c96412d57b0d0d0ab2822743ca66b3d0b2e879743e460ca3066987c5c192e0d370b9b87c7c2afe1fdf0696982f4907a0b76b05ec2d8412ca41712078833ac15d615e5057987bcc19e6158b0b458a4ead67b743d0ff885cb4fc7a6d3d0b0b8777cba7b0b612c825b4f63b12553d06249ca62aa7b793d0f779a064b209793da68e944f416c2169f0b0790182a27b59050b4f8583c85497e3d84008762413a215d10fc4820dcc232463d868482a2c3d160af30af98296c14367f88b11ec79b42f2a4af10b268f1e47e620ceaba1ec5594e07a1ed10f538255c17ae0997241ec5d14b7b9703d96a39df74d7ba0d2d2a8e82b5c13ce15df396e5df762fc216a705b38205c134e5bdda56491e72d7bb5d5d316e9bb74cbba4ddd2cee8223c3fde1f9f236e537762f4e1767057391b72cbbb17970aab87d5c8db959ddbf6e9877495921f45057791b72c3bb17b70edb91b72fdbb17f7256482adaddbb0917051b8587c10fe4ac904bb51b76b5ba561d056b56b76e9ba68dd2b0e9cb7613de4ac9043b58b769cba7d5d28ae953743f3e087f3a6ed58742bbd54ddbc6e8245c2c3e715cbc6ed3a74c1ba68ddab0e8279a91bb166706339437642a62552b06ed8d74ac3a09eebfaec259411721f390aa78e8043b9d575d8f3d855ec3af616db0eed82f6c3a8e0bc7069396dc2c6bb479d2b0e821dafabb555d05c45757617120c61272e91574aabb1f4904649ae728abb515d20ae8245c2c3e087f38aed1e7412ed515d8bb387fbcbcb9415da68e93a74f4b95e5d8fa291e743b6d4e5d8bd385e5c2fee088f23ce82adaf4bb4a5d27ce9b47413dd4a5db68e8577ae4bb0d2104c05497612ca09731e3c8296c3cb60af30af9833ac1036099b04758247476f25d6527e2829342c9a0cb10ab1501762af6092714a49ba7410b14f9db5ce9b47413ce087723cedf8945292559d042c5ae762b2e36253f1285cec19762949042c85b6c3fb61d4705939ba72ab3b0c0130929ba742c4e0b270b6d87f6c15b60abb065d883842b126b0d04c45ba76f2920c9ca74ec20042aca089d054a85a543d2a0995057387d5c15de1f9f04ce85edc5c9277851e3c8767c14b6165b130482bcc3de60815050a9227619d615eb21e489bc2c13b16d30b129c4a2fe3b08010ec482594113a1e530ba082d043a9a17750b19820f4f9e216d304ae99454158617e32c5087922da3b5d2904005347613e66bb1267c554762aca0d2d05169aaa413de0ad704f38577ce6521edeb08ec3344823b0ad10f36883e42e221f1d28049af92ac3b7825311299ac412ca179514e5822d43bca5d212ee29205410357c1d8b699c4a412b96c1d8f2a82f5412b9741d856d8b9c4432653150b6d8784c4251681d867682b54f2d235d8a80ec22b4a609601d8b1a95f342c1a77ed23f6944d41a7d77ed8fff8fbb419061dfea3f6c7ffca9da63ed3ef6857fc171e167f3c7658fb62c9e17ff32765f7b62aca08f32e56968d4cbda51350687597b618021565064e8254cc9da16a30f5182a5c3f260b450adc94ba486420c910b138349c2c1616db05ed82bcc15b61d7b32c48f2e4145e402d042c87e643b5e4ced8ff4832642a8154eda89a8567ac9db78ed289a878faf1db09650ab287ffcf8da1673068a85c54b2da1717049b8347c3bfe7c090b938229c2db61ddb0f3d8576c2e8e3cb923a498c1410b21f990617826bcf1a217c505b785a942b0a285d25c2565b62aca0953047982dcc3ee61e97054f832dc18664321064885c9c114e160b0b6d8776c15e61e7b0aed85d1ccb123cb923a4858baf8db602d2c9a85594b75a1e153036855943ffe15b9065c85c5c126e0c2f2d5696312c0db15650fff830b42d5a15ad0adc832e4137e1d770617929a494a95bad8ab287ffc855a1717049b82d148b5a0c2d0b56856b4137e0b3f0ebb929a4c32945adbd5699ac4b6a959ada4569e2b4c60949ad860082e24f8aa7495209685624915a0bb10bd898c142a821e7b057896682f55b1fff2d56c2cfc3ffe172d0516875dcf72a09bea156d72b45a8e) (ReplayFast.packedGroup 6 0x1ddb055d827ec17f60d07107082254154a17a50632831bc10f216c927a487b242e5e60090be285614b2fa3c79052d82bcc10361e6d048e5a3ce3b120b8904b28559415d26a7323a4879ec12f6157b0b6d8276c3bb60abb04fd82fec1a0e20e1044a82a942f4a0c650637821e42d921ec93004995643c92177127a485cbc2f8a15852cbe8f1e414b6165b04ad82bcc3de61df304e58552c3d960ca9052c879442ab16a738600855943a8e0b470ba38c89c2db609db0eed831942e761e7b059d85aec52920c992709855042f8251f0a839c30041712156504a985f3cce661d4705a385d1c118e16db04ed8776c3fb61e3b0b9d826ec3cf608070f0382b1c2b8e1fc70b1382cec138e0a270b5d85f6c52920859107092acc112a41930f5487e941292166528f8830cc2f8263c504388324c19f20852a559c30041712156504a99bccc3da644b3069287de43fd216c92a608550289670c0105c48329412920c2928f882e842a8217f1060c8344cf8c56f3384a9830cc116663c51b6259cce2aca0bed2da982f143fca5133056d8576c2db61ddb0f3d85c1c170e1f870f2387f1c2c4e16bb0ec382164f3e264d33e6982a32a26709533ba9879ec12f6157b0ebd85b6c13b61ddb05ed834ec157609fb0bfd8561c3d8e0c27041d8301c3e0e178704a38209c178e08bb06939e7c4cda661d30f69900ccf1b21f113019c214411a140338ec482e2412ca172f0fdc8329412921ec90b14830a4a3e255d3063785fc42d4a15850510965f412e660091b2e99564fa4155d3860083274773a0d1304f882f7410a6154128e9c2af4184161d3864e8254c18661f330459913c43c46157d1c8e59b4e2aca095332699f34cc5a60c33226982c943f7162d384a987b4cf4b17cd384288234412221f111b659e364ffc964d3a1048300289a70b890ab28327412a60c33045287ccc11665bc50b64913c43c466e55184e5dd4e12ca2949042c9624cf1a265c8ada9c5594de2616db056d830ec157609fb06138838492a60bc70be38776c17b6157b05839624c154a0894a4a9c55948ca6089521e48241c1a0e09db0eed8209c2af629493609821628ca71d8905c4825942aca095305529624c12f6157b0ebd8276c3bb60bdb049d856ec17f616c704138341c11760d2720c9834a412921fa50b328e37413520c6f043c830cca3e255930b97821c42f8a15850ea0965f447063c7912d98556c3e2217f30fc587922ab270c01064e85ec43ec61541227885be4192655a10bbe8218283270b89064e8254c2d921ec93e4987b4c10e60a7304298788c3e7a08c30fba8338c11ea0bb104945f24e3b1209530619828ccc01265590f2485e44f1270c9104685624e12ca2949042c98c14f1a2172f063785f142b0a46e2b789c30041712156504a9878ec2e761e7b0f038571c3f8e162714a482164d8261edb0aed8276c3bb60b3b0b5d88384112a661304a49384ca3e217c105d8828a4433a1fc30539947a418654e13860082e841a0a17f0b309c300417121565064e8254c2d9216651c6e830cca3e263c50be088522d8270801060082594193a63053c6885cbcdf320c6f0ac285f1417ba16a52cbe8306412e63c790aa08296c2cb6155b051082bcc3de617f311c18212c2a961f8b05a085d04c02a74e2b6f1c25942e4e08a70b6d8776c3cf615db0ba38a52410b247491d6498c14f1a217cf0b0685cbc18de15850be285a948dc7597d04b98f1e414b6165b0aad82bcc3de617f304258552c3f1647153a71c7624c0121e490bc88c892f1c748e3043b9a38edc464060a471c25949c4617cf0f9c8ed74e94620e12bb185c9cc94608a6abb1d6a8c96c616db056d8751cb8c637f8a5b1c300417121565064e8254c3c76173b0f3d823ec3c0e15c70fe38a52410b2089505f485fa43bd26f9905ee8bc04168e174705d085a6413b61ddb28f88581c3ef608710f2c8252410521e651632821ccf8c70ce304295718e2aca0c9d04a982b6c2ef609fb0ac38751c3cb22af904bd855ec3af609db0eed82f6c127615bb067d82fec3e0e178704138341c108e0bc7045d82254e34659a30f698219410e60a73043c8214c3c461f3d067182ec48b7159a384a982fb4f5860c32b8d1c30041712156504a985b242cca38dd0619947c42e862c6505e090e6410e15aa385c48559412a609250b9287c94e24616c9061985834cd6248a2ba51c2aec2d7664a38b6d8776c3cf615db0ba38abe291470bed2e9185b6c15b6177b0ea38796455f2097b0abd8276c3bb60cfb042382a3410a21f4319ce823442b86091136e083362ba471e3b0b9d879ec2b8e1fc714a482164df320be91780821c4a9817123be449d50c10b22af90bac91d043a8d6e238686934729c473a0133e19d50aac47156504a982fb4fe86160d335882d142ca27aa92dbe85f3c169e4f4333e18d51c15b615db0b6d8776c137608fb0f0385c1c170e1f870b5d8761c114e45c30f92830cc17864a29054659f0e74021e7b04bd855ec2db609db0eed82aec2b0e17270add833ec3e0e178706838211cf38645c390709070af387156504a982fb43e4a0c3305e18ce74151941c385c48559412a60bed044a8299418ca0c330b649eb0e2e866f4905465ab0e193a0adb0f6d85f6c2db609db0fed879ec2c4e0a2704638a52410b20a99044c82f74197a16bd060c97c64192644f0a061dc55413017f438ab282d141a1a7742a7a1d0a9410ed7743a68e96df4169e7c893aa19a50ca6866f452c629750aa68709650ef287ce4f7ca5d438be7821dc6a8e3a00baa1c79ec2af616db0eed8751c47f15943bad282002d28709650f72857946f0d51438f869190c3e8a0b6704ab85fdc15de081f0b0f87c7ce0854643ae2187b442d4e17970aab87d5c2fae0a370b9b9c10af8877e9904005710ec08617e10f5385e9c2ece0ae7060b8245c192e7042b421c79b42f2a53fcb821d3474a0876d1d2b0e5810e3b1215650f2982d14b8fa77853ac1821b43fce1dd70f8785e7cd3620cbf040d8286c15e615f30679827ac10d66d1d340e5d60e113a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17310bc28247410360a1b0579857cc19e61e8b203087c22dc770c0105c482594e1b609850f728579416ca08e533d28cb14c4d64fdb062085f843b0215490b8699b942b4e7e250ef082164913609670ac28559c3e2634cb0529821c43c4e09db049d53f6e12ca5bdb0b539d9acefba17850f3356f6e2e1a61db332d9ee54ecd60c770adb9b5ac3cda1eb726b58324491d625b30b058342cc1820af30ef98562c14b64454b0edc3004171209650ab282fb43b0a1785226d87f4410620c3105a48295c2cae259b0f89907242c4e16db0bfd8311c2a8e0c850416821943bd944dbbb359b3942e5a1f2eb46dd01843c126e64b86dd3d6cc2b550db8b269836e19d60aeb057987bcc18364504a7adc20043b1209650ab285f843fc208110b5382d142b72766b3bee913543cce15e736b5858342e5a08670be2822e43cda08d1068596f243be61f651aae5856e2aca0bb519629716c168a170d0f6b9e96cccb715970ef09f572f4b7172d260c90184f2d6725b8f3685cb43e3a4c1939b495292b8b70c0105c485594f7d60a110b08878443b020b450b869066cff361ff13cb5895f4ef497f9b84b28794c2b4e7e250ef082164f2d61de7244d879b412ce619b289a92854553629cb063382c742c1650dd0f7682bcc2cce16d306798562c12960851041289454ae35619bb14d8259283370965063095fac2b4e7e2514a4821642c320ae90ef3879b4ac36489b04b39f26cc5371f39045c92372f93709652d8d9fc6c2f8a1fc504128319cf4aa50dd0468821442ccd489b92cd8206483921e272b449d852fe37571b0468896cc10a248eb246e55c6e3c167e290f79832c46a495b1b84008762412ca0c910f28822442e220c6711c1877a43c420967286e8599c6eca3ed5136a82c743c920af32eb282e2c195608250f31857cc2fca16a52cc45586e12ca09730fb285b943bca3c792de48296c2cb6155b057987bcc2fe6084b0aa587e2cf03608912eb29406af0371d890468896cc3f22715511c15406e10021d890f28822442e221e4911c187884195157eb8ff8901844afa6e64bdf5c25942aca0b453bc2913542c1a766b36b590dace5d64a6b04b28794c80c20cf30b79827ccdcca0af30f79857cc2e5a0c0904e58206c2a960b8b0b658796c2e9e55650648822e42da63b03052c8e20ae5d70965063b856dc3d6e1e6d064885f1411727b6b0fb2923ac4b663f73306097dacfed548eb91c18bfcc12aa0851183e82342fed71e633c4457dae3ab60b5b057987bcc2b160a5b060d8b732f6d708012de48a17411a225b304288bfcc1301436b84b2965ac9cd61eb6b6b5dd0748ad54d6ba698944d4918a1eb722b5cf2e49951796bab3582592b2d709652b3582594f7ca1f2f24d29231479724ca90ba7939ae11725bacbb35c966cc959566b8f39825cc3eca16e50ef296f2444b54a6ba03087d942dca5daab135c2234e161426ba68e90184b8d763993df25b1aec8566dab06168cb143dae2d4738355e1ae130265150f245a1ae2d3e08ad0bdb5c1ae3bde606aa835c26942da5606b864e8254cc75616a30f5182f4c152e083f0629858b4115a16270edf85ddc2db65a2b16be58eae3c7e1de736b485b7abb571de5142e5b6ae2aca5d2b0adc87cfc2dae5eab255582eb4102e088f0ff787e7c10fe157f2d558577abd571f4505b385fdc15de081f0b0f87c7c13de5aab848697aa4da394aab844185cfc2aca0b4504cf8579c2c7e16df0f869dcac2bde1ed70ef385b7c121e7785049f828fc9b526d1cb055c796ccef940ab842a82d041a6a1dbd344194a62ee5768192d958583c3bbe5da9043b56cae96560b6104bb52cae10020b6112ae85984156e5ea904c0574ae133e16df0b6b85cfc8a5615ef3c95514ae3e1a6e98bc95c7c34a03a788516a3878fc18ee090f049f858fc3dae1de70ef787cfc63da77853515828faf45716db2d15c2b6c6a8d6a2bb35882594e2d20ced0fb285b942bca1de532ac8a174b285742b84b287ce48d11642bafe585c8c112e0b370fc785c7c2ebe097f067f820fcff970d2d30e557f2e11067dcab7e5c5c7412da2f40bbe5c7884141a1dcd0fde8ea3af7970d2d2de5c7c349a3a477d368e99ee2a7971f0d304258f2eec8a714506685f72e2aca15b934de830b4bd960bad040b82f5c111e1fef0fcf821fc2afe15df30e5c2434e08541cb856a9a10c16695ecba8a185a7c13de0ad704f38583c3bbe1eef04ef87b9c19ae1fdf2b11831842ca2156505a282594f1c60b4f045c9a38c10ee09ad0f6f8327412a66de32a4597e841a1a7a4b38a59d52c3a8e0b470b6d8276c3cf615c70b138289c52920d23059182df414e60c330599913c4160a0c92baa5d992c2af61ddb05e39cda419222f8123e082342e297156519138eb242db60abb1070822541a0e1ddb0abd9992e8e9277530be75e92e2aca095305e2828543fca778b0ea382d1c2e8e16db04ed8776c2e761e7b04038571c3f8e1627059d85aec52920859069182c8c11660c33225987ecc8e11778b84a98eb242db60d3b055d876ec14f609fb0bfd8309ced160c333ac585f3c5f02377923a45d62eeea6097b0abd875ece73209db0eed82f6cf4b2083b060382f1c11760d2720199ed641a45768b85c48559412a61ed30f99822cc114a0b230b6482f1c3bb6157b04938a52410b247493c6898562a9170b890ab28254c2c1a66b1283987b64d58653f30ff29d82c3da60b250f99822cc114a690b23a4879ec2af61d7b0b6d8776c17b60abb04fd85fec184e0bc7069385b243f721e2322788770c19260899372a5a42e3a8e0b470b6d8276c3cf6162705138a52489e20a9929e25d82e12a60c3305e19efccb016294923a48751c168e174721f485b6c13b61ddb0ff485cec100e1fc70b1382cec2d7644b2ac05c79ec12f61d7b0b6d8276c17b60d3b055d8fa7cea420c070413822ec1a4e1fe922595efce10b21e7b0b6d8ca7c13227892a9f9c559412a665f3061982994644e47490f3d9b7242af565f385c4825942aca0a333479821643cf6097b0abd85b6c13b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60db34349956410360c1b057987bcc19961d6b04f587a6c14b60c4b0ae5859ac2d360b5b2ecb9ea5c1302162106908788489ce0a0d14329565c3d86609caecbc2004932e6f1730cb5d65e2d2244c4aacbc762412ca1e490ad29ffc2b32f080105a09589a932f0a593a4b9925c1301619784008762412ca17392f6682d042d2209810f248569474d57a978400822743ca61fff05a09b79aa52f0801048e8bbe43ce20ca9058485884fb51749784008588489cd649784008762412ca0b410ba087d04898a1e490f3882c243dca08e50aac5bc5e10021d890b108294413021e4905a091312b62f0965247382ce43bca1765067287b9411721f390aa882d44c22e1def16a39245c18ee40613ba29b6c2922f15ad3f1287b5c8bcd61178400855943cda50170fb38755c2c3e17ef1f628553cd3f27a5b30fc82d1476ba081b05db857cc15e660db0676856b43bd61d6b0f4d8594c89ce15a311c185d0411821d4ca80bcb51c8d4e1f1d040d8306c15e61ef30679875ac13d6091b0f4d8296c1896166b057590184f4ce51e70ad69f8948bcd6de78ba0823042eea1d4d0b1e8c1228bcf0c0105c491e74142216110f089866aa3cf080104bb829dc2b4e1eb704db833b474021e7b0abd85b6c3bb61d470b9382f1c89ce23830ba08230492523cbd0b268c5743c4608cd06618283289cf0801044e83484ef9568e7a68e9018291cf1565044e8794caace1e830ac18245c146e161f05a2856e4b6ce09770ad691e72b6cf1d892030833cc2de609f3057987bcc2be60a6b05b582e2cf562396aaab3d659c3fe240613ba293062b2cf156516a39599cecce6e670adc877bc3bce5bdd063b5b99e2aca15b93d335d99e2b5a0c76ab33c79b48d4e736935335e99e2b2e15ad3eae5a99e10021d8904b2822743ffe41c7383e9836c70ca081b060d82bcc3de6158b04a5875ac13d61e9b0585859ac2b360b5b2cd3822442e221e51136a87924470609ed06908788419521ff5050687594174a4ca10fda829d413861fbd0699877343cc63b790b5885932b34f08010ec4822744b6608d13ea388e0c3f2217410460879243a9a17750b1e96fc28d4f156506169dd14738a3ec52da2856e48f3962a785c48559412a60b4d0b569ebec3e8a1ec504e2857143b8a0b670fb38255c3aae17f705778207c2c3e1f1f34c383184db0e2d470adc9de1c2c1a54c70aa78ed742ca60a530ad182b8c16261def0f3699b1c2e5a5ec73293c20043cda41c73ee382c7413da1eed331382bcc2c160a6b12d982344470615f52b13c23042ae9662784008762412ca089d0f298562c3ed6091b0b8d8296c3c923b790b69858948f8e1e0b048587bcc2be60c4b0b3582d6c193649290be49c4a4845223830bc6825741a4209212903855d28f8f080112d99e06c47060a4b0ba0823042be616eb0aa65f71e1002081b060d8586c15e61ef30ef987dac15d60d0b1dbc896cc47061741046085532838f09650af29586abd8f09110b8888e0c14422f01266359b1e10026e6539b49c1f476f260db0f2685d0413020a2112d98bc0412224cc7842c89be43eb154c7840083244df0e5f4739b49c1f44b663b7911c185d04118253fb0ef757d1e12ca67470af282874ac361deeb3a3c2594b28e08e50ef7879b4968f5f6b3ea39111c14b676470aad5f51e10360c1b0b0d82bcc3de61df30ac58312c1a16781aaca3c77bcd28f1e6d2fb59691c163a444704f687bb414b6155b12629d91e15e617f30b058212c3f16781aad23c259410360c1b0b0d82bcc3de61df30ac58312c1a1608d13c0d87e443aca6aa0a223c794c163a2dcd0f768562c2da60af33c448590c14d60b8d0bba5be1ed1b67a5b0ef75de1e193a575d368897c1c10b21e2706938ed7413b60bdb063d87a1c8b6a1ebd0ada5b61e1672156505a282594193a08b93fae9aa1c2a9d698784b285594193a62070ff885d14d4aa1faf324382ce43e7208b90ee78553c3bc23a013543ced743cf6097b052985b6c13b60b130ea3833ec17ba1d430bf482362c90f60070ab287ae43bc23b5d052982b8cbe0e160d250a8f1e49e0d5f07a1868b8f4cc214f0784008762412ca089d0f298de1c553629cb35d28582c3c16090b057987bcc2be60cf30ac585c6c1896166b05ad87fac19360aad2114879b4163a09ed0f76879242da66e078448858942f927129249485e3412ba09810aba85f541632520784fa825f2c40f156505db82d142b72400730039dfecdb1216db056d8751c7972405d0eed87eec1a0e24b8b003d80742a9d400784b2877943dca170d392d877baeff70c8d0af090c34aeba6d110b6d8751cc0414bfb8f8d9c664193553fb8f369436ac7f71d89058e827b48bf60af30ac58296c3c92169116e6517ee10961d5b3fb5975942d220cb10be4547ee10020cd127c282b42fdf709650fb285b9478f2285d2de48556c6af25942bd7dc559484f615b90ab282d148af66cfb0f5382b9c182e7dbab67dc20043b12096533bd91eec3da209d10ae887e24109208373bc29d9ac2e1a09970b6b8315c2f0a172d237482c22cef70801044e82a54132a1f573bc29d9ac2e1a17b704cf9b5ac54fa0b2f0f3685cc42c9a39411cfe515ee12ca089d0f2987c8c19460aa3064b85cdcef0a766b05bb85cfcdad615af0bc2879b42e5a17310f67879342f8a1eeb0abc85fcc1655427b8400825942aca089d04b4875a42f4e179705a2856e4ecd67b950f7b82adc121e6d6b0bc285cc411ee2bfd045c832442f8a71150aac51eee3b121565339d82d142b727dbb36dd831242c2e6e3abeddc5d9c122e6e3ab6ddd16ecccb6778504bb876dcdc7545bb8ec4825943ca644bb371d82314158a16c50aab9d9ac125e15ef36b585e142e5a173104a7822e4192272bb3ac487c22e5770c612030833cc15e609cb0f15855642af20ae90ad19262410b144bb844e8794c3d061583051b85c34127e6d6b0f368333c19224b2105ba90184563a0a6ab39dc762412ca15650f2985eb43f5a1fe7060b85f5c168a15b93dca9d9ac2cee0caf0b86858fc4cfa) (ReplayFast.packedGroup 6 0x1fdb0ea3833ec1176098705ee85d543a861eb50b6c85f34142a0988adb7c20043b120965044e8794c55366ba514e59fbeca26a4a150b058782c12160b1d046782bcc3de615f304f687bb476ba0cf30ac585c6c1896166b05ad8326c2da60a530f24908a415c66e06a537c2b6c2fb616db0fed8231ce5517c6f842c9ba743f316c6f9962961bc2c1a1e3f3237c5cb49a3a66b13197561be3c7e172d37d78318480c24d1d33d7930dc2d5a0abeb7d7d7be4a02a09650f729a5dacf5f156505a29de1af75f1e6d3e2b56ebe193a0953231785c8c2d461ea30be98225c152e0b370f9b87e3c2e3e175f04bf833fcea5e7aaf3f5785ddca35f0d0d30d7dcda49832632ebf57c55942e8a15ad13238589c2db60adb055d90cd2f55f15650b069cda4dcca7bb1306d98cbc2eee17450ad68991cf0aa1627059385b6c3fb60adb055d832ec460a4e2f1070944542b1209890edf85dbc14620c710f9f833b498521e6d040d91f1415e6345f04f5939dac65f0965203089ba4539638650f7295292ea5f0c2d0fc98589c2db60adb3317876fc9c5e17770b9687cfac25f0c011e5c821643f320c991cb1538be2aca174511828b5f2cc5f0a2d0f9f518be10021d89315390f3c1502168104e88574417a20837069b8275c805e0a2d0b6b550be19da5fceb217c794c15161e8b0579857cc14b60a1b1e3c9bf2c3e39402f867685b5cbf9f089d0f36930a410360c1b057987bcc13d6091b0575827343d9a164d053e9ad3a879f08010ec485594a69e0881064085f843fc20811060883124149216a705b38585c3e2e0be725a7824b4168a15b92d678583419da15e7206782272b59f15e73e678318479727c8937108210ce6217ccfac678343411a2160b068582bcc3be60a5b0b0d9fe22b19f0965045c87ce410ce0a673aa18e802819f1e6d26148206c18360af30f79875ac1236166b0ffa9b0742ae96b4f8f2a82572969f1565392b8269aa69f15652d278305c2fae1f0f040f85e7c197e454f392b859da8a9f092d28a7901841a1a0cf31da09a6c2a29f0d0d34d88206c2c360af30ef9833cc1a16464f3198858fa8c9f09650f72947eab49f478f0fa285d9c2aae0bf7047782fbc7a4a578f04b285c34c09e1de50f729a13ce28263310af75a13e80c20cf305798206ce281604fa7c79018419e60af3040d9de3a9f1f2a9b3bc7d30a42bdd578f8ab29c95c3b6d478f844e9cfdc2f4e17970bfb85a3c2f1e159d0fce82c3cc81e0c613ac75363e2de22b30bac7c25942aca0b450adc9d03c125a170d39b496994121e1e6d3647877942eca0ce50aa882d44d3f2081b060d82bcc3de6158b0625833b4851e09310be450a3e3b121e490f389ffc2d91f1d8904b28794c3cda0ced306d930a4cab2081b060d82bcc3de61d6b04f587a6c17360a5b066d8312c2cd6169b0acd8f1e4f81e490f0bc4824c4112208d1300a85f2411ca1d650b129d8dc2da66ee50ab1877d48ee20ccd2b505243e3b1209650fff879243f221e7104689ffc4ab2e1d6505b282e9499421ea505848270c10260c0d33b8829d43b1a4808be07c7624192275972607d78c411a1740f855b856b49cb9640f8ab282d142b72700f055b856b4b7b9700f84968762412ca170d2d3289ba46f0e38670f728206c9b421f0905798562c3c92093104875cfde2aca6e372b3b9d7dc122e0a370b0f9c95c12ed75f796a39b5dcedee0aef0f8f85fbc2e1a0ced20fb8aa6c98521deea0fbc25943bca176506729d3dc3bdd76f7a37b8325ca4ae0b76a37bc2594c6ee0b390ef285d9419ca6b77292b829dc2f6e170d0676831dce9ef0a2d0f369cd1498524d1d32ac8206c18360af30f798312c81ef08013bbb822449252242b0fa85ddde10021d8929328792416e23ecb1f355adde2b4e15ad3f12877848bcd6377babb915dcecce6257063b5b5de2b2e1de137335d5de15ce7c351ce2905da8aef52570bdb91d14d2ef170d250a90b14e6d23c79208e505de12ca160d31629b9de2bca796aa73bc2f543fc61dccab3bc7fc4ee8a43b704cf82594c0ee0b390ef287b9411721f39049f8779cd0ee1def0f6b85594168a174f0fe79f224f56d68778b068ee7c5ad6173f3a52581de127e089d0f2998edc2c1a53b704518328c2b7e29cb154d8582c91a20af305b6943c2a76f26e91bc358ede658a59b6a1dbc5594113a1e533f5b859743ea615bf38db926dc2b7259b7a0e683434a28949b7a35b82592e36f09650b06930a465ae2b06bf5bc2274a96e0c5d0b5f9cadc12ca6ab7235bc7b94bfa17ab7baa18f2e474016ab78b869cd14c23972b784b285794560e6fd12de882a2c15e6158b0eb5924c2a96f080104b282274ea6e5337054a87a54132a099d2f9b857943bca69c4af9bc794c3ffe170d0f369023470ce61f91c588306c2be61ef30b758e122a66f096525349b4dc3dca170d28925b4de560e170d34fc5d4de3b3e7b5504b287b942bca0d0d31e55a4de94d20d1d040d8286c15e615f306798562ce4c96e37863085c34cbad76378ec48562c14b61e491e3c824c41a3a23dd05845c8de12620b08a91bc20043c4208090fa6826041182164ca61bc75442ea2089d0f299018419e616f304f982bcc3de615f304258206c2a960b8b0f2d99f5c11460ca338ab59f5e3b1209650f298f1e4bbae0d1d0b7682bb43c9216d3049896792bbaf75d70ec45b75e3cf62e3d39cc5d75e2ada2c5f37785975e10021565044e9755c152a16950f4a8265415ce1f5705778297c16be099d0bce8767cc9ae17b70ba2856b443a2099f17248f1e44c120a5b0b2d82054142a0b15057987bcc913964d78496833b4cab209653dab82bcc1036171d048e94ec43ce61f6513148596c3ce21f910f798552c64c97b578f2987ffc3ad609eb0f4d87fd47ce216cd04288ca3abaaf089d0f2996c5c11460ca3064b85cdc3e3e15bf352b824b4e2af1d892030833cc2de609f3057987bcc2be6081b0af582e2ccee21e4905b692342d4af156505bb9c95e2e8a52578ad69895e2aca15b92dee5f15e100209650f29833b4d1a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9d1aa382b6c2bb617db0b6d8776c3fb6162704538231d58822d30ee20c3274e60a673f5620c300c16060bdcc620c7ffc1a5a0a2d0bef9a2fc137de441864e87ffc7dda0c030581834b417ba1d470ba38231cce7e16db0eed87f6c137e173b0b5d85f6c13125115063882dbc121a089d23be982ac2be61deb068d82b554f020d350ff192dc34f030ced056a877330f031fff3982826fc145aa38175c0c5cec11760cbb0b6d82f6c3fb61d470ebd82c9cf8dda3818ac48262414620c710686934748efa60ab0af98202c2e9608cb069587cac3bd60d1b040083004171209650ab28227412a61fff7f8085f7cb7966d1d4040953fc16def7010b6d82b6c1a760abb057d8281c184e172776408550414420ba10578826043f3216c9052a855ec3af60c2905d882cd43bb60bdb04d7827541a0e0d270ac282574112a0a5313238aa8412c608730571ab4043db21e64f640c200418020965044e87ffc3a8217b10be082604135e0859163e857542b0a1d7b059a8d76417b617bd0ede8349c154215cd05298991c3b22098d568060207be020c00ff80c30059e02df018ea385b6c3cf62541116473c07ae0216db7b80c79ec2c4e7c6eeb80c7ffc15b60d3b057d8281c184e17273dbfbac0416dd9b01adaf98f2bd6030c0104b287ffc935a09af0ac2b0c041a4e0bdb0ebd9ec3386030a5313238aa8415c615a35680a5804b189ad01860082e242aca09530fff830bc8e92097b0abd8276c3bb608270683bf8042a8217f10ea08e37418ca16a905e287ccc653e0b790671825642fba09e8ff00c30042aca0a210ad082e841a720aa5053285814192609bd0b8c6580610020c0104b285594113a0c9d0f6c85a942c0a1619048c878643f32095d04c0855ec2fba1d410fa08776c17ba1541110e8341c3c260af105e289cc3980355613f578294cdac209870fed82decf8dda4018ab282ce4162a54bf060082e2412ca15650fff826fc145a0d0d268e982ac2be6162b069587cac3bd65cbf0b5c832e42d9e0c2f315f858d4efda601d21df953fc16de16a53f7f8562413120a3135bf85614135e0bb10bd8922b42a820af10b6482aec3d7616db0fed8589c194e7a60bf7fc200412ca1fff065d9f1543fb609af059385f142b0a0a532cbe931fc15c609730ba0832c4470660090f10834843b9954ffb87f85cec197616db0fed85c9c164e4fe4b87fc327413127b7f0b6d879ec2c4e0a53132385c4c2e0a0bdd0b5e85e62f6ff0adb055d94452d6ff09650fff9b9fc16de17b938bf826bc2f8a15790ad18594c2c4e0b270b6d87f6c15b60abb065d94452e2ff0c010bd8922b4f8aa154104f882622dcff0c0105c4825943ffe16a5263f826bc176217b124569f1542a8209890578831c42d922ac527df531fe12ca17c52cbe825cc78f20a5b0b2d8556c15e61ef30bf98212c2a961f8b3a7187c44c0294fbf84b28294c4c8e0ae30ad1830142c0a0bb9048c878642f8a5f09110e50efe12ca1fff0ea385d1c118e69950b6d8776c3fb609af0b9d8589c2d7617db0be28562413120a5313239445414620c7105718568c16de16a50ac285814443a09190f0c97c22c57f1fff0bef9b474a7955cbf8fff83184c17e74bf8ef085f7aa97f1fff345f85f7c121a40bf305f5a2fef72a5c9504639c654ce7d60bf86969fc12817f1fff06309cc1419fa673f2e4a9ef2c2fbd673f8ea389b1440617b3f860085594193a08f32aaf832542b2a1d95067385b9c2eae08d70607833bc2dde085f062f8797c12be1f5f046f8210419ba0d0d0adc8220c176a763ea71fdb9dc12c9763fae1f830b4eabe78253e1f87a7cc44a423f04d682e7c98be159ea11fdb57c3f6d7c3f8ad699d7ab87f156530ef82e7ce6be1e9f2eef87edc2e8a1de10f5a8321c150e16870f438261c2db609db0eed82f6c3fb60d3b055d8309c2d8e0d0705e3822ec1a4e0b7b10708294cdbbe0988aeefc24b4c35d6ddf84a987e6410b21705064985fc43da61fb3262c8e37293bf681d059a85e542d1961df8ab299d7c2e8a159f3daf87a7cf5be0d2705ed87a1c85bd7adf85298594c12267cdf0b9385b6c190e42df8ef087ad2f9bf156504a9830cc16661f330ef087ad4190e168704c385b6c3bb61fdb055d87b1c1a0e0bc705bd88384112a1e232dcc87e62cebf1fb732378567af6bf0d2d382156d7e12ca15e50ef29fbeae6bf162d3055857cc13e66d1d2b0e9a8aadabf1e9f3e21953e2eabf4d1d0acf5557e2aca0c9d04a99c67c2dba168305c185e0c3fa608330f0b8345c186e16370f478287c2cbe1fbf057f823743ba60b45044199e7c185a745f0abb856b417be61cb069f5317e2f2a41caba2fc3434f0be0bdf05b09ee7af0bf09650ab285ab43d7e0d3f32179347480c25bd10f7285e142b725bc1300e82b3acf3f739f2dcf855daf73f501d05ef56e7e1a1a61af0b96834fae73f799f19628788c2b8e0bc70b6d8776c15b60abb061387cec124e4514bccfc55942b721e233d158571ae33f0b890ab28254cd8d616350f8196ebc175a0a6d0b368205c142e0bd70feb8223c3fde1f9f043f855fc3afe6c6f0f3b85d142b5a411f19628778412ca170d37329cda4e23e1de50bb28339411721f390467820bc74021e7b0b6d9836c70ca0adb040d8306c903e0af30f7982afc3ad609eb0f4d859ac2d360ced228f9d3dc3c7d451f84009d25c13021e3f0f369ea5ae23f29cb0f1f9847e3cda6a66a08fc55942b726e1eaf0fdd0a43c916e1f84b2878fc145a31c52caa825bc3bc267af0b06879b494de481f3f778579411ca158505579107c119e0c9125a39f7b2883f3b5d0ef490724e0320858a40fc300412ca1565064e822e43e7208cf04178ed74740226470529879ec12f61d7b05bd82c4c2db609db05ed87f6c3a8e0cfb045d8261c17ba1d430b5e82af43d6a0c350be685504131222cb050a82f042db17eefadb79071cadde08cf06489a51aaddf0c010ab28327476ba264705298568c15c60b133293824442e22238305108bc042a8208590f3d825ec3af60b7b0b6d8276c17b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef30fb58296c15d63b79510893f14d2ee095d04de876f417ba1d93040c85fa418c6fbe10f276a4463ffe0b3f69088e19410360c1b057987bcc14b60cdb05ada584441c216bb3a518776c2e9e15db064891d2411a208510fe76584612ca089d0f29bbd85aac21f2f62b0a69843b26083d0bd1825742da615bd04d295a83a4230965045c87ce465a5a211844e879b596c24fc504ae876f42b7a1d9305d1af78398231fff0bef8594412ca089d0fd485c34dcca302739b48d47dcbc216df0f36b2d843e3a0cfd040d8306c15e61ef30fb58296c2cd60aeb0b4d8ede49f8a095d04de876f42b7a1d930ad182e8c18c6172f4ef0af784d2eebbe105a7bef8619225a46ddf0c20042aca09590ef482494f52e085904c0879ec144225b30b6d99484bd8e177b2711879637bc309656ef0c5d94a1319de18ab28d51c9a520889056d82d3c2db61de9049289e7bcbc3aee142f0831849c8985e19bc9bd384e41229492da093915fdc20b4f0648896cd83c2df610b978838447c264d0e0f0c5b7c3cda48eaff70cd4743bd216df0637a0d842e5daee184b2822e43e720b4f0be7a9b85e9c27209171969b866a8e1f61056d89ecc2db62ec73e4466b86185a1f2d0596b4b8515c31de152b07cb863bc2083ed970c7ffce97dd2e19bc985945e9c282e1155170b867c060c2ec170cc724658a170d0f9f825954ac294e1045c87ce5a9c1f4e18ba38a4a4ce7dd4e19f40883cb29c31565787087c54102a0a1510708c89d52c216bb0eed8576c7c065dd11fa57c386ce7e3e811f01bbd847e95e0e1b904bbd8410b21f990f17877c5cac1df618b979c825dec38b6132686bd8612ca089d0f2987e8c1746095d0b69922242d861da52b5061d862e4e26c512986ed862b12098905d885ec42be25e54e5b0c79b4cf898b61856d8d3f42db615f10f7885cec56621588e1b0cc0ac1435836185968318c3cda7bb11a8f8764c3e3a081b060d82bcc3de69960eab0c29bce412241ef2b0cd3f4f1a1a5618f9685b7b8ac3351f360461586f67e1efefcb0c55943a8a0c831a196658614b60b5b4d306a5862aca3e8134328c89c142a673ee8b0decfc3d2d91618f56828fbc2c308250b6968586f67e17fee0b0c56b5d4427c093a8a855943e2a7c0904538329c3bb61fdb0aed87aeca22996618b27945545a8ef0614bd093c53f4c31fff6e3085f7bb4c31e5505266698612ca089d0f299a9943bc609e304ae85b4c3ada08253cf2689863ffeac61058b609863ca6179b1ab38216bb8c37b3f061f671863d5a656129c86b186f67e1696e630d119417258c61860091cc4de626dd71e5c856d4136a1f9905aa93f83f0c30c0b338c8282bb0c3160b068582bcc3be60a5b0b0d97623e0c30a9373d0afe8412ca96210600832742ed21f6905cc6fe8612a61e7b0abd9e3d43af5afa1c6908343b9f43095305e38229c1a464e91059165e861a5a0d0ef3d0c25942c1afda175d087ea4f67e16b70b968343bd74309650fd49ecfc3cd20ba705cb87fdc141e0c8f04c78213d074361af0b5b7f68618020965064eb5a85c342088d0fd49ecfc128217690fb482e043f021f5d056e82e643bc21e7b04bd82dec2db609db0fed8221c3e0e0987051a823543d69e1a184b2a588412ca1e6905d382e5c3fee0a0f06478263c109e170f0f0787ea4e6bdd6a1860083275ec42e62104a0879a42ed21f69047482e9c3f4e0b970ffb8283c191e098f042782e043eba0add0687bcc843c1e0d2d05c4825942aca095305cc879ec12f6157b0ebd85b6c13b61ddb05ed82aec2b0e1ec70b93833ec3e0e17870413858ec1a0e084705e38349c41c21f550b298294c5c060ce3048987ccc16661733044a823643c460cf70be1828e418ca16c96d90831843f5208b93eaa76c8617120bed3292820a46d9616d105467cc86111a1de105cc8ca8c12f61d7b05bd8276c17b61fdb0f838349c130e08d518e88294b1a4309650b5b85ea42e5ace210f8185ab4173209530f3d825ec2af61d7b0b6d8276c3bb60bdb0b938209c178e0d270b298b80c13ee0ce3059982c8c2c1a4d1d21ac901855f81ce218f0782435ef81f6218600825942c8296218fd49ecfbcc4331c93d9f698862aca16b95d10618862aca0cb923a46e88665f21f98ed10c7ffca03a17def510c7ffc167e9dc10ebb85cb570420b390f069347480c215650fff85ae42d9e601d315f6708680c21d510ba8833cc2de609f3057987bcc2be6084b040d8552c17161e5b33eb6e0862aca0b456be0bc08419fa3eed05b0b1f03e0430d0d04b287ffc86b24d1d2030abf04135e59ad12cd826fcb7a21ee54d806bf0612ca17310bc287c23ef834d1d5be0df10ca039d7c18630a1f0419fa3eed63e0c2434b7f187c1dde082434a039bbc18fff85f7c79720adb0aed85f6c2db61ddb0fed8589c114e08c727f29e98416de09af202c98e64e3499dc18ab287fc42e8aa40164e082054142a20e121e48c89c157616bb0b6d8776c3cf615db54e08d51cf8dda9c1d62083273938309650fffa3105548209bf7c60b13043bca1ee5045c87ce42d9e0c2f5b60833f47dda1f0d268e9b474c009b6c18fffbae047402158904c4879ec3af60a310638a02042db60bdb2a7f82b6c1a760afb061385c9c1a4e0b6f3d308294c4c8e2aa104d782b8c2b46d4c10af9982ac2c1a1f0d660085f7ba983174b0465834ac3e56ad00e260e1e0419fae440fc60c7ffc18c274bf05c48259412a61fff1aa387d8415c20adb0f6d8576c2fb61f0d0b6d8276c3bb61fdb268e91df4c1561e3b0b9d8201c3c0e1627059d8581c144e08a70463857cc2e9608cb069587cac2dd61deb068d8326cc7720cfd05298991c9fca7a6105718568c16de09af0ac2bb9050a8216890bf88252471ba0bc50f998329416f209595320615061712156504a987ffc10e20949061482254154a08730f328324c3db209bd0f7e8d76418aa15d504a685c64119a1604f720c200414620ab10b448260418e215d5059a856342b99a6418400822743ffe0a3d0f7e827a413aa09c1059a6a907b882) (ReplayFast.packedGroup 6 0xaf30f798562c19960a2b0eb58296c16160c4b0ae5824ac2b360b5b7fb8bc3c591e31f3904288dd93e1e31d8904b2b6dc414b208b9318c83244a50a4c0effb8c7624113a1fff56689dc6534c217930bdc876f413fa0a3d1fc19a7943af215c90f5861dc6e856432145b8b6dc62fce09e70ad3afc443bc2f960c5b8ecdc418edf371851e827a366e33ca972d874dc6113a1e6d5fd885c34e6d230271a8fb2d843e3a081b060d82bcc3de6158b0eb587dac14b60cdb062582bac76f24fc56d588257372e309650bd4946bb32e3170d3d2d7a5c612ca1565044e8794c3ffe15ff0b8b824dc171e0d1f0eaf859fc11fe09bf743887ea42e1aac91373296994e6d230271a8fb21c43fe27a5b20308acace85617092a5290c84dd4a0b390617831c4d7d2171d3d4485b3c19fa1d6d13148f0bc7bd209b305798762c3b26ed5104cd87bcc12ba0b630445826f418f24861067882dbc14420a450bd282264a549e87184c2b96c4f8c9c8718ab287ffc3aee1d454048741c62aca0bdf4fd8baec340e3096504c282115cb621576dfd8c2c353362fe90cfd8c2c35fd22afb184b285ea498327c42fbd8c32b4165a1565064e8254d57621edd04ee87f4c10660d170b1bbaec717621576d5d8c343c2b3ef3b0c5d8c7515cb61f3b19122878fc2aca1d4515c2877bc3bcebb30c1d8c327410b21f99040c8be4b3b630c010ea38231c2db61fdb0f3d85f6c3f324ced042c796c63fe2bb31695887835b3620b2d069f766c75922c9b0ccd8cc09c983241095198726c612ca089d0fd49cda4604e351f1c329836ce0fa081b060d8ede415e61ef30ac58252c3ad60a5b066d8312c1a7e1e6d59e882575b56286b18f7282d9411ca85d0ed58c22743ca6cb615108876f4177a15bd65a88de1ba5631e2d4a588783412ca1fa9069f879b534a21ee505b282395b061acb186058282c15e615f30ac589ac4c3f194b18586ae1456e62e0b104b282b9413ca26b10ac582e2c15e615f30bcd8756c1a36e331208482e4bc163096530fc8e19c604ef2d10af98306c11ca08eb0ef587bcc2d1a0b5b5a986dcc62f2a477d43988c09c82120ad5069a61cc612ca09e57c286ecc612caead10f728279416ca08e50fc282e15ca620b0d0f96ab243c663dd51044e68cc6100217952e9091df41a6a081b069082bcc13021f6b0ba08ede4c479b531844e984a53aa27770f298e7b4520620b4d7b18614c7226272090ea385d1c118e16db0eed87f6c2e760a470b5d85f6d9c61913185f68807d692226ed0f3d875ec2db60bdb056d82aec2c8ece319070876b4a229f631844eae0c43c1a736918139306570a261f91c33857cc10360c1b0645823ac3bd60af30f7985a342b16094b05ad88de4b2866129280d825744b6608d156a887e443ee24764c618c200418021d8905c482ec42f6216c90aa0834a4144240c2dc18c79b5b0631e0d4ae88e19bd0630c010fcc82165a06216990ff48a003a063690d064e640c63ffefed16be8857fc137e17df04d782dbc3be21ead1bc9bd38469fa74656f8898c13afa3156555e8876fc107e176f0ef88320c3d5a15b91bc98d3f4dc11abd19962b4f45eba216def9e8c79b5aba1b3d18fd1b6983a7a30c8374e8822bc2cde201f5a4889bb43cf616db056d82aec41c2511548b0bd7463cda1e0d6ae8ce1952ba3081b05798562c129685d18ec49a5dcfa8e08911c549406bd3a31ead1bc9bd384b6821f997070883842d761ddb0aed97744f1a21e2eff68c31842e1a1de1272267b46185a1e2d059685c3515c2a5617d688aa8c190661251992859446f2682e0fd68c55943ffe32c5065cb0b83d5a3f1914568878b466498ad1c648a8b43e5a330271a8f9042417264e650bc968b4706a21e0d04b287ea4e6d230271a8fb4344147dacd184008762412ca089d0f2987ffc17261d9376a885e8c13fa16d305de856f43dda50995ef082834174a37870b109e1aba1a3089d0f2987ffc3cdacb610f8e8206c18360a1b057987bcc2be6158b0eb587dac14b60cdb062582bac19363b79510893f14d2ee09fd0ede82ef42b7acb518ec982e8c2da609652b5087bb43aca0a0d0f289e06b06a3ba510b86ae145aaa1dd518af1a75475aa2095cf6a8da3941139ad518f2987b8c9cca16d306218d8abaaa30965044e87ea4604e351f30fc8e19c2be6081b060d823ac3bd60af30f7985a342b16094b0b3582d6cc2520ced04aeb79449cca48e4ef28c2594113a1e530ec985e4c3dc61fdd061e85b4c6c561d6d0672875942eea501b1bc36e9463cda170d4d28c7624113a1e530fffae145f0a230271a8f987e470cecb610af98206c18361deb057987bcc2b160cdb0b3585a6d48a24e65041e82e8d6722095cd228c764c3dc615e378287e147c0a20964dc28c296c2ab60af30bf98206c3f1626b11c337c14612ca1e530b69a3e45c0a30ba9057289ac42b160b8b0579857cc1036179b0ead8346ddb218f91840082274604e351f30fc8e19d96c2095d0af98306c3fba0c3d0b8585bac3de61d4d0b3582d6ce649b3918b69856f4177a0aed1460a96442f66098d0f219328466821774f6c8c79b51b2254c50f0e63646113a1e530ec985e4c3b7a1ee33e0e696463b120d1d0b668206c18361d8d057987bcc88420c4b26509787be3231fff05a6a6b85992215ff5f4883185e5c2fe918586b92437d230965044e8794c3f52170d18138d47d5922083f0f568320c6f2629491c329c1f4c1b6081b1dbc82bcc14b60cdb0f9f879b596c24fc504ae876f42b7a1d9305d1abd842da650990517826941132176ed648c58d5a121cc91c048a32462c6a0b0d68486d246193a2949388682163c923f89113589a094604e4108fc48c22742b160b8b0579857cc2f5609f3068d8a29c82127f18e848c25942ca21fa937329b47473dd8091e38882ce5be21bf118f5685b7bbe2309650ab287ffc2b7216b9065c85b3c185e1fa90b8683244e6d26032e388c2594113a0c9d660887ab43bc237937a709d194b6821fa90b868c09ce6d2351f5488879b596c21f1d040d8306c15e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf30f798322c2b16094b05adb6ea43dca0b65047282114170ae3317754aeea63cda85d0edd4f8aa5c7519ba9ced482d9d66123867040d82bcc2b16094b51d4877bbc753bc296aa868ea612cac3a98f36af6a50d629a50ded4c2594108a9970ced4c20043b12d5a94aa487f8410220c116e14756a612ca82611fb39ad95ae52e6a90f7282d9411ca084505c28269c70ceb85130558206c183615f3057987bcc1916158b04a582d6dc662f3d17754c200419da29cb280d91d943c4208d10fc887dc3cd53c4a9260c9699470ceb85130558306c2be61ef30b85876ac11d61deb0b3582d6d8552e2a98f36a65c534a1c2a98b4682594113a1e530676984a412baed51719887b8c2da61d6d0412824cdaaa25165349b712a610021d890ff082044182216015054822743ca60ced0b8e8206c15e61d6b052d9d3934153089d0f36b7f243e3a081b060d82bcc3de61d6b0b35855d43caac82904ae75ca610021d890ff8acdc43fc208110b00834043ea2f8610bb07aca610021d8904b287b4413a215d10ee882f4412ae175705eb830dc166e0cd70641a94a4130a08450fc282e14132e1de174e885b5ca85e09d6d294c55954c5209d7237482c24132e1d450ef087ab4b682379305748a5242c3216d70f36b7f243e3a081b060d8286c15e61ef30af985cac12560aeb042d87934fa4a16930502ba7434c5382611fb385b5c113a1e6d65b087c7410360c1b057987bcc13d60a5b05758793567a24e6504ae82ef42b99fc298ac5af0a6bcca69a4ee14c2275b0c215e70f3687c7410360c1b050d82bcc3de615f30fb58246c2cd60aeb0b4d8216c76f2b3d15814825739053089d0ade82ef41019b02984b28227411a21ee5045cb2d84ddca1dbd05d18764bbf931e6d65b0b0d843e39afc98400876242c6a87c90ff08304418920a490f8b9140c2bcd87c98fffadb256792dbc98ffb8247cf67e0c9ed5e4c30043ffe0a4168b085c5b6793ddc905cb8323c109ea54918139306446ce4c5f0687777263ffee5c904ff878dc14fea54918139306446ce4c5f155179727ba927b3f56a4822dd4a923027260cae144c156386711b3857cc10360c1b0475877ac15e61ef30ac5875ac2cd69ec9056a9277b3d9308010ec4822743ca60ced056abdd236d9308010ec482a4df59209d105e892bc42dadfac9f06482d358e92ccc9044e833b415aa171d040d8286c15e615f30fb5827ac1236086b2084834d42f2a1f950b46984a412b9ccc98400876243ca617ad06369a6c4cbd2081b060d82bcc3de60cf30b359ce24b32e797cd464c76242f36085b0579857cc2b160a1b7ea4783273a92af494aa494ee410360af306798246cda3a36ced7a4da6c4cbd24c83040d7dd26d086168d0b6687b343c4240ab04c071d26113a1e530f918228c19461e9d05ce856fc3c1a1e2d067685c7410360a1b0579857cc13d677711afc7f5262e3a4b410f8e77526f67e0b7ecea4c2274e48a1e52d6a4decfc17fdcd49861687ab43bbe5b21049f75526f67e16fecaa4c25942ae6b308d2a4c7ffd729209377b10832db729315650fffb8625bc92080f05478563c171e0c4f0b878593ca2aa16b70441856e45a8e09ad78307792612ca1fff4524857fc2e2e0d1f0eaf859fc11fe1dff04df875dc5a8e09ad6d2487ea5d441da498ab287c54f81208a73594a1d831493156568c48c724f67ea16168b08cb143dfe0adf05df82a7c3eee1e0d0ea2aa625731216353bf687784b68261251bc98a524117e1e6d4ec499314171209650f36a7624163a09ed4bc487b253f120baf0fe298fec139e74a319dc85b243de234fccfc4c5594193aef61040c87fa410d20bdd2ce29b2232f131d890f24975942b160b8b0fc582bcc2be617f30ead8346c2ab6e38905d7877a4139e0c91222378e26113a0c9d3fb597794139e095d0bf4884133b1309650b0da0bc43be6162f06858b8cd076209cf05d7822e4192222f912d9923ab73130c3f74c4a66261a5a08bef4c4d30656311a989861687ab498320c3f58c4d410c117dd18984b2a58842efde18984b287ffc3fe217a9774482a3c2cfe9e89bd9f85dfbdd1315650fffbca2416721715284287ffc658a0d1f0eaf823fc3ffe15ff0b8b877fc137eea21061685ab4dcca62bef944c55943ffed7094784857fc2e2e0d1f0eaf823fc3bfe09bf05a2b3c243c1a73696a44be9855f62da20ea44c7ffc2c6a77ed0b5697994e8564321061785b3d8112612f056d8576c2fb616db0eed87f6c2c4e08a70463abc2381131e7b0ebd85b6c17b61d470b938349d5e137c09169873c263ffe588cc784decfc2e1a224530d775c2618021565064e87ffc2ed21f6904078563c171e0c4f0fae85c3c2c9e515505a2abe8366130c0104b285594193a0a937bd8ba5c5821217690fb487e9c3f2e080f054785c3c3f52170d56488783c2b720c8341d0825942aca1de10f5687514a68a32a306879949470f21df105d8877dc13ee0b8541b07042618020b8904b28559538121e410be887f442c6e1f370aeb87ea42e1aac91056b856e4190661af0acb877843d5a1d45116585cec117616db05ed8e1943a8e1d7b41788215c47c61ed741d882e1506c20a56ce04c55942b720c0104b28327535e209850f728279416ca08e5042287e14170a170d5648bdfc42b2a1d950b7385bbc18be0b9f0fdb87a7c10de1de10f56877c419061eb5064387a1c2db60bdb055d822ec7ef9f7f1860082e242acad3f10b088784413ce15a70ab3877841906386541788599c113217a50fcc8da8c2c71d3f1860082e2412a6c9f10536859b418fe1d7f0aef82afc3cee22b30557825bc3bc21ead0ef88807dd06226ed0f3d88b2c2db617b1056d8311c2a820c350fe6727c7e3e2f3d1063b7c7c618020b8904a9b96c4138a15c50f0f8227c13de17ef0fd7834bc3d5a1de10641877c4403ee8311376879ec459616db0bd882b6c2ff615410b4c87c1335e3b97118e4b4dc42e1aac9137329cda4604e351f0acf878fc3bdefcf0c178f23c412c9fcf184b2a1dc516e2386525fd8206c1836) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177f0f06bba24125a6ce4cc9cc7ffdfc7209ff058b878dc126e155f0b3fbba24125a1fff059fa04e6bcca6976ff1cc30042aca0c9d04a99ecfc2ed21f6906748203c151e158f0627877dc13ee15b9044182e643cf6097b0b6d8276c2ff6172705fda48e41866086531e4648e62aca0b253404688e62aca1fff566c830b5f0721e6905d382e5c3fee080f05078323c151e158f05c78213c189e8fd90adca5983f0731fff501cbdf643e8a0b6704ab85fdc15de081f068f87c7d1fb2e039bd9f82a7b40731fff0bf087a9c2f4e176705738305c2e2e0c9768b0a3f661526f7b0fbecc7ffd97b209ff058b878dc126e1d8f048f8557c14feabd95ca4828b45545abd98549b756397b30965796c82a4c3f0a0b850f1687cb4165a099f4f6ca27655bb20bad042f825fd43b1add9ececa976543b2081705eb8223c3fde157f4aa4697662e460897059b87e3c2e3ef7b0ececc339c2eae0c0f067787d7d2a9189d98f6885a9c2f2e15570beb85cdd2a91a1d9db6c8785c186e1e8f050f87efd7ab19ed99a818f40c46566fa50edb82ddd2a91b6d98ab2a9b6413be15b9556c69b662aca15b9556c8335c2c1e1eef0f7387f7d3da1aad98ef08320dd3a23324f96cf7525b532ea595130ab524f67e08b7066f832dd7292162d652c828b57291acd98400876243ffee8d9054085a043f12084905cb878dc1a6ed8d95c6cdecfc116dd8d98549a63663c1aa968f46cc762412ca15650f2987ffdfab20bad0bd687eb410da1fe7060b85f5c3e1e0c8f040f85e7c10be1fbf053f825fdba921677068e82a4c3f0a0b85040d8306c15e61ef30adc827ac15d6b35904ef82c35f591b3598ef08320dd3a2163f065facf44c2524a20feacc5c358ab1bd59857fa81c3bab31fff04ff82c5c2e2e09370ec782e3c123e0d1f0aaf8757c2cfee870e2ace3a65d8b2da99752ca7963b2b31fff04ff857fc162e093705c78347c2abe1d5f0b3f823fc3bfe17df0ebb826bc2b5a79557510679663ffed65904ff82c5c126e155f6d2caa963acb31565792ca89855a927b3f552c8337c196eda598f36b60c57291ea598fffb6f2354b32aa3652cc559538b2f259840782a3c2b1e0c4f0b278783c2d6e51550441856b42b72f060ce2cdecfc117dec59840082594113a0a930fc282e1530b20b690ed382fdc2f1e84599a8f96994e6d298990487661677732885904cf85cfd52d18859840087624113a1e6d0f8e8306c14361ef30af982c2c2cd60aeb4bccaa5a4152a1e9504ca824042aea68a10b2665e66113a1e530f918228c3d3a0b9d1afc6ee6610021d890ab28794c3ffe1f450b628759c2ece15570ffb823bc19de1fef050f8247c2e3e1eef0edb856e43bc20c8374e8857bc17de1e6d0f8e8206c1836161b057987bcc3be60cf30fe5875ac13d61e9b0ae5859ac15d6169b0685833b4a3f69e9911c182e44124215d93a4b67a6610021f410b8885564f52d8e99eb8cb9a6595320bf70477abf23cd331fff6d4cabf24141e155f5d4cdecfc19bdda998fff879a43b1e7b3f052772a6612ca0a930fc282e154532099f0487abf2345330801044e974842f2a081b050d8586c15e615f30ef9828ac3d16086b042d8342c3b72989957e485a54132a0d350f49903c331330801044e87ffc3d021e6904b4855a43ad21da70bd385e5c2fee0c0f044787a3c3b1e1f8f0f0082c042b3a1f9d4574a9c64161dd719844e859743cbaafc8d38cc25942aca1e6d23be87c7410360c1b050d8786c15e61ef30af985fcc2b161fcb0b9582eac3ad61f6b05cd8296c16160c4b0ae5822ac2cd60aeb0b4d8282c193609ab1dbcaf864130a1ee50472821143f0a0b85055b856e55ad281190bca988f481e216b10f4982e8d3fd208b4c08cc583c4db2e9d0df0cc25943ca6b5695df482add4fd216d3790c83395d432160f0f5685d842aca62c5136c875155ad27b154e307a8663b12623d207885724c389f2198ec4825942aca1fff540c875155ad2c4190bca988f481e208b5059a8318c2d2616b104e485dd48a061e430b7ab77842ab1c4198fff8583c13fa26d92e6285e4c18c6e9d0d40cc762412ca1e530fffa3fa42fca4ca10ad9879243b2608910aac85f243c86cae8cff4c7ffc2ec217950448990931fd309650fff85d842f2a08b905a88ffcb4fd31fff05d185e4c81e209fcddf4c762412ca1e5351f48554c17461d9323b88584c3c921ea50b3887fe347d309650ab28794c3ffe16d30b28b07a418c20b616b74827f44db20ce50eb2973142f260b930afb8318c15c61eb3052287bdd61d26ee97418831342f4a08990f3d82c242db60c71132f707a63b121e530fff87c242e124a892ac4824c43faa09fd0f24974641725d6e984b28794c3ffe0b610fea827f4172615b30f59826cc2fca1551050672ba6189a1774c574c55943ffe0b4d1c33ae145596260ab040d8306c2be60af30f79834ac3e560c9b0ac58572c121eab695ab4aeda419fa97690afbabda43dee0c45787482add11d209fd0b1a9f86311d37ed10ec47c3a75ad2df68d874c762581d21e490f12832446c79c0e984b287ffc11220c251ff977da63ffe91310b1a827f35ed309650f298318c3b2609790f71b85832ed309650f2982f8c3b26080505d1941ab76d31e530bc982e4c174652c4d5b4c25942aca09850f72821143f0a0b85055b87bdc2bee15b956b4bb5a42c6a17611bc37b5a617da8530d6b4c278418c21de11cf78583b6ad309650ab282ce43d720ab9047b82bdc192215590468875942f226aa0d4b4ebf25fcd20ba705cbacc2470ce081b05798562c1296a3a906877f9a63ffeda69058b85c5c3c6e0937068f8757c2cfe4c192d32acc2470cee871040dacdc415e6fc290ebb769a612caca690bf087a9de0d1ca698ab2856e5d652b26984b2a51a42d4e4c192d32acc2470ceb851040d82bcc2b16094b6dd487b9416ca08e50422aeea43dad946984b2aa1a419ceb3091c338206c15e6158b04a5b0ea42b3da86984b2a6ea4102ef069981393064b4ca736959848e19d70a260ab040d8306c2be6) (ReplayFast.packedGroup 6 0xbb559346fd1615ae8879368ea2013de8b8f4504ab8207d00098f45f3a282eb417aed7f8eba2d0424da3a4c24f3a2c7624113a1e536ca2b15142f5a1fad0436831b43e1e69b1040d8306c14360af30f79857cc3ad6091b05758216c2c7eb3d104aebd51417260bbd0ade85fd3ea8be545044e6d5161002089d05daa91e3ca8b0a7d0fde85fd38a8b08017efc82a05728b0bb554b47651616ae179f6bfc7a516176aa384d4a2c31842aca1e530fffa79142e4608d3066987c5c192e1737057f827fc2b728004cf22c7ffd5b0a0cfd0eccb4e15948a1d670bb38555c143e091f0b8f8320ce4121eef0463940743fb67d290edb729163ffe75696622857fc162e1717049b8763c14fe1f7f047fbb114797230013a327b1163ffecbf90bef731161906e4450bf085e9c182e091764027911610021d8904b2bde143fc20811052485a9c2c2e1e17044b9c824118e1f510fed8582c12160d0b0bed82bcc2be61df31aa38296c10b6161b04d3821155f71f785d3c285e5c2fae0a370b1ba20134f0bbb850fc7825fc19fed004ddc2e2e143f7e09df3904916f4865208c6c5c2e00142d061e8f700274e163e5a0b2d1959aa013470b08010ec4822041492a968dec2c7ffc123e0c834602bf0135b0b15650fff82ed5080aca8542c28555c123e171f0adcb8a130b0ba9850b5385e5c3eae17d7051badfe3530b15655f42875143bc209e1460298064a03275697102856e55d0ae284df42f0a14ead2ce856e42aba1619fefa84e742c55943ffe0b390adc826e42d720b17053f875dcc9d2ee04fd42c7ffc112e1f8f04bf857fdfd22da68e542c7d1416ce17f705778207c2c3eb7f8f142e9815b90ac2858656878b4720609774f6c772163b1209650ab28794c3ffe93050b248759c17ee08ef0ff78307c143e091f05a9876ddf80af9791e5c82b6c2bb63cab0b6d8776c11721f390ae38229c129e15cf1f009f224196a15ef0f3687c7410360c1b050d98cc415e61ef30af9833cc3ed60aeb0b4d87a2c76f279b957e0acf44125e1e430492877a44f0e37bec982c20043b1275696e82822041492161754b477417ec0a16357702ad4142d061e8f0fdfb69a36a0b08010ec48794d000a17ad0fd6831b43e1e17bf0ea99a6c42ceef979040d8306c1436161b057987bcc2be61df30679875ac2cd6169b0f458342c93c9ee058fff8763c14fe1f7f7f347d8163ffe50194802b5fe5b4421d76d302c559412a61d450ef082785180afc053ab498064a032e205560285a0c3fa61e8f6838788163ffe1d8f0b3f87dfdcb61fc058eb382fdc11de0c1f5b6487bbb580b6019280cb5fe3180b1f2d0f1685a7c13be1ee70f778777c2c1e9548c202c5f842f4e176705738305c122eb7f8d402ecb8480c9c805e5fc8279b100bd0054002b2fe415add005e5fc820fb200b7b9f0abb7801619060bdf0f96b2fe3000b09656bfc85fdc15de161f0f8fb80e41526157305daadfe71fb2a968ebfcc2595fbf2088f0fcf821fc2afe9e890549855cd07f2c3f979fc8577b97f378252084b7ee3e7f378252f5490424da3adfb8f1fcd0424da3a63b8e1fcc58d5dcf183f98596878fbfbf3080104b285594113af6f9054a85a543d2a0995052f82d7c1202099d5d4c82a4c2ae6a9f906418b2a472061d4510e86a7e62d3ecef90ff8825942ae61f2d0ec48267cba4240f1311e9140c18c60c1b04e485ac43de60b0ae77cda1acba7a17b6fb7ce53e4185afaf967dc8320db5f2da9905968243bf5f3089d042ea19e3b5f30965617c82a4c2ae60cad0596a9584448a15650ea2a33e42e7ebb30e17cdecfc17fedcf94cc4830fbb9f316351e22993357292b4f9271f633e6111a7b1546306d3e6143a41c7045f653e612cae679573cbfde42ae61f650b72857943bcad5496d4c9ecfcb792285d1e3c8556c2fe61f8b2ca190184c23e08beffbcea5e5aa92da993d9f82ed4983273692d32ae524c3f238670af98206c183616eb0ef582bcc3de6158b0eb587a6c1896166b0b4dbe5e57852bd78e9bcc5c9c114e16db0eed879ec2bb6174743106f5e6117e1e6d04008259505e20ced72bc9a99ce92e08b93d4b82603caf309651bc385d9419ca40f6fcbcc2594130a1ee505b2823954671a9798400822741526e17905b485a3c176a8458f0bcc22743ca6ee790f418260c2b06169d0eceb5ee3dcf30bb56d346b9e612caad490ab9a5e642be60b8b050d9ee13ccf31635423cb49e50cf30965044e8794c14ba1e8304c18560c2d3a1d9d6aa4855cdaf71d27984b282ed5e8f21e7304b9855cc3eca16e50af287795b5325bc9142e9b47444b5f479ea3cb6a65cb91d4798400822741526a479d4b482da508b1847984b2822743ca61e5d0fa9ab5242ae60bb55b64621e619e609f305f982bcc2be617f3040d85e6c3cb60b1b2084abee3bf7378252f54988949849afb9e63085e4b9f73b7b93d9fa6625f4c1b7b98f96904a3af73096569dc826143c1a1fa955dc858d42aca1d4504bb832b5cb71abb98ab28777c3e5a1d4556dc825dba77309650fd4b0ee4165a093ee1dcc25942aca15b95f5c87fc4108ad5b956dcc777c161a54f90f3087584ed31d5b98b1a87835cb73093f040087ffc3cda38b10f8e8255410360a1b158382bcc2be60cf30f458326c10b6098104fe85e4c3c420c4d05846fae610020977695c85afd9a92170d795cacae43bc230cb36d8824fc3cda38b10f8e82e5412aa081b0f5a8260415e60cd505c8976c3e5730c83595cd72143bbdd2b984008300412ca1fff559c833943dcac7390eef8320c3bc21e0d5464a1ce417c6156f049f879b471621f1d05ca8255410360c1b050d82bcc3de615f306798562c1896166b064d8260416ea09fd0510824442f260c630b57ba0c43cf6097b0b6d8276c15b60abb041da30c42a821fe9061071ce6161a5998c39cc7ffc172609fd064d857cc14367140d59cc2004127e170d36d88e2c47c120955392e934c3467309650fffa88e43fe208450ec285e15b532ea595a9c8323dba920a7eda9ce64e4116e0bff0b4b8337c196e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d94f6cac25955b2b0ba70fd4a89831b2b0801044e87ffda32a0c95054a85a543d2a0ae70fab8283c15de1f9f0b2f8557c2ebe0cdf0bdb9f8542d3dd19584b2855943ffeea9504ff857fc2e2e1e37049b82e3c1a3e1d5f053f859fc11fe1dff0bef875dc137e17450fd4a77043e2a7c090453954550ec1ea9584b2a8a55e52a1fa95c6c7ca5612ca1fa955e4a5315ba92c824d14ac5594101e0a8f0ac78313c2c9e51550f0785adc3e0617451962bc183692b09650ab287ffd242a16730f39825cc2ae61f650b72857943bca0be555e4b6a65c04aea59468a82e5c101e0a0f064782a3c131e158f05c78213c189e164f142e8f1e414b6165b057987bcc15160ceb040d8552c658ac31505a28220c183a161d7830824343c1e16ad0ad685c3c2d6eea65349b70c562aca0b450441bc1855a2a09ad346885c3b5a2b16b7750ab5c231a2b1fff590aa5455aa921f7eca8ac7835322a94c55c6c9ecfdba92d4c5056fa4093322b1fff04ff857fc3c6e0937068f8557c3abe0a7f0b3f877fc9a3a3c7921acba88414b6165b057987bcc19d6081b0aa5a1855f4c2b7c10ebb826b4d1a209bec30ac7ffc2d5a15ad04df875ddd42b4a69294b82074a46e723730046c8563ffe8561047f648563b1209650f2987ffdc9ca16490fa282314198a0ac50eb385d9c3cae155705fb87fdc11de0cef0ff78307c143e091f058f85c7d29ca0a930fd4834342acadfa554a2856e43cda09650ab2822743e3a7d31040d8306c1436161b045c87ce415e61ef30af9877cc129e15cf067987dac12360b4b049582bac3d16085b068582ed5f80abd856772876dc3a8a3a0169bc9d28c3cf6097b0abd875ec7c0220e10b6d8276c3bb60bdb04fd82fec1a0e08bb50f2ba794125e0c630abc825e41562f370f4f2c2e242aca09250ef48225418ca17a50b64821e4b349a1e5844e85e4c17260c630fd1824bc12ba84c50af182fbb9dcb0801060085594113a0c9d20309e6e55f821f09319885c247402092f051882cc476f21e7b04bd824943bd29db104c0acf442db609db051082c8412ba0adb041d82fec2a821f5104de857e4122251d305ee65397cc420c9ef272c76243ca61fff6b3282eb42f5a1fad043687f9c182e1dd70beb87c3c191e081f0bcf8217c2f7e1fbf053f879fc12fefb6571b2825942aca1fa9068e8306c14361ef30af982bac10b6c36504a2832bbf6cb096546b2b3595c6ca1fa9068e8306c14361ef30af982bac10b6c364f1b2c25943f52dd48e1b2c2594113a1f8506318764c149a1793061ea2f139acbe56506576359618c231c96ea482a4c1a1a9e44f2b2c25943f52dd49068e82a4c10360a1b0579857cc19e6091b0435a85942c1ab6650446b5d1413bda1658ab2834342b72b6654f32b8fe413bd9e6584b2be31419060b856662ba0c43cddb665fcbcbe313accb09650fffbce94130a1ee504f282d9411caaa650fbfb7e93d4cb9c2134736a9962aca0c9d04a9a51942bba1ddd0b9185a8c3d4609a305e985f4c112e0a97059b87cdc3f1e175f067fa8584152615b95ae26519748ca087f6fd269196113a1e5357d2a7e95df4a085d062e829742d061e8304c18560c2c2e0917041b828dc2c3e1e5f0b4e87675af7216feefd2c2ed5f2f19fa584c7bbe96176aa338d7d2c5594152608f36d4cb8094f67e0b9704078283c131e158f04279ff2c3c1e1f031962bc1842b5a81390b5b7ce9612ca1fa9040087ffddb4a0a810b4082e5c106e1e37069bbd31571b1eda58ec487ffd878a89a50f8b8213c13fead4915df85e6c10b60af30af98562c14360d0d0f8e85c742ada38a8c4d2c2005434a1e810ed385a3d1b8ada98d0d2c55943ffea02555e4b8095064a093705c78347c2abe1d5f0b3f87dfc11fe1dff5392858349a3a76457392875dc2e8a1fff5252826fcd3f2081b05798562dc94a1fff7d9285b3d394a7c097510856b4e6be17dece52c5c9c114e16db0eed879ec2bb617471aa3aa7054c41e4a58630a1293494b09ad6d24ba883094b09650ab287ffcda3afa611f76b65642b5aea210f8a9f0242e4e08a769bc85b6c3bb60c2f0b9d879ec2bb617470f9cb05842b12a62105b7828c42d9e16a5263f79c9680c27be4d392c7ffdb64a7fcb0bef7ec9612ca08b9314276c962c6a15650fff8fbb4168ad3250ebb8343484d5d3258ab2856b5d4421f153fe09f023064b0c010ab283275904a17690fb487e5c101e0a0f05478263c2b1e1f5d0b2794555424ab4c50f0787c0c2b72156505a2a9525e0c215ad0f069b6c42d6e43593dd7971ab424bbe250b0682234f6be1e0edf12c25942aca09530adc8220c168af06105cc879ec12f6157b0ebd85b6c13b61ddb05ed82aec2e4e0827068382f1d9f420d27069182c8c10a61f4305a18338c19ee0c33063c82f0c14e6fe390b7b85ce42d4ae4250b1a944342b5a68e30b5b790962acace210f0785adc121a09ad107085c3c112a0bc52cbe720970ac27b3f6a6282b7da04b0d0d4812ccb150009e02585d3a8983404b089d0fff82a4d2f8a0c5d0b418585c122e0a3704c78587c3cbe087f433c87dfb2f8b080143e2832041a1ae944c3e2c2004113af5c5054a87a54132a099d06868b2a3178b089d040d8286c15e615f3048d8216ce2c9c3c5864e87ffc3bba1723044b85d7c19fe15ff50b0a37161526f5c58f06ad5136b8b096504c287b94108a1f8505c285ddc3b5e176f58e2820fd498af1c5067e96f2c3e7df1c5f0e285593638b15650ef08320dc38bb6c56162b9b1415b61edb060a858542db609db0efd87fec3df24d8f06426db162d3209f12eea8a523cd8b1565616282b6c3db615db0b6d8276c3bb6173b0efd8781c3ff616bb10709d4243fca1fa5159890223858b0c01135c8550412f617b10ff48276c17f609f8e662c79ec4c7a6dd6fa62c5c358989b4c58586abf23a98b7b3f065b65316193a1ddd50b0693163e1aa944e262c2a4d728984c58f56aed83f18b15650adcb2314192a0c0f042fae513918bb0c50f5382ed50809b0c5f7a287b442f2e1f570bebafd142c6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa855cdca8579d20aa9b950b1f6c157372a090ee82ae6e542dad905585da8c72412cadf950549855cd1fb298d8efcac25955b2a9b951551aee54193e17ff05bf822dc3dfe0adf065b8593c3d2e31c968126ee57372a0d0f731066e57692a0c2d0596828b41a5a172d76caaf655472aa295731068e563ffe1d8f048f87dfd1b29bd95864f85bfc149e) (ReplayFast.packedGroup 0 0x4dca857bd60aae8554dcab415530aa099f542a66157372a173ef42ae6e54127d))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106)) (b8 : f 8 = true) (b20 : f 20 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b48 : f 48 = true) (b84 : f 84 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 77, 79, 97, 169, 206, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 38 ||| neg 39 ||| neg 48 ||| neg 84 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 169 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h77, h79, h97, h169, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b38 b39 b48 b84 b103 b106

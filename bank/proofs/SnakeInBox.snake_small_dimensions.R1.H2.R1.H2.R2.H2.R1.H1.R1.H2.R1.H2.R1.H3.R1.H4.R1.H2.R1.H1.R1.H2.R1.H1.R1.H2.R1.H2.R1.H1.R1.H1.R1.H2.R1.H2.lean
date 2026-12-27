import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 100615985488007) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573461)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 119310502109321) (leaf 128107668971721)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197556239) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 131405666967751) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 1761367)))) (.fork (.fork (leaf 65426915254343) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (leaf 135804250415303) (.fork (leaf 135804116066455) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 105181121517887267174711324) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 140202699579599) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 6778806307) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985975) (.fork (leaf 140204578889951) (leaf 140204578889919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4260159) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407767)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4489729) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 116562057658446)))))) (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f530b318264a7ad30b0305ee4b5a6159208c90a6485c242de208a898b4c2b6c119121699b448742a7cd30ac90ec98252413e216f10a62822a43d4a17690be98204a68d316b91f94872e270d31f251d5885c4a60d30b330b75481a618da3fa98468821c25f53086d1bd4c22c43f6127a98400873a413aa1f4b0a6582ccc29661d33058585ae4535315a1063085a02435322a90e5c8542c16160b330a59831ac13d63ed09154c20045e523ed10635825ac166616b30a8582acc7a513f298f2085a025e5308010b75827ac166614b30e9982c2c7a5316810f2085ae26a5314dd0b11858f43f0631298e8385a6c2d0d3e298599876aa5c530b330e59831ac2bd63ed09514c7ccc2b153229842d87e6a44531f990bcc8b0a62c7a3429841c8210248531ccb0a51872cc2bd53029854d8566c2d361d9b0fc38791c779336490f494af26180214dd1ce4858f43e421d0712188232273930c010a6e8fd243c3a0c7910b8858f410b2087d042082a6c2b36169b0ecd87e1c3c8e38c99b248264a519308410aa8822a241931d510afc4fd263c3a317097a4c55f43a0937498ed0829842d013b49846e87d2c11960b330f99831ac10e6168b05ee879442a861cf890a4c72cc39953e49845485cc44c6136498aaa8764c12661e330fa94c926630217069124c53742c7a2ff112244d1262d36155a9224c2b242aaa14dd0b1e89c24160e17070e988266c3b3615b10edd85f6c2ea216f911184d626159215550f4285cc43e6a08a90ac485ea4169136898f9985a2a4d1339b104204ea26159215550aad8756c2d36099b0eed826ec11521f150afc4c22611ba164b063587c946e1314e305ee49c26180214dd0ecc82e64461308411e84c58f45a131f9b042d87c1a4a130c0105648588c14ba1db9059d85cec3e76169b04cd8766c1536165b0eed856ec14b60a3b05ad8201c73e208410e9889fc25fe3155b1bf8c5a6c3a0d27f18ad887ec471e217510468822a414da0b0905968728273e30c010564855542c460a5d0ea88b2442b6208710b60822c42e620a6d045487b343e2a1fa89c78c2b242aaa15b10bc285d4414aa08a89bb8c52cc2f95277185ee82ccc18d52b718f998312a66e308010b4082d845ae31d330599876ca4ae31f79047c8750c3ca131719418891c242e30c0105648741c2e0e1f070b4d8766c10b6155b056d85f6c3f3623b09238c300415920b3b0f9d822ec2d361d9b0bcd82a6c3bb60b5b04ed88ec6108208c90a64853046e6125b1859d821e273630a9b14d8c5a6c167531b1847c8528c7d63168b1758c7ccc3dd536b18b2582ccc10953ab18b258aac61666081a9958c300415921d070b8387c1c2d361d9b042d8556c15b617db0fcd882426e6316f11d8849cc6180214dd056d85b6c3db6169b04cd8766c15361ddb0e838296c16b608410b1e856f4592126318564855543bb615bb1118c22a414aa09849618c53243a0e24318b4d82b6a7063169b0add4a0c616762dc11018c5a6c3bb53fd185ec858f25fa30ac90eec874c410f215b11aa885d447ba31d070b8385a6c3b360adb0bed8c746119221d18584822a27da33191046e4bb462d860bdc9b68c21143b861d049d68c30042ab60b5b10c085a6c3b360a9b0e8387b6c3e76355104648532410f20ac10f908210276a30bdd15a8c5cf41645335194a88237246a30b3b0edc4f54611c60bdc96a8c20e42c7935518a6e8760c3d06163c94a8c2c343a1a17b50bba82f725ca30801046e82c343a1a2f9105be85a042f6a0bdc9628c237417ba1d7d1c28c5c4c2a260a650531481463f5a27809fc8c21343c592f91846e874cc15660b330b598772c2dd6096b0e868228c29460b7d0f9e82f72632308a30a5185b0c12860bdc9b48c21044d231dd9043c4ea462ab62a918b4d82a6a652308dd0b018540c17b92c91856487544138215b10b7885cc411512091846485324108216f10ea88ec46115209690ad84cc4639921593058e82d725a230801046e858443c223b0105228b98453c216810e99822cc15660b330a5985acc2c16150b0ee585bac3be6096b18b08d5843b5a088304518528c47c21f3d0af682c3247c308dd05ee85df4157216b904328266253c30801046e858443c223b01173085a043a6608b3055982ccc296616b30b658772c2dd61df304b58c5843b5a088304518528c444215431ab082f7416fa0c7512104d586399215930fc98214c2c5131618e6482cfc193e16289730c200411ba14b50e5a82c7c16be3401121082ccc3b95346186008ae8429921edb04ed8766c2f360b5b057d821c43982178c95d0c3004298216c11ed0c21c44142178c9ad0c2b2410e21fb10fa8854c4115121a186008d28411921edb04ed8766c2f360b5b057d87ec42e420b8c9a50c30043a4208a11450c7ec4171a20a185ad8fc863b361cfa9790c537413060a830b1e4ec861802155b056d87ec43a4208c89690c2a6c2b36169b0ecd8556c15b617db1f10c2324299236218564821c43f620ba904b4822a2444315ad0ea18528a58430c6d053a85e3248431dad04418543250430c010a6e88b042d360a9b0eed8741c10822dc1063c88f062b0616830b1e4b70618020ac90f9d822ec3b36179b05ad8276c119214c90e9082c242b620ba9045448b0618020adb059d8232418f21db90b4187c84668208409fa0c22242fb208c90edc8276c5683179b045d4cd0629ba0a9b0fcd85a6c10b60b3b0f83831e42b06163c90a0c300415361cbb0add821043cf20c390e988261244830b5104f88532429ba0adb0b6d85a6c13361d07052d858f412ea09c093c0c300415921fb1043882cc43e622d8185a887d444b03084104548566c63031d9b0bed4860629ba155b05ad85a6c3b361d070f9d831e43b7209fd0ec1858f2690314dd0ec98210c2c861df905974820618020ac9064882a442b621f469d80c200439921e4f0aa78533c2d02162904598e40629661df29480c537415360b9b0fcd85a6c2f36085b043d87eec3e0e1cc50b1e826f43c4934018400873243a6609f30b4087b7c2c51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f33044d8774a4c6b08dd04be879f44eaa1dd30e95872cc19353435846e824ac18d635a50b164c0d6399215550f9185bac166609f3063587c6c2c5232910618859a417fe0c6f0ee982b94602a16e3048f4fb563bb20840976ac23741236151b0e8d82ccc3e6614b30b75854ac2cd61f23049e82f7412fa275505ae4fd56133609ba97aac23543aaa14a493aac25342c593b5584008300439921555046e8564c3b8616c304e18788c145a0c6f05ae82514133a0c53048d8746c2e360b330a5985acc2c5608b30b3585fcc65220bdd0b1482ffc3a7a1fd105e882b943e9a1681058b8264418820a51048882cbc462a20a504204fa5611ba1e030e8182f7418d60a6b059987ccc3b5616eb0a958a25413862214944ac7c8c16ba094d1f8ac5d74141a162c9b8ac20042ba22ca50b4082184136123158aaa82a6c3d36169b04cd87aec3b7631158bfc8575417093e158ed587eac16661cb30af58ab92542b09090f344c85616663c24910ac23742b261d03189c4d0563cfa1dd2920ac7384140214e0940ac75542b5130158aaa857643f2a08791b92856124fcb159304f98202c1256091b06298b7963992175d05ae874b4133a162905ca855b43cd12ee5846e824f417ba097d0e964ab961056092b0635821345b492ce58ed587eac16661cb30415824ac18d615eb04268b6944ecb09c31e124ed96100208dd0f018740c17ba0c6b04b582ccc2d661e73055985ac43d620a411b32c26842d01266584008564c3b661e730f58823843f820b5d0aa68314c3c5a151b0f99854aa7f4b38250b754be9612361d1b0599852cc3ce608b310c287ac27b4b0b950ee94b6964e4a08dc9ad2c25f417b925a58e648a4942e360b5d0b5987aa42fe616289b52c20043a66082b049585a04109a1fc10f164b29610021cc90ae882f445c0928a590928564a614b1dc30a96482963bb21d85043c8dc96536215ba9392c24b43e46097d049e82f72464b1e7305b982ccc2d66091b0ef58a4962b26312584518849613860c529f12c2b242aaa09e905d485322744b1cc90fae8c896155216489112c2e1418dd3c258ac98b09612360c529a12c2fb42eb924259862826c2704b0b3304954a09618020ac9047d82bec2d36179b054d8776c13b631d1042048f1618020ac9052e82a6c3bb6163b048382104115208a10bfa877d410ba17689d62c74cc11660ab30599852cc2d6616eb0e8d825ac607128c58ef682ffa618b1dc10b584831610021d33048d85a0460721dc11dc24ad162b861dd299a2c30042cea14c116a2c5e3429920afb0bcd8276a528b08fb154882102428b08dd04b2820746c8b1f130b9e82d0a748b1dab0fd582ccc39660c6b048d857ac550924458b148e11618a628458bf985acc2e35204594d4820027f0b162917c2ce4042cd53785852085a024f0b15c306294ee162d621deb0b5982dca470b16b30b8d8314a5b0b08010f5087e842d01398590e882102530b15fb1018885e2430b08010bd085a842d0136858b74827a411513a858ae982752550b3291181c4ca161376099b0b9d4f21612fa1e7d0a764d2163b560b3306358e364440930858f9d821e2410b15550f0e877a46e0b21a1125c49c163b561fab1582c2ccc39660c6b048d857ac607135058f78853224a0b096904644e41618020c79043c85e642fb208409702c58a42b2216809302cdce42aa93a058600830442bc208409102c23742f561fab0a59872cc161615eb0b5c87ae4294608a30bbe89fe6117a0bdc9dfcc2dcc7df12bf984008732418d6166b04b582ccc296616b30f39877cc15663ef98f58826c43b2217911aac4ebe6100208dd0e99831ac1236303904f5852cc16161eb90b5c8746416321681056c82f724ef338d9181c4ede62a860af895bcc58a43ee2164891bcc2fb42c913d79842082cc43bea1cac92bcc5a0472f30c0905f68292262f314a90b14485e6159230790aaa4b9e6159215551fdc82cc43bea1cad05fd85fec2d36099b0aad82f6c4f0230798f74857a411513fb9860082b242aaa2eb913c087ba42bd2271904548776c2fb6169b0ecd857ec2b360bcd1f5cc59d410812eb986008556c3ab6169b04cd82a6c3bf60841165cc59d416a20bcc925cc30045a42346104204c2e6180215550a6082b046e731ff9061a82fe276731d99063c4ace63eea1d0c999ccddc43a1923398a518228c2a863539846e8564c3d8615c3189cc2f7442730c530b35852cc3a3536398e64823a429d21628951cc27cc3be617f30599852cc2d6616eb0b3585c6c607308dd0ac98528c1146154313ecc2f7415860c5295ecc57b43eb933d985998542c3d713dd98490890825bb316150a8c8a76413a939d98fd4822a253b31f4b0a6582ccc29660c6b05858e36439713ad9859987d2a55b3168b0f99825ca45b30b330f9987c2c2d1616790fbc4e36611ba09031eb44c3662aaa0c790fdc82514167137598f99878aa4eb31dab05d582ccc3e66082b0f1583134119935598b1487b442d0139599f14831aa52b31dab171487eaa42b31e2905ce4f9666d120af8972ccf1642aa936598a5985eaa4cb31cb90be087ae254b3155505a285d1412b13c598f8a85fe258b315550ba2831e248b31fab0bae4e1661666098b0f824c1662f1a20598b4d823ea7f330c010564853743b2615a30ed182e8c3ffe1eef0a8f8a664119234e90a644a66618021555056d85b6c2bb6169b04cd8216c15360c7b052382104152609f10b1a824927133324917904a2663a660ab3059985acc2dd6096b1f6849c6618022d8105644ac663a661680998cc232439420adb0b4d8596a6a330c010a6e8ec843f62169b05ad8741c3b36163d0f6d873ec2b7a08c904508263278331d931b248264c3d2616630ef187d4a60330801046e8736429b20bdd0b408efa612d62be98b5982aca67d31d9b0f238d9227bd314dd0fcd8a3a410b61f070b1e4a7a6100208dd0b40874cc15660b330b59876cc2a16096b0bb082f7416321eb89a74c5c243de209f112c04a3a63b260a9b0acd8c0a42d361d9b0ef187e1c3c8e) (ReplayFast.packedGroup 6 0x8b10bd74918e108a31229c31c2b242aaa1d930458821b410e20a350afc8305412f12ba38f04879a26747153f0458856ba7b470c010564855542b261d930f6a8d8e413e617f3059985acc2dd6171b0f918daf43c860a7d062989c242da60c7919a082cec2e7608410b4d8266c3aa21cbb0b23826ec100a26050bf28225412f21f530458831fa62471dab153a82ccc3b2a1f0b04c5829e42e092a238aaa85cd442f20c931611cddd43bb534238e818528a48471f7f10114e08e3daa363912fe8228a40470c010a6e8ff74511a2acd0420827b415361e9b0acd85a6c13361d9b0fad82b6c16761ebb0abd87fec3d0e1d870fc3825ec2ff615070bed827ec3c8e0c79043c8b4344e12159905cc82d6417fa1fd9053e87ff410060b0f10a18b50e3d5a15ad05d887ec411a21e9f10bc4850e159215551dc18c90c79061f1f1a218537a64870ac90aaa8797c2cfe34439b24885e42b6208d10ba8827e4149a08a90f9a82da42d593b83861685dfc2c460a5d1e4187c9c163e1f1f0f6f87abc17de21790ee185a542b621fb10468829b43c3a3bfd05db4f20e460608d105d8856c43f5a21790f728749c3aae1f9f0b57877bc2b3e16950ee18f7f246070ac90aaa8764c149a293d1e7e8294c12a608950499885e42b621f350ba882a5412aa1df105b4855a4169216ad05d38767c7ffa1fbe9001c2ccc39e53ffd95fe8215c192e1dc31dfec73a473f92bfd8ecf8f7f447fb1dc30bd74f7f673fa36391b5e897f660d209f29cfec564c707a175d0ed582ccc3e16098b0f8d829e43ba636d10b71872ba79fb162304618c5f4185a397d0f728749c2d5e1def042285a5456fa303d1e264adf62c460a5d0fb4873a43f621db70f0e829b272fb36490ab18324a62fb0ac90ec98e2f474fa1d271f9e8569a74fb0ac90ec9829743b3e24bd18de85b4c3ea617e5060a874a42d5e159f0f4f85fe4108a1d9516d6872b410da0991062e82a7c2c3a3d4d0e74876da637b1593129e8daf470792ebd909c8564a6d7b08dd0f6a8d8e43e4608a30ef9824f42966166b05ee492f6447a333c9c5ec2b243b261d570aeb8fcf63ea6217916d6856c43f3a2b3d8ba8822a2667b15930629890f42e3630751b1c494f62b2622750b754a4f639921593058e87c743f3e1ebf0aae885e4751a09910ad8488f63b2616d30ae185abc3ea5243d8ac98e0f618a6283d848d8c0f61666203d8ed585d727fbb0c0105648555429ba1d930e8e83274153a169d0ba98219c106e088f0bcf8277c3dfe0b290f298754c53da0b3b0b9d87cec117633cd0b4d8266c3b36179b0f2182a6c29b61cbb0add829ec3ef60bfb06038561c2f0e0a5b04dd82e1c100e160706238210418821d510ecc82ec42b621ead0fb485cd42faa0a350ef4857e43cee0979188e8e4b47fda17dd0f1e8a6b4177a17bd0436827b4192609c10b9f85dc47e3a3e9d0e6185ab415da080c9f4ec200411ba1f23059182b543c060bdd0635825ac166616b30e7982acc513b0c490b2482f042d013f1d8400823742dd609eb0599852cc3a660c6b0be585a0417ba1da10f01823d43a19311d8a6e829742e8609cd06368b8b413820bd90bc2857f43bfa1e9306498558c123a0c250f7685a942d113fed8a6e8588c14ba392d053685f74535a0bbd061183074192617850aec8304a53db0c010a6e831e410f22d0d13848766416b21fd905fe8200c3ffa086f04208787c108a1695054d87a6c2b36169b04cd8766c3d761f870bfd82aec2d5a0979063f826b43b86326d0468826fc445a1f230b7582ccc3e16098b11264c9b62aaa15b10fb485cd4146a1e930bfc827b43c861f231fd6c57ac5f5b1cb3122c4deb61802155b05ad85a6c3b360a9b0f9d893d25b5b14dd1c968fcb417fa087894d6c30042aaa14dd0bee82e6466820c79042087cec117633cd0ea88766c2f360bbd05ad8311c2b62173504c94fcb6180214dd17168e4b418f208790ecc8200c108216ad0f4d8266c2ff5392d8b1185cec679a099b04c38230a5c5b14dd1384858f418f229b10e834c8b63b560b5c9116c23743c86094319e6831e410f22d0d138482d643fb2086f053e8787c108a169510a64cf3618020b3b0b9d87cec2d36099b0ecd82a6c13760b5b0420875443b3235f49366c564c759b21250f914ab36180214dd0ec98a23410820a9b0b4d82cec3b0e1f87063c821e44e12159905cc87ff46052169304a98558a7a9b08dd10c68ae34789a0b3310268250c429b0bdd1a9c829ac2cd61f330a598562c1116224d853c87412789b15930f858262c12360a791426c314c2b861d049026c58ac3b5616eb0fa685d742c1a14a295c6c564c189a094d0415828ac16661cb30b7582c6c4f0a1f2290c6c2d74751a1dab1b46c31341666082a9d46c23743b560bab059987ccc18d61e2b05ee8250c1199288d85648764c3aa21d99063c85cec721a099b0bf283054137615f89e86c5be413092d0d863c821e417b227089c86c300416761f3b0b4d8766c15361ddb05ad897d2741b08cd1bac82eaa641b175f04888305a781b0a9b0acd87e6c2d361d9b042d87e1c3c8e1f070a6e8764c6052364905f18578c1326163d0b3187d4a6beb30f50aaa497d6108221790ea8856c263eb0c010a6e8764c2b461da30f9785a4c3f0e0c470b4d85e6c153608bb127acece4108138f58420821642c7930f58402828d42b613f758a73824442dad37758b4d87e1a4eeb15550e9787f3c156e1f2f1d3a4f5d642f215b096bac5554128a1d450ae74e5d66cea1fb70b088285a42eb15550e7287594136d36758a888244439cd3a758ef48e72254eb15930ed5889d616662c249e3aced54756a347585e8881d248eb1cc90ac982674488930758b5985fca40eb1cc9046e82d74133a162904f9857cc3be60b330f99852cc16d616eb0a95859ac3e463291049e82534190626b584be858b2756b1555046e8564c162e174504888bb5416ba099d062985d74606a093d04a68d0d416660b6b129a87654132a0c6f048f8759460292535931a8e4d611ba0bdd0641829ac3c26))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b30b59879cc3be60ab311f54ebee3ea6364904f187a4a45f70917175d8e3ec433609c3175e4e3ee11ba3291161d872fc46f60bdd04be8e1ac1056092b0426858b246f7080106008732415921555046e878f4127a32db0f9182f642dd615eb0ef5821e416661cb30b5982cec3a6609f30fd582dcc2d3633730bae82a6c17a215d11652827b42c52168104d8852a41882218504548210416ee1ff50b748acaa5d771cc905648555411ba14dd161d8a7ac166609f30415824ac109a34350a96878f4127a0bd1196d87c8c2c520bd90af5852a410f21cb3045482cec11761fab052a85a6c2f36175d0add8591c188e09ed0bc28d9242bfa1e92961dc564c398609c30b61884e439920ac90aaa823742b260bdd0f1e8cb6c17b20879059d85a6c18a615bb048d85c6c2f0a0b330b5982954749617f3045482f4462f132db8a6e858f45c5a300b0e834d36e11ba1d030f0182f7418d60a6b0b3582ccc3e6614b30ed5854ac3be60c2b0e8d8d8e4109a3e5a92adc952c10f23649059d85a6c2c8d3e5b8ac9884947e29365b85648764c3fca0c1504a78757c591624230eec8916e10f2372504c24a16e11ba2e9b17f585abc3b8631eb10cd8e364129e2c8b150d87f9c11a20bb1063682a7c53371d030f0182f72433708dd11e5831aa5d370ac90ec9822742d3a086f0ee18c7ac6c361ccf04418e3642e7e0c6b0535859ac16661f330a5985bac2a560c2b0f91821343c8630a50be88745c11a22c1b06368756c2f9a2e1b84cd877ea6c372c8b160d8745c543717d11d2582ccc66e62ae4960dc237411a20bb1063685cfc3a061e03123582f725fd7224b0e9f8ebac67d53beb9c6c8efa45b0933eb9ef585eba47d72e0b0f584f7ae3b8629eb1af5c2ccc18d639eb9c6c8233a53d73dcb046e4c7ae11ba1f551b1c827cc2be62f6b05f94ebae11ba2c8b12058ab2c5ad60ae90faa8d8e42bce09f30af982fcc3b862f6b859987ccc396616eb0ac58322c6d7a0a7917a44b5ae7f56326b0f378ca442a060c6b0b3582ccc29661f6b0b758746c514a206a9935c770c2fa2089719488540c48d70c6b1c35c2ccc3ed616eb1035c2d0c3e453fab846e89cac3b561fab0599872cc3a6609f30415831ac12361d730af5821346d561dc30f91824f4686936ab846e8564c2bce2ca504d8886142d6e1e1d1855829f417ba093d1d664c2ae11ba332b0f1e82f742d8634349395c9f2c2fa217ae9595c2c246631332b86008555429ba163d17168741c2e0e169b0ecd82cec3d7608fb0ec387e1c15761e47063c821e412f236490acc8528413261d8d05c6827342b9a1563044a85fe24f9708dd0af38770c739623cb85998f72e3ed616eb0f91824f4168539cb8415824ac3e36084d0bae8f0942c5a1d951d65c25b43ba52acb986585bac166609f30415824ac6c72084d19b98ba2a619708dd11a58579c3b861f231572824f41666334b8fb582d0a46970ae91d2582ccc47fa2ae492a5c30043d263029062385e6c11760c79043c8766468513a4b8fd9879cc3b5621f29125c237411061d030f0182f7418d60a6b0b35825ac16661f330a5985acc3ce61dab0a95877cc18560ab31b1c8213455162c8b120589a2c76ca2e8b8a968770c2bcd268b9b8a8ca2c2bcd2a8b86278ca2e3b863f149145c7d4c2bc61e929645c2d6c47e637ad0ecd820e46109308b8a6e8776c2fb631330b4d8766c16761707063c821e417322d509685c2ba417a2360b0b7582ccc3a6609f316c28b82e594a09b09b05ca49412361d1b0599852cc3b5608b312d28b6141361240b84688f5d270171ddb18998c02e2d361dd912d84ffce3b8608a30b7582ccc1056092b04268c29247e714dd0aad82d6c2d361d9b0e8387cec7f66163c90f9c20045ce61cc89779c59543ea536f3846e8564c3e462075049e8253417ba2da50f3e854ac3a561f330e598546c19363da506294ddce2d36179b0b238311c779133738400873243dd615eb0ef587ccc396616b3043987eac16e62e738f5885ac4148209511539c7aa416b932738b7582ccc6d493c7394928246c2e360b330b59876ac2fe63cd29039c5a0c5a193fb385cc831e25f6715930415824ac1236084d19d9c314c1386152c9ed9c5aac3b563eb29ad9c7bac2bd61f330e5987aac3f563eb38ace82d725d671e210f344dace133609bb04024eace5b4a08a29559c7fc43cd21f6d0f4a87b8a596732910f8982b54524938b38ff8879a2516715c30eca85c1241670ac9046885d44137e1e9f04544ecce18fe159f055f854fc7a67217910344b4ce18da08709a99c5afc3afe0b9f1499c85e440a1313386008776c2fb6169b0ecd82cec2b3624f49519cce8c3c3a16b70458831da586708e90a74873a468020b330ed98772c16c2090c97e9cc98c47262e5304ce8974c71a63ed30b7582ccc13e63cd292e9c564c158624750629823a450793ed3846e8e34c69a62cd305ee859ac296622d38ef98f34e6c72175c9669c250c684534d38f6a85d7249a71f330a8d4e34e100208dd0ed582eac2f560b330f99852cc10560c6b0439878ac2f960c4d05ee8250c3a061db50fa682c34148216509729c23744a262f931df182ccc13e6082b06358d8e4189a0bdd0fae8250c3b6a0bab1bac85d325f27159305618a9d43eba38451b1c4ce4e118a09c491c9c30041592155515718944c6c260a7d0f6189c2467460c7919a082cec2e761f3b042085a6c13361d9b0ea88776c3976164704dd875ec70c60c7f0acf82ebc6c9221790b98822a43e2a1f350542857e24a2716eb0af582ccc396609f30fd58d8e43eb93613846e8ef8c166609f30415831ac6c720c4d05ee87d7412860bab0f99878ac2e9a1d3d0a518211458c53be3846e858ac3b561f5d0f6a8d8e43be60bf30a59872cc2cd60a2b05ee831341286174d0e9e8528a55c70c01046e8564c133a2c6304228570c6a722b8d0629891d41286091b0a8d82c6c2b2a0b330f99872cc3f66162b0b758562c191614a3053c874f42a0a1f4d05ac8594410f20c4113444c98e7b46175d12318b18e3f7e) (ReplayFast.packedGroup 6 0x1fb515f74fc7e100208dd1a8f87d042dc60ae305ee85a642aca37ef04ea4d47e4c3e09d505718237417ba1fb50b5e8dfbc3d8a341e930fc237415c60bdd0fda85af418c616c51a0fc57b43ada096d0f34858b417a2154d0a70823026fdf0c630a8a82a642d792bef84898584c13aa16bd0b4c82a642a2925ef840087f445d661d2c98f7c564c45de0c531f688c1a4123526ef84518774c2dd60b330f8d48bbe2b260c6b0b3582ccc296616eb0e8d8c49261df08010f5c872e42f82376f8b3085a024edf20450f5c4edbe2b260a031f4a8e5bc71b2166b0a598746c424d396f96fb8770c138616c30f118829c2eba09ed123785c3c5f5d326f860082b242ae21d710fa482a5a48df159306298746c2966166b1948823fa5f5f1555046e8564c1426280f0f1e874f4167a3c25059987acc3b660a8b05ae891d418a608690a8d8746c16361f330a59872cc2b660c0b0485872ac11661f2b0645859b42cf23627057285b7c18020ac90aaa8e0bc2ae21d710f1b82cdc29ce3f75062b85d144c5e1f491a1282a5a4c5f14dd056d8276c2d36179b0e83822ec2c7a0bd9043c4e0be601e0b7f1fe78245a405f15d9043c4ff3e2aaa174513e74df3e2c2a08f893e7c2004180215550bd38be3c759e0a9f0ad785cfc611e0bed1e8787edc2d021de918b8831046d213acf97c78d09410020c010aaa8f43c2d0214e106208d83c4c9e086f0f3b874bc51ae32db0ef482f6410f20b3b045d85a6c2f360a9b04ed8210429921d310bb8856c4132208c09327cb63c649e36570fe74c93e18020ac9184782104509e2c8b18458e8da509f15550ae782adc3bb2388e97c7c200429ba1d930ed18e65c17da3d0f1b0785a025b1f080106008f43c2d020c411b078aa3c3f9e16af196d874c44d1220729547c30042aaa308f0420874c4164216b71c47c21e43bd23f489847c537415361f9b181485a6c10b60b3b0f83821e4461f1ffd0b1e4f43e10020a010fe8873d43c121ce10a90873b43cd20b250b6c4d83e14a214f89307c53743bb617db041d85a6c3b36085b0fc385c1c128e2a269407c9fdc11b9300f91fb8f7dc169e1e111a12872da4fef0bdd0641831ac16660b6a91fbc7b9c7bef34251cba4b7de11ba36f7113382ccc16d616eb0f91824f4784e28c69b7bcbddc16b926f78b1987d4a75ef160f048885b9a65ef15550ea285d1413cd2cf7860089c2451ee334110634a3de18f232850afc483de100e1d9b0f9d4bdde11ba15931ff38f09c65222e7706298246c2a360b330f9985bac2a561f23049e8d6944ea92e778400830042aaa08dd0bae881d413da086905ca8a05c2da20c310fe88f45c16661d330f8d85a043ba60c410eb1879f417ba1e3d1c5b830bc3f8e1f970a7b82cbc109e1f2f1af3828bc3a5e1fcf04f38573c5aea0ae504888c0a47dae36909c5bcc99c5aea3f3705f68e5d27e6f0c01056485374546e2fd70f5a826d4394e1cd7044f85d7c3bbe0c170ec6823ec39f6169b0ecd8776c16b63a379f8b822a2546f0c010aaa85374143216190ffb82a3c3d1e0b8f0fc785ee415ca3ed697ebc2b242aaa36d712ab85ca43e521e37059b87cdc18ae0ae51f6b821e42bb216e304ab4fb5e16763773045d4db5e18020ac90aaa85a443cce0b670fb38309c15ca2f5710408a35e16b623f30ecd82f6461092f578aaa853742e6a17d50f4987e1c2d3615bb0e838ff44130925578aaa8dc5c15ca3997132b8ae5c18be3657953385aba4caf15550e7f821bc3a2e2c8b196d8908c2c720879045d82fb42dc6179b0f3b8787c13b61de9044482322572f14dd0ec98aa5c10860c430b218f1d43e7d39978a6e8764c2b4631f50b3785a4c3bb20c4715a0821e2552f0c0105648c22c60522c8b0454821047e2e15e7196d877644ab53f1790bc85d442b6137178aaa87ffc17fe3d670eb285b8c3a3d3d17846e82dac2dd61f23049e894d2522f0c01056485d4411521ddb05ed85f6c2d36099b0ecd82cec3b76159b0420877647a1a17b8940bcdbcc2dd60b3313f24ff9e2b261d430f9185bac2eba0b33048d881d418a60b951cf34d79e784e329104574e79e100208dd0ea187c8c2dd61eeb04f582ccc3e6614b30e99827cc10161f0b049587c6c2d16176b16f28774c18621fd10f3e859e42d023935052882cf429f13d6785648c22c59163c271948877fc3abe089710bc856c440ea17510434822a254cf365b0ff34c99e728e3e269133c564c13e6080b04958246c18a6347516f24c19e10021cc9046e876ac17561fab153a82ccc3e661cb30e99827cc12560c6b0f8d87fcc3ae615eb0f91824f45dca0bdd1a1a8574417a22ca50f3e825342d02162904d88774c2c8228149053c270c764e1dab059989d924e4f0bc10f344ec9e2b263c250599879cc645a2475062982f442d622fa505c889992424f21251e134f89e578e09c31b13c564c427239ea9d13c2fb4396d2a278b1e8d92417c61e929e13c31ac14d6166b059987ccc296616eb0bae854ac11361df30e8d8ab1c3e452bc79cf5831ac14d6166b059987ccc29661dab0b75854ac11361df30e8d87c8c2eba29eb1563c73242b260c5305ae826744eaa162905ca8eb2a518f0bdd04be8fd1a418f1d5104204fd1e3992159305ae881d42eba36f304a6859a42c5a25350a958951e49a60c529ca3c23742b261f551b1c827cc2be61df30bf982ccc3e6614b30b5985bac1136166b0b8d8e3642e9e26cd04a18788c18a6341505ee49e1e3c9a285b1a6d8b21c6c7209f30af982fcc2fe60b330f99872cc2d6616eb0a95828ac2e36084d19434aa1e18da20849943c2374514a26b51b5e4b21e740e08d10e9f831b41762155b05ad8b22c2d361d9b054d8741c39f6390704f68d41a7a0f32911c6c8273a6a0f175d1af5876aa720f0c010a6e8b0842f1a0b8d0b1e859d43fea08409d03cc81c3afe2bfa9903c2b243b2617e50ff2830543fce2dfb04a78bfec65b60bd9122d4bfee2e860b99063c8ca143bf12bfb917d8f7ec122d23fb85f1858f27bf708cf16fdce36477d60c6b0b35825ac1666)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb450436882145e420a8310b882cc46a315fe1843682e0c41094fe18efa82102efc30bc30b4082bac3e661732bdf0c5f6c3b36159b0b8399804a7c37641184558f8610021e410f4c5f78610021dab0fd582ccc3966080b0eb9879a42d620bc11bc25a7862b8a1dc505a087a62a3c31d0b058587ccc29660b4b0a659b9029dc308010b5c87904397166e184658732cf5c31f330e59823ac2bd60b430a5154b862d361cbab170c79e42b0942e18ee5876ac3c1a1d4d0fae533862c421680ba70c7e44136154e18e5082102c9c3265904005138689821f690474853a439d20ae90e6a99584294616eb0599827ccaec20967318055d8610026b610b8087c042cce6ba0b5b0d8d842d2e1df70f878d8e2c6c308013ab087d5c163e090105808d002eac367a1042f9ae82cac31d9f22b0c200411ba4c61054085fa4103216c70b4b87c3c131e1e01056e8d8e413e60b330fd982a2c2d96162b0ed585bac11f21f230b288270c48ea14cd37908557298c3080137d087c9c3eae1edf0fef82404160234010599858ac2dd643010f918270c48e96fa1abd08599c12ce6ba0abd0c5dfccf436ba10b1b853fcc8415ba18599827cad74343a10ab3854dc2cbe16ff321050e863b3e5da0bed0c2ed42d015da18e648555411ba15933510827b43cba56210e8e87c743f4e0c670feb830dc191e1f9f0aef859dc2a2e73210a5187c8c14061dc30b6187ebc2a8a4f210aff85b94d14238d9201082f74299e0b3f0f1e858447e92087905ec8af22d14308dd063582ccc2d96162b228085d343a7a6f218b06821d29e4332910bf68540c18d67f010599914042e9a16cb043a5cc8611ba16eb0f7582ccc3e661f0b0495831ac10e6168b0f1591404119a174d1a00859449c421679047c82af417ba16c3057a9c3029c431dc30418854b2ac4354210400873242e22089136105a886b8421cc9046e8564c163a1f1d39e085572b8430ba72a105b0869202162b059999702a8430bd73210c73242c5209f30bf982ccc2d6616eb0b8d89b32c04317630ee950086533608dcbfe0c2f8415c20840b7e0c7d749f83365905795df063ec21648abe0c5f842dc20840a3e0c282418917bc1847882712b7830c010ff087b84108173c194ac82eac99021f330e9e878ac2e996dc18b368aaca9b8317a52ce05d7062ebe320d2ec0597062b26092b048d8cecab38308010e64823743fd20c190efb87c3c2c521e950bf885c929d834d011c6c890a2ad831f710b4059b06180215550a6e8251418f2087905ec8776471e962c18ed59a5043ed97cc18eed822a2b9830bbb053d853142d4974c18600828443bc20840a260c73242b267841058e85dfcbe8170c18f918fe942c5960c185648da142aa97f418ef685d72be831d9f27a05bd063c3a1d3ea7a0c2e9ca6820adf05eb904028e831d9305238251c75f56b4185c8826c29683085b0f838bc82a68341410ac958d062b267e410ed582cccda83092b048d884942c5955418af682dd4fc820b6d0ed59a506166614aaa4a0c74642e321514a8a0c76942c2a09d4a0a0da2043b557e418af685d72bc8317250f2b5b9062a2a09d4a720c2e642c79764191e085372ac8308010b75877ac166616b30e9982dcc2d0215d10f585890615360840a120c300429ba2821063c87a042b0621710b1e5910652b24100a220c9a445a197841858798102b08315550b72873942f1e1f030bbb5810683025b00a020c55542aee16e50bff5be0615b615db0b4d8216c2c8e0a471c645ee062a3237ceadc0cb6143d616b81847d87e1c128e1d8d1b2485bb43d257d818ecd82d6abb030c010a6e87ad4136a1d4f04d785fbc3b1a760134c0c5bec9303085b0a5d5c6062a221e110f73586066eb21eeaa0c0d02043e661e2b0a8d90c042efe08dd0ac99b2043a7a174d0fc682d743f561cb30af587c8c13861d9f06295b20616ba4c81846e876ac3f560b330e59831ac2bd64700b440c2ccc3f56091b0e59857ac7599408185d582d72fe0308dd0b15878ac16661f33063587bac8e030bdd0b6187c8ab60314a30af5872cc3f560b5ca980c72942ac96301849b8d58286030801046e852d4156a174ca680c73242b2609e50af2827528a0308010ba687504119969018b2387d4a920308010e6482c44112208cca080c5d7413da5a0105878edba9c0317e31ef45d8062aaa09451017598061802081104f082102b40322ef19ef880fcc4020b0f14ef588062b2615a505aa8235475fe28991d2f8fb443cca08650b7587bac16661f330405824ac12361f1b0ab585fac18a608010e648237413861dd305ae8267418c6162912f785a0415c6096d05ee89d543f6a08990b5e4ebfe100208dd0bf487fa410320c1905fb8223c2d1e158f0f008740415ba1ded0bc78d094116e265f0e648564c2c520b5d0af68283c497e09f71edf82ae448fe0c53048d82ccc3b661e730b7585d8429460bd105a685ac248ff09c3045185bac13d60b330a598202c3e360bb30ee985d843ada0bd10f344f6fe2aaa15930bbb888fc1706151105998262c12361f1b1b688314c39ee09c304a2857643ba608790eb18fb5a497f159305d287694121217770b7b82e0c2a22233f06298270c2dc626ee919fc246c2a360b330f9985bac18161e4b1110879a4394a08f705e88758c2b320ae71f6b8b162447f177304258252c17d61cf10ab28218c2f89303f90b88d542407f159304f985fcc166616b30b7585c6c624933df8ac98542c16160b330a598246c13d6312494efc732411ba28991d2f8fb442dd60b3304f98202c3c16092b0f8d8ed7c17ba16c3186f8997c2c5130df846e8c7bc172a25ef0ee9823f443513b5f8e648237439ba265f0b148c7bc13860b9512f78774c435216e30eb68276418621e68932fc267416b93a5f98f782004399208dd04e188bbc11460b5d0b7587bac13d615eb04ce82ccc3e6614b30e59827cc1016092b0f8d826cc1696156b0bf582ecc2a961ccb0b1482e543ba625ef0b408d27c1286094d05ee87df42c59349f9c4f8d0947e3d389f846e82d8c17ba) (ReplayFast.packedGroup 6 0x1cc70f0e85d9afe9308dd05ee82d0c2cfa1f22bba4c325c3c3a1736b3a4dcd248e931fb1043885cc43a622718a5a4cb22c40d173498aad82d6c2d361d9b054d8741c3e7666c0a6a4cc22c5916217913c059526fc921db70f3b872dc39ce0c77055b821dc72ea2c8b10285f9263c3a718104e7825fc112e1e6f0457877fc3abe17bf146b8814294933c85046e5c92684921cc8a924c5b0c29ea162ca124c31a414d27de10f585b12610025b8116c299c24b26164498aaa8764c16761f3b0b4d8766c2c8e1d7b1b249c44280933fad0ac98528c114609433bf882b0c18a6091b0e8d82ccc29660beb040d859ac58a163899fd68228cfb13175d0ed582ccc1396172b0a558246c524a4488bcc4dbd0414ed59898400878243cd20a210a765462610021cc90ac8872a42d020821042453a262eba1dab0bd587eac166614b30e59831ac2f9615eb3a448228ac51308010e648564439521681060482122e9132b3917285522666a27f110e86512262b26166d38448314ad1130b7d0ebe82db2e11315930f6982b0c16da1f6d060487bd2de1314dd37c09dc263cc60963390859c2615720ba5061082762b6131593048d8f134e6131d95062954c26166609f30b1450c2639921ea905a685672da133a250b145342610021dab0bd587eac166614b30e59874cc15e61d730b248e5e413627e098aa085a02bc13087d11875b82610021cc915fc9f0246072091b0e8d85c6c166614b30b59879cc116617f31f7c5f02610021cc90b75877ac166616b30e99827cc77f178098a599d9c2b01308611b325a02611ba15930a518228c59a677f1056182df418a65e9121705dfc611ba0bdd33f8cc0f418d547f18aec82a92f7e309790afc56fc63bea0b31145052fc6128627d8b9f8c200411ba16eb04f582ccc29661d33063582c2c2f9678b10b5c9d1c417ba0ad90a7e85a04176a2420b0f8d93842d0141f18a51986043e995ef1856485e347b4208fb0e7d85d442d361d9b0eed82d6c115272f18f9887ec2a5e308010e648efacb70209b135a087e446ab174f18ee89c4c416b964f184d8831acf1e30b330f39563c611ba0b5f18b08be1417b950f18ec982a6c2b36169b0ecd87aec15761e4704bc87d4c3e8617f8bdb8c5ff42c795b718f2a87d4ad6e31593062982d0c12360b330fb550dc62946253d04ca945c2dae31d930b238751c4ded55719faa8756acae308dd23d887ae4117a71b0b4b8c5a5413a949718ef68225ae2e317ad04c6545c6399215eb1ad9872cc39961fab363882752ece31cc90a65826ac2f5609d529c882d72d4e3169b3480529c62b260c530e648564c2ba609d51ed99b1c613520b5ca638dd0c413e574718b75827ac166614b30e9982c2c2f9679b0a438c732411ba15930a518228c117a7c310f5c8574c16160b5d0a5992e428f6308dd0a8585bacd76316b90bbe8228ae76308dd1b1c8e08c13e6177d3d18576c62b2666e138d882d0c9a020ac3113a87daaf36330ef3f5885ae2d36315ed059f526c63e2a08a8b8d8c237417ba5a512b98831aafd630801046e82264157a3dd90b4055ac6159215550b988595411521f150f9a52ac617567ae10fd554ac63eba251305d58528c3e6608eb05a1532c65c361d5aba58c2c343a1a09210fa085a02f16378110400562c63e661eaab458cd2142cc25f30b858c23743ed616eb040d8d91429455f318400876ac690a0b333c9855cc61666334b0a5151cc6180214dd0aad8756c2d36099b054d872ec3a0e09bb0420825e42c7a14d10b2c85d0c4c0945318ef6823faf2630ba1158c564c63b566a311a42524c65e420b8cb898c73242b2629eb05e18574ce7215e31856f8e362dc6332290420538c63f5a08d10bd8558c617c239f0b318c2194174a096ebd18c2ccc2a1616b8b518c2ccc3a662d84b918c5a6c3d7552318a9d856ec3a721784be18c2374117a1eb93ac89d0c61666150aaa18c237462721592a218c52cc2cd578318524960c69f82175cb418c200411ba16eb04f5857ac166614b30e59823cc3c16172b0a55831ac15e60b0b0fd587ae42d7233110bf4957442efe3c24bee8c31b43c2214c904389d746fb021edaaae8c564c172609d305ca87654132a175d216899b44bda161d18fd882e3471322178af68c2374e5a20bdd0a7e82b6495a166d184008732414e216710fc48325a95a30bed35a85cb46100208dd0e6e9b34285a308010ec499344d9a309d90a80824842c424b50b268c237429fa0ad92ba85634618022d210fd88556c16b6169b0ecd8776c3db66f5184648b5a411120840aba8c200439926b510b38825c439d96b518e8492d462cda1cecb9a8c2004399208dd0bf48d21417ba0b5d0635829ac2cd6096b04ce82ccc3e6614b30b598542c3a961f4b0605877cc156616b904ea858a4928216810610858843cd15a518400823742dd609eb0599852cc18d60b0b05ee85fa43d714c518e6482374128614a30b7587bac13d615eb059987ccc29661cb3041582d2c3c560b0b0e65831343d7209d5055e87c643e9a16a90a8a52e462996739184ea94e461352159cb1c8c5a6c13361ddb051d8e762db2314d90b0485292eb2308dd0ac9831ac12360c53268093b04299608bd0a5982c2c3d714191846e89dc4ad215e9185998246add2309790bfc53a462a3216150ae255a462a161f4b0fb585bac3d7209d50a5185de416855291860082b243a0e17070f8385a6c3b36085b056d85f6c3f3614c9046487c2419127091a688822a2a12362c10bae58246161214b10bb45fc463eea1680af88c537415b615db0b4d8216c3a0e164705238d9243d263c190bf1858f2a6230a750b1e58c462bea163ca188c532411920c893088934462de20840ba88c2b242ab60b5b0b4d8766c3bb61edb1a82822a2e2231f35044a87d4ac2230c01056487c24191208a92b0882102ec2317712508558463bb6083b130785a6c10b61e7535c0528463b8a16eeb908d1d042c7952118400879cc2dd609b135a087ac4169a1dd10f689df843e4544118fce85da2f0230ba11bb7560462aaa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f9b4fc877dc80420c6b0599876acfc8169f98400873242eba1dab05d585eac3f560b330f99852cc396609f30fb982bcc3ae616290f58953e4136172f9840082374296a1cb50486973e62f966cf98a5985eac2eb974f98f87912e2a9f30c693c188212418ca154105785a3e62efe0ba70aaa9b5e417d20bf70b4785ddc141e0ae70ed685c0ca7b2178f0acd82b94605255590ecd85bdc3c8e0c651b249b76493716d79bcbc874fa9af3159d0eae5d5e63d2a59890a76929243de979798ed685c0c3a061e030ff6912e4d4f21e970eab858dc3b2e69a9047385cdc2b4a0c6529ec9556414ad6a798aaa981e4e0f21ee50bfb82c7c10be17e70aaf90084a7b20ae50635955641666156f0fa5831949a017079856f941e6a5324020b03cc793ca53277d8bfdcc233c2efe47b92bdc53ee6176e1611040b55ee614ee67b98b088245a8f7308010e6482eb4fb7217010f8082c44154e43b9b27890082fb7345b90adb859dc116e0bb7064b902e43f6d45b98aaa8739417ae0b0f20dc526e69c0209f6b8dcc7324395216a90be2506e6897248b90f7285fdc163e085f064f998042e0640210acd8557c18d61d9b2aac8c0a416661e470ab787d2c6c924d010ed2938042bdd44b98f6f82cfc662239592010522e6c1721d3eb85cd4a64652150b984ce87d72c1730adf205cc200439923b652010831ac2cd6096b0599852cc2d661e730b55876ac3be60ab304d8954e42d921ed105ae85a04d682159caa9cc73242c5245398f548af62f27308e90a74873a415d267d92c1c9b8e4827315770b67858442e2d6e398e64968e43c9e14cf0ee38765c7f0a77d8ad1cd48e484720c970b088239aa4731cc70b0885d1a847370390b35852cc3be644390b088545c2fce3638a21cc56dc2cee3638ac1cc5ddc116e161105735c0e6100277d91cba9008412020b0105db8b444102d77d985a78553c804167d985818240c110608bf05538283c15ae58f0a9ecd5f04180163d98458938c287b315550e8a856643c496dd985f682824f06175d9850482922abb37fc106005976612c60a590ba1831f2b3b360c121cc5a76613ea0b8ca4ecc5554d1b214dca8ecc5b9439ca09cea0ecc300415921555064885a44178e16270fe3875142b321d15147b5ab662aaa14dd0b9a874d4c1821ddb0bed85a6c3b360b3b0fc385c1c18f208790f4997824132568d9abac85cd4c1821ddb0bed820ec2d361d9b042d87e1c2e0e7198abacdbe646c92559925cc8537415b61f8721cc8264c2fb6083b04b18798c3b36085b0b839c842aab3159b19f4956628ab30c010564853743d6a09b50e538735c113e175f0eef85f7c3c7e1581061e8753c2ede70c90ec6823ec15f616fb0b4d85e6c10b61ddb0a9d8591c13b60c470a5d983046c9208c90a648264c3de21625045485c2461b1605984c98b08cc1817f998fcd82102bf33431106005be662c8e1e4704a385a6c3b36085b056d8566c10764398a5ccc5a6c3bb61d0720cc90e6618020ac904648532413e21ef11cc25566629ba0a9b0fcd85a6c10b61f870f839c666ee120992a8ccce5d4e3020b4ea0ccc576c10b66f08af4cc55542e8a5fe1154382afaad33155504e78225c17fe17bf04bf85d1475a22050a94cc31ac2cd60b330a59876ac45a56c998aaa82d9c166e0bbf0f6787c5c297e1fff0ba28aa1a91333639142290262a13308dd0b3e8d052813308e90a7482ba439aa363904f9857cc3be60b330f99852cc3f660a8b0b55876ac2dd615cb0e5587cac2cd673e9056f8c0e4804215930aae8314c2b3a0801046e8564c3a8664210f91859b43da6167d05b687db43c421ef4a30cc2004399208dd39e48280c3e0615030b0185c0c9d5251e90474853a439d20ae90e6a977a42c5209f30af9877cc16661f330a5987ecc151614f30e55859ace7d20bdd0e5a85ad41602176d23648738c3a1173e98400823742fd208190f00895c2bbd308010e648564c11020c810b38825c465220a6b0f99872acd9921f6ca8f4c2004ccd2766927748220419025a28a774d79a42eba1dab05d585eac16661f330a59831cc13e614ab0f8d85fac143674e90ac99b3248d9174e984008555411ba15932d1482fa42fd2081904e38265c17ee080f044785a3c2b1e1d010bbb9610499920c530e7b85d8c128a73493ab482e543ba61e23047c823542c2a0a6305895d5a6399215550b1482454d75208f90573828c43a861de917d98783c40a2150eaf34c5a2c3e660bab0bae5d9a6116e0bb72d14599a612ca69a9056f8c0f4100208dd04f98202c139614ab06358ca442fd208190f0087404e752175d0e648564c175617ab0f99852cc2d160bb30fb08314c2ec66ba90b1487fc4172a1e690a7682f443de96ba9848a85e443ef173a98e649e0c43fe21629048a85d74175617ab0f99852cc2d160af30fbc872a42c9169a984008732411ba08810640829c42ce20bdd3654831229d5308010e6482374154270293514974a4995208810640829c42ce20c9705ee82124d95320030635532a6100208dd3a948777412020b0105db82d7c12ca09113c188205c3fe25b291a0082ccc3ce616ab0ed5826c43eba08510ace56ca62f2209b10ab9875cc29661cb3057987eac74495d298e7482ba46cea1fb6ba94c2004399208dd2d1485fa410320a0f045b8244412ca0ae73c1887fc4407a0b3304f9858a4122a179104d88ab643ef15a299d2285d72d4531cc9046e872dc3b2e17770aa7873a412ca0bdd1d229e0c418d6166b0ff882ccc29661cf30ef99b422e05308dd0ec49df24169e1d970bbb8553cd7927180bbe4c23742a22397505af8283c15ae6bc985748afe417b973c98ac982f5c95923fad0a518550c18a617630bae82eac2f561f330a5985fac14363850a4e4c72ec2b7662e0a8e4c2b6c13b6169b0bcd82a6c11763904a764c5d8c2e261f6d34a08206a8d930801046e872d42d6a0b6ca564c564c2daa363904f982ccc103617133664c5d8c18a54cc98ac9876ac1666091b0f8d8314c2ec615c30eca8774ae1931e3f0f0e85edac193) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e92a5eac3004445214dca9eac21b46e0963d58be085a0287ab6f5106005f756b0120800aeeac2cec3e76169b0ecd8776c16b62932a2eac2b242aaa1d93054d8566c3f36169b0ecd8216c2af61f870bed8791c3e0e08a910bc8d924ec820855064992b563e6a1de30b8a87d4ac5ab1cc9346a858a413e61df30599852cc3ce61cf30459826c4f18a5f04b46ac73242eba78310fd5831a439661d732f8257d563f821ef4b7aac7fc4a1214f559ba482002eeab0801052482c343c427da0bdaac5f6c3b36159b0b8394f64a7c153558e8385c1c86ab169b0ecd8556c2fb62932a6aac31b4aaa975558b32872e2aaab0c010aaa85d14122235510e8385c1c3e0e169b0ecd8216c2ab617db0fcd885e4ecab08711ad095152ccab0c010aaa82d1410e21fb10ea8854c41081525586368263484ab08fb0e7d85a6c3b361ddb05ad8f4caa8ab0b5104205915615922f210e8385c1c2d361d9b0aad85f6cc3a240558f98822a2ff2b7395056457e562aaa1ee705728225aef2b0c010a6e8b16410f27b9585cc8766458516b958f81872e2972b41010b5f5ce5611f61cfb0b4d8766c3bb60b5b0454885e4e5e17595a0808783aab2b217927185965629ba1d930ad18768c2d256995b418945c2932b175d38cac564c3b5617ab0fd582ccc29661cb306358286c2bd632910b899ea563da608a2ad4ac21b4d3b16a9586008555429ba1745162c90a5610f21fd90bec8e3d2d92b091b0e8d82ccc2966084b0bc58ce4af12b15550aa282612d12b159306298246c3a360b330a5985bac2cd638d923d88528cf8625430b38ac7e243a4a09d4bd8ac24643f895b158ac9903942b4a08d504b28599418ca64e505c99d8543fda0961228a8740ca4094515840082374bcd2175d274487eac2fd20819056e872ccd7524ab10eb99d382ec2b7a15310a558562e7e1dff05c18733af42b5215390a82e0c2f1e52e4b90ac283ca5c952158bbb94b92c42b08010aaa8237417da5e691fd685d743b560bab0bd587eac85ca0b330f99852cc396617e9040c8740415ba1edd0bbb85bdc18e61ff30bb5875ccd7520c83047b8228c956214a30e8a875142b324a0504ce8790cb1ca5f04b2f2c2b243bb6163b0bb4822a2d3cb0ac90aaa8776c14f608a9042a82692fdcb0b3b045d85a6c2f36164706238d924192546e59192959042b2209b0b572c23743e46167d0a5154b9617da175d2172c76ac3f560b330e59874cc3ae621853182593962b260bed0bbf8e0f2b1cb0aa10bc4831e42b52173b04c88daca81cb0801046e9b6942fd21fe9040c8263c3a020add0f6e915943cc214b90585852cc2f560bed3a525f5961676173b0b4d8266c17760c7b0e6290f628acb1cc905f6979a47f5a6ba933329d2942f561fab0a59872cc15e61d730b24872a4136166658e64825842eba1dab05d585eac3f56086b059987ccc29661cb30b59831cc3e361ff3047585fac2ed60a1b0eb982b2c784a57a50eaa85aa42d624a0504518774c2ec60c82abd2c564c13aa15d304e98228c3e460c8305a182c4c3f22099d0ad4823c414c56da59a12876acdd4a0b330e99886128b4b1e990fe25e6963f22099d0a665a696103a175ca4d2c26a4750a3c24a8d2c200413625f050ac8820842d016ea58400873243b5617ab0fd582ccc29661cb30e9982bcc3ae609b12f828564439521681041087e22994b7b053a52c73243eba3a250f5482bcc136214b30ab952296ca8a0bed2f9282eb4814b08cf04888245abe4b08cf05d382444e98209172aac85d749a120c650e775ac9610021cc91c6c831ac12d60b330b59879cc39e61dab055992494175a5f0504d885c4454e67a24a492d8494e24b0a770f088245ac24b16653f1250496ad821648bf12c2fb42c920ba704009e8943ee22578b312c325c2cca66d0bd12c2004399273c50ed585eac3f560b330a59872cc3a6609f3063582bcc3ae616291c6c9df14175a5f0504d8831a43da216810aa08233c2a220a7705f682122ef8b71813d229dd143fe20bed2aac8292418ca6f44b9e2c7324b48a65452862858a413e61df30599852cc3ce61cf3045996b14ee8a0bed0acd8c0a4aab21d9b0f238d9249c0266c504888293cf58a164eb362c779c17ce7ac586329d762b58b0bad2f82826c4e18a159b1814955643b360bed0f238d9249c0278c53262c5e9418ca096ebc62c20041492164904109f822e18b74c10467543168e8a0c6529a29dd14aab26f458527824443bcd7745ba6096f043dcd6745849e87c8a8e8b63453a608e814b7821ee70e5b94d16175a3424b1a2c566c60521d9b0eb18791c6c924e012ca29951614ee151104675e516e3027a44aca2c2fb48c8a1ff10bae82924135a1cf305998202c139614ab3abc8593c12220be6a322c2eb42eb97a459cba872dab48b1cc904818e36418d60a6b0b35825ac16661f330a5985acc3ce6150b0ea587d2c2d560a7306058792c15d6089b0ef98746c1566162934c29ee1416ba1d5d05d682fb4e3097b858acd8c0a4aab21d9b0eb18791c6c924e01331882d74124645850eaa8564c3ba60c52a2c2c564c13aa0b9506295a616c30a15ad0ace5c616740a5bc10e7358616100215932c428566c605255590ecd8758c3c8e36492700998c4143e1e9504ea9b6442d020c5324a0852e43ba6175904e19e21457f252f138985e2163c622a14ac42ce814b78250851a128739aa10b52f11ed958216f27277050441874fabe0b0bad0f585bc163992165d19125dc16ff7268f905d6994143a7d7b058ed587eac16661cb30e99875ccc60b1cc90f58826c4a3121ea937e05341618d21ed13f0482122ca0b08010e648740c3fda41050b8087c041622096721dc5041610021cc90bbf9d3e4d40a08810640829c42ce208492d02db2a480416a05b97c94812940b09c30ae1824c2a40b08010e64823742b2675f90b64857242eba1dab05d585eac3f560b330f99852cc39661d3306398262c12361ecb057985f2c3ae61eb104d898a242b221f910e5487fa410321d01063a85924121a0b5505ba8a1341261) (ReplayFast.packedGroup 6 0x4d550fb292bb610f24bd5063c54bb6153643550acd50bb611a244ecbe76c2b242aaa086904549f5343ab954ed97908787486d944ed86008555429ba21790af48776c2fb61fdb3fca85a6c3b36179b0aad87aec2b3616bb05d882cc470c608410b2c859d42c7a636d8afa8563286db155526868814442f215e90bed9fe543b36159b1c835e5b63d1614b305255a5b6d5b25834a4b6c22c47e2d716d8aad8b22cc2db169b0e839d902fcdb1cc93eea914e413614e6d852082542ecdb08dd0f6f8cc4472b20bdcbd36c24142f295a6d846282f12d4db08010e64876cc3ce6160b0425876ac16ba0aa90f5487f14136216b131f0832643b8208e0b436c274c16d9486d846e8564c17ba166b0a598746c932a0c52b7d6d3294c5a94fad8b1f85c0c16bd57ad8b8b822fc122216cebdd6c7fb4a0f15bad860082b242aaa1d930b11829745916712d3b00885e41676173b0f9d85a6c13361d9b054d82eec14f65cc104dd875ec168e14c505529ccb42b621d210b988210411521d990f8a820143e6a0bd30469854cac55b69e1040050ab6166614b30e999b2b6408a4234a656cd5445a1274c0aa56c760c6aa21e830e83962b64492169b11a8522b67bd2662cb856c53743b2616230b1e9acb4180214dd0ea885d44e65a084134f2874c42bfa38f0b596c201411a608c2b996c300415921d510ba882104151208a8b696c55543b267ee50f3187d4c18aa1f35041285a92d25b14a335728a03ae25b0c010a6e8776c2fb6169b0ecd82cec2b361707214a831e2cc5b5f1121ea518b629ba0c79043c8e4143f321fd91e84548b63cf20984b116d52241001422d8f0e92762f85b702d0abf8feb49d1208a30a5193f34fb12782dbcc482ddab05b09650b895a0b612ca1f12a416da22411b9702d8ec4855fc9d1279891fd68528c11fe4fcda0249df362eba08dd0ac9876ac2f5627050599852cc9562091b050d85cf418a617630a895b7362b26175d1d229c2c4cb9b7195113a51736399215933dda827b4b99a0a290f7282c9c16ae1df70bfb85c7c2f3e085f0b2f85e4cbb6a76b50ad28799410ca0ba50aaf855bce29a15ed064f573362aaa4f752ba68747418ce0c37064787e7c2bbe14ff0b7f8cc44b96a63b51a4285b9410ca0ba505779c534d361574da406875fccc9a15a50f328599410ca0ba525fa54d362d3615bb05c250d363c8617f8bea6c7a743ea20b150f7887ea2ea9b63d9337a82e12ca9b27850ac95153640d20c6d2686565362bda14beb4a6c22bc929b1cef38a6d16d4143d514d85e888c94be09414d9ad98f6ccbd222924b726c53743b2608430b218b962cc9b1cc91a429f834841a16292e26879348202704cb126c5554168a1e11292a5713611ba68951ad982e54114614a32086976c4117a1eb8b426c2b0c16c61dd2b826c2374d12a0b95262893e3411460ac33b8653e3611ba16eb04f596944166614b3056187c6c16161dd3047e85ae2c71b09c3045150e363bea0aacbec6c5374a5222f211e0697e6415b609db0aed9be042d36179b042d8591c15f60a471b24876343d261fbd11fd53a362aaa1de90b7296042cd1b155b05ad85a6c3b361d070e7d924c2e51b7f95322a82e32c51b15a30ed182a4af91b14dd0ec98310c2c862224ba46c30044b020ac8b246c776c911a169b0ea88556c10e1488d86008776c2fb6169b0ecd8556c2b361fb1059882102ee1b0bdd39a88cf6418d5470d863696c32f61b0bed053b56c369a1a206910bc9cc363bb617db0b4d8766c11f6159b0b839a4329a1b155b05ad85a6c3b360a9b0e83873ecd21b2f211c83524363d72710d8b5c87c642e323018a086de02416157e0d8ac997fd475f21eb9059982c642dd647b1045188884a86215d320c85c8363bda08aea906c5464bfea1eb8a106c27cc2fe60b330b5985bac2e3608a3227a8528a881b08b10bd85e0362aaa0b450ba8857e2901b46f50ad2879942cca086505d29efd2bfeb150b058593fd6166614b306358246c13d63038bdfac75fc97e95bf58fc382cd415254bf585cf85f5c2f4e43f4b1fac57b4397d43f58b87829dc143e15ed20fa537d63c8e09470ecd8216c2b36083b2f5a567d63d7609bb0b4d8266c3bb61d5b2aca507d63a7e16df05bf87dfc11fe45b50e7755bd6689263d8b37ace0c42ab546f58e648564c690a0b5d04d482674c9ea689504518574c158609d520c88232cb1624870b27ac2674d32944f5846e8564c2a1647b10f5c822f4feea15d339a8976c2feeb0c530ac957dd6399249a50ac953dd6100208dd05f485fa43fd20c1904e38265c17ee080f0f878223c2d1e158f0f0082b741572150b0e8582c2c16661f330a598246c3ee60c4b0f55823ac2fd614cb0bd5827ac114614a30ef685e3cb4ea0bed045b569d62aaa1d890b729c1d439e27475043282e942dee09f722da941d2e8eb159305ae8567418a6086311108574c178a51e0b83ad81d4a0eb15ed0507581d69f6a086505d285bdc8b6a09f6a7dad5ed44cbe0b42abdac564c122a3a8506295eed6100208dd2ada85fa43fd24b35055c58ed6662215ff0f328d212bb6b15930bc9856dc2cca76b4aadac55fc3b3e74b4a2dadbad4740a49d917908741c2e0e169b0ecd82b6c2fb65eb5b06090f52dd6b1f9b25a095562ed6b08dd268087d2c29961ccb0599852cc39660c6b3ac882c2c2bd66bb105ee572d62cee33110b328d212e96b08dd1fd68228c2eba1dab1a4282ccc174a172b0a55831ac123667350b369a22417b94f358e838591c5e4238c8b39ac23742b261cdd399a8314ad66b091b149252cd6d9f20b0ab99ac564c7f5a7a950400823747f5a08a30a5185d742b8608bd0ed585eac166614b30f0585cac1616166d055c942442c4209d8b71acbc843c222c30bb1ac79cc2d5616eb04d88528c86120b5cb51ac2c2c2f9672358f5c85ae4e9620800a11ac200415e60b0b361ac592414921eb90b5c82d0499c14435856d8dfc4e0695835a9488f034bf3270358a6e82b6c13b615db37c085a6c2f36085b0b23822ec148e3649063c821e4bc12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d852b1e8b42cf10563438ac99450c7f5a08a325028f09418a60b330a8d8252c3e961f330ab285d2cf4da09d4a8a1c73242d921ea92a219d90cac856e438b758746c5249764397d6875caac8708010b58826c43b8270dd25028f09416661dab3fa05890e167608bb0b4d85e6c15361ddb04ed97ad2a887303d06395910e11ba15930fae8944c3b560bab0bd587eac10d660fd0a518228c16661f330a59872cc2d661d330639827cc3c160b8b0b258246c10e61f73062582d2c1616154b050d875cc1596654d21819860ca5620c530b9e87b4c2a25618384008732411ba159329588314c39ba08bd0b9e87b4c2ba66c49384185b24f10616a90ac8827542d0253030ab292c0c3e8a1ca5061085f043d617883840085ac413621dc104985c20e399216292d819c9243da21ed9338182754294a5a6d0a8a59c0e11aa6b03318185f12b607410304005ac0e3e8a5300a581c2004178251a4a981dc6e4c6071da5046250c0e10021cc92a8185a0439e21ca912125540e10020a010aa09580c2d6159038aaa875dc156e087705bb9780c39cd41038b58939b43d615e0385a291c349c070aa122e69e912ac0708010b40878c42c82154104d85a80e11ba4bf10ac95c80e159215550ec98295412d21d690f9a85e14112a0b590fa9852943ac61632ac01c2b6cc2da4434a401dd904cd8170038aaa8764c2bf208050f9a825e43e862ef2a7fec5f447fe577fd846e8564c3b561fab0599872cc18d6091b0af58528c97e208a2a1fed4a44ec82443504648532418020ac90f8483224781a7090acfec734429a21df0a4fec555429ba1d930b21856fc14fe0c6f0468881441162155b2cfa85a6c2ff215bb0aea9f23295fb0c010564821c45a42155b042085a6c2de27cc0a67ec31b416fe48fd2c7e824ba89fb3c0d2fcc5e3f6ca9a08a2ac7ec5554168a5b0ca47ec23fc119e50fd8ef691df2c1fb1dab0fd582ccc3966091b0af58a492eefb0b5b1f9082632cefb0ac10aac51df63cca6dccbdbec31b4125e53bd0aaa52df615421e112ebe91734f63a14bf2abe575f63d9e51992abe9d5f62bda4e88aabec280cc109657d8fb482ba42daa363904f9877cc2fe60b330a5985acc2a1616eb0459859ac2e367dbd05018228c29462925181c9953488fa0aa1235e85d3c3e9e1ee704278313c3f5a08d1244e9576288fb4fbd0ba782efc2c2e15bf0b1782afc8d7a78b1049f93a34877a17bea7dec245c8f7a08cf355e874fa8f7b0c6d05bf87dfc2aaa43bd049794ef6168a5b0d047f50ef63bda70b0beded2af4119e38d904518528c6072654d235e82a84f16216bf0600855542f5e1d3f048b87efc125e1545063697bc4b7e252ed1f5c51af611ba1eb939d889fe2d57b78b132b852af673d62924b95ec77cca57b44311c6c58af62d36179b062393cd2b97b1ded36e65b2f61166166b2b9e5d2f644ea081aaa5ec5554c97b1ce50ef494f52f17b1fa31b84562f613e61df30bf982ccc296616b30b75859ac2e363291149253cf63a660c6b2b9ece364ec79673d846e8564c2b3a35b31ed9856ac16661cb306358246c29d67f490629824f4c879753d846e8564c3b561fab0599872cc18d6091b2d84857ac18a6157d0ae199d1417b96e3d84f69f0b29c7b4f5531165d8f6408a45ccab1ec564c3a6608b30599852cc2dd61d1b221e5c8f62b3a175d0f5587ccc17557c3d8ee0858c2b87b15950eca891d4784a543d85998f6cac87b15c30f91510f6abba0c52bc1ec2b7ce079583d860082a6c2cb654e0b81ed80f4607a09f2b01ec245c2eba7fdd8ed585eac3f560b330a59872cc3a660af30eb988614c7396bdda78e9eb74430973dd8aaa856943aca1f6504fb85bdc9b821e153de05d7763b2a1d04aaeec21142b8608a2a2eec7aec1376169b04cd82a6c3a0e173b29ec9de5283bb091125a497b76f6aa2178b76ec5d8c2e254edd9124876e2edbb1f6b0b758206c428a0b22bd6ecc0f43a655add840082374296a1cb50f0654b76cb3a15a5056a82d542cca0965063285e94a1ba175cb26ec7a6c2b36099b0ecd876ec1576522cb86ecfeb4114550dd846e876ac2f561fab0599852cc3966098b063587c6c2f96176b0af58228c3e460a03049e975742dba4b1d06415757610021555046e92e7417d21fe9040c8271c132e0bf704078223c2d1e158f0f6e85ddc2f1e09f70b7b8741419061cf70fca85764128a725d290282b9ae4bb1555282e94f641536159b0b4d8766c1676157b0bed8791c177221791b2487cd4162a0a2522ea541762aaa1d9323169c4b416761f3b10bc85a6c3b360a7b0b23875ec6c924ad5369652e7611ba0bdd284c8a9d2c73b08010e6498c14be0a09b12682858a2eb3b734917d4556762da21fb0b2cec2b7c161e529cbccec5fc410125c9cb4cec30042aaa09f5060e96a54cd1a728d047d857a42d365bf1238e821c2cd3b0801046e85fa43fd217770522852e2e53b1d430f9154a76f0621ff106049f2762eba5c9d8400873243b5617ab0599852cc3a6609f305798ade42d01489d9d48987b2e13b0bdd05b18314ac13b1f0729aa8216c3f3653d8b78ed4a64ae394f1d8b229beb2ee3b32910b8955c76148a38d922e651c762aa26240bd8ec2914bdd95b1d8fca8576413494b1d840082374296a1cb5048650c76a0f208dd05868743416fa0801046e85d74a53278310ed582f743c420b330bda8ac62c23b33390bd550476d9f20a1abf0ec29742a395e1d86009cd2461164441059d85cec3e76169b04cd8766c15360a5b051d8201c883a08410e98877642b623f17128485be44c61441d8ecc958c2f03b08010520825043e99481d8bed8c22c3b3617071aa850076159215550e8a856643e6a0bb9052a82214f01a08a8bdf6de2c4fdd95beda8e4918b4e25a0b3b154890e62c7db0b3b0acd85c1c6aa266c0b6f6c7d142e494ded8aaa938c411a263d90f98825e4e91a2e590f8a9e0342e861558b0f6c55542a8a440cbf76c76b4bddb088322e65bbb6110678b1351a5dbb63e720c610f28853e28ddb1e1d2bac5ebb62aaa) (ReplayFast.packedGroup 6 0x5973a4b98245ad2e7631336e6525ce2aaa1de92be9974cc3c9a0b7f32398569439ca16e505b29e9cc8a6244e2bd39d72f4fc4609cf0e8f858542a326c53336985d64294631b10b75859e416661f0ab239d86cc3efe0b9f3fd9561ce15b609db0b4d85e6c15361d07057d9a432ff6777b322989bece93464fb3938285d72ef6708010aaa93434f3660c4105a8876c410e216d10ba28551499fa3ac50b4087efc2f5e1cf5119c8770c7f4a1d2cbcd9c3004159228252659821047ba2690cb0d9c7dfc173e0c01339993434b16628252659821043bea0b8d371a8bc843a0e17070b4d8766c3eb60adb0bed90e643be14cb3854d9bad42d361f5b056d877c4299158b3856482d442cea1db10f98822a43bb617db0b4d8766c11f61707179085e32ce67155522989268c7f5a2339047f85ebc8efa154517d48eb44119d5d33a29985afada6715550e7285b942e9e50fd0bdf514ce8fa60b7f3899564ce18020a9b05fd8f5e2e2671f7f2f19544ce2aaa0a9b169085a6cb7e95e3385cf85554e4a6631320698300498661e810efa82cc411fe4e8d179099a343a0e1db10b4d8796c15a14c33860082b2411fe6e3517908741c2e0e1f070b4d8766c10b6155b0bed87e6c115208410f98853043b6157d38636821b48fa716bf2c8987efab7a70c6d04368237cb2261cdea9e9c23747f5a14a3045188bbc2a862ed0a6e9c23ec39f6169b0ecd82a6c3bb60b5b34895a74e18da167505a89ddf410e161d3840085a045ae21760af69c5b042ae96ed3850f873bc119e56d3a1b899b4e11ba6c530aa187364a8620bdd04ca9e0242cd562d38b4082704123264e0ae69c2b2411f61cfb057d8a0942d361d9b0bcd8cd143bb60b5b04ed876c44a0a08a8a069d644c8aa57f53aaa99380abea708010b75827ac166614b30e9982c2cc3e17b5384008eb14c7aa6c52a5a9c53743b7a15bd04e058d4e8aa61d3ea1a9db14c39b24252aea9c7d4c2f3a1fe30be1858caaaa70aa122e6946628aa7699324a982a848b9a7944a4a9c5c3c2f4e0b9f0fbf9394c122d7e538a51907c46d1a16eaa729c29dc2aaa1de90beb85b7c2aaa70530fdf94f54e4a716e52929c23fc8a624048a129d7fd42a3264e13a295b14ebfea15190e5c5d14e100222210ea1854642c2a29e90f75829047cb170538aaa878d4168a15450beb82004119e092f0bd791734bfea3ac511108750c2dd61eeb059987ccc10561e2b06269e0742d021f593189823fc8dda1cef0a8c82194397169939cba82e7c180215550a6e9d24c143215c70acb852dc2dce1d0f0e7285d143bd2086d162c82cec3e7608bb0b4d8766c2f361ddb05ad8276c7c4174938bd38245c180215550a6e85d14b6261eb504da8735c2f6e1cdf0ec6873943bd2086d057d9fe547b42179b04ed8f892b6271555053b873943bd217d7218958c4e3bda4048a189d4f543f7d7d138aaa85374147a0b370f8b875dc3cfe45138ba2992f2f2270bed3c095644e3c9a6440b489c2b2410e26655159e5444e3a6608b30599852ccdc855e138e83852ec9c270c010a6e821e4f72a0c78a309df38c39917a138e6494534a6127634a509c74cc11660ab30599852cc2d6616eb3609c746c12d674138a519a80c114564138fa58ac1439957813b4099604eeffa175cb409d0f8c4e0a3424b809d827486d950138a6e82ec42ab60b5b0b4d8766c17f61d070f9d9d90410f223f305fe8200c39594be3ab719138c396e51a33dda50f8eb9c60b0f20f1829dadbc714dd0ec98568c3b461f1705df879fc2cde1fff151188144bbaa61e393488deb283c74ee331c45fb8e2dd61d1b25388228a9dc74e893b71deb749ea956e3b17187d748dc71dab2dd09ff72b5c7716d2f6e8814295c7716d05d85cb8e9eaa1d0ca971c24443a7d62e38e649c8f4f9c716c92d8a5738e3b120b0f22715338e399216290ee896c0ac9c71e1d22da5138e2aaa49a3381682a84d8c615a50b729b73411fd40e38fa9831743b3a0aad0b86820b2eec715550e7f826fc18fe1d1704379c5b43bd263d8b9b1c5554162e1de924fe50d8e159215550ec9857543e2a0895045487d4c3f3a1632bcb1c3004153615bb0420877642f0951638f5d826ec2d36099b0e8385cecec820c78bb31c3004159215550ab8875c413ae1f970a738775c18ae1de905a298f64eba20b48b631c5e9c125e170f0b6f85f5c90c67989047f91df4e0c54863a0919c18e3efe08cf0aaa87514c7466ba305bf9ce8c11fe091738b69ed546a6655230fdf5ae8ef31208ff39d1cfeb4ef9a14a2b1d1c200439926443391e85b243d5254433b2185ac43b823fad045192814487949a38beb85e9cc34551a3bf5187322c3470b9f0ebf9aa8afd476443391e85b243d5254433b2192d0c2d6146a38aaa877a4168a454cb551c5b7ce5454aa3a65882f32e547170f35e19388c99460aa122e69d5f4a3314ca386008555429ba4d230e728cbdc3efe092f0e7782dfc2d7e09170acc877a462e22c590edc827f484822241047f9b7343f4a6d23050f87efc7e8252ed042050c8e108209790a68857e2da473fad1e395348e3efe652304675548ec1fa7e40b291d1df482460b7f2a11874fc2d7e0917047f9848e18da58fca091deb74f7d97e238aaa85b9411ca09eea711c5554a58657c32d119488c2dca08fead11c2a848b9a67b925be87b9aa44758230b9c82194f0461f7f0e9f85afc99fa0916aa11c28bc2c5e4cfd04f35e08ed162175cac11c7dfc119e0b7f3811c555465ee092f0b5f8245c11fe1fbf0ef49c5b440a157c3b07e85d72cf87092f0b5f8245c83ba08feb5e1c200439926443391e85b2415521ea904d49510cec8609b10b5882a843b824b4333a198b0c7f5a08dd0ac98528c11464a051e128314cd6e20b330e8d822f42e7a084b2d61c52cc2f8a1fc50bc598c0aa5870a6536e658b0ec6865cc30fd29b732b9873fad0ac98228c940a3c25062982ccc3a361dab0a59822ccfcda1d3f0fbf82dfc119e1cef047f82e0c93b17743b06092074125d67438aaa856942dca1ce536e68273a9687)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158d0556829d42f86163ca62dc55543e6a7e9b052a825e288b715550f1a853942eca16e5218d825dc3d6e09b70bdb875dcad360877394d8556c2d360a9b25cd87edce30a539aa5cdc76b42bda4122a9cdc303418da782d26865f66eef5616b7151999faceb370b850efa87f0ca622158cbccdc237429ba0b590e6c85e1417ba1fc30f1e858f2fd370c010a6e85fe42bf2174336f555a6e2b5a45cd055092a6c3f6e782d26e552a6ed0567becb94dc7934a9361fb70ed69fbb4f7da0aa128898814418ed549b8606831b4ae360ab710349fd4c3dc21fe12de0826b415360c770b4d9546c9e371e3b0f5d937b2ae3777ab0b5b94c6c18ee09ad2ff99fd4cab3a4ff2a98dc9e04a8d661eca18dde44c855609ad0ad68287ce2361ceeaa8dc72ec1576169b0ecd8556c2b365bc113c05c46ec0361cc9308ddd86c2d9217f1370d5786e10461f52b70dc2fb4f1554e1b8f709d232ec371cc90b14823c43c2a5c1b360d85c643e3230190b5c89ea42a160995190a5706ed7d61592b60dc7ae43a160b0b0b8587ccc29661cb306258532c2de6671504e25406e159a1cacb00dc27cc3be60b330a598542c1166276f10229c432cfd77beb3c4a51faec9ba7beb85c287f0c3a716beb9022874cc11660b330a5987d2c3a367c2b04ea5b7ae2ab2163d0f6098db2abd753090a85597ae3f5a3fa8a2f5c56b48f563822acf5ddbac13a969eb8bac92baa93d70ac90f5d967d42d361f313e605fbae2aaa15452d7593bae68922fa8bb75c2c642ef235390b9151bae2d725bcb0a8256bae15921ddb1f2452bae13e615f30ef982ccc3e6614b30a858792c1166178b0fa29e3aac9d70b8b0b259b7b2f1d708010b5c93b842e4a78b105e09874ac1d71f4b04658532c16661f330a59874cc3e160b8b0b458312c16167d6ab5b5c2b242aaa1d930eed8591cb6e208a8beb5c20042a321cb9327087ae42d0216410520930ac3ef208c50bac859e2e2d708010a8c8585413aa1f4b04658532c16661f330a59874cc2d160c4b0bf582c2c3d7264e10b408590414821fc5057c8550c10c54c6b848a82fb4e955546b855082644f0d5446b8fb8858a2f0d715190b0a87ae42a1622d90e85541ae159208d131ec8556c7512169b0f14898c2ef5716950bac8b762cf570bed3dd551eaed40614a2bdd5ce364de3a096b15f488112e75759f30e5654eaeb9f25adcb1d5ddb8ca53943ab8e64823742b2615dd0b5187a8c3f260853045f876fc3b5a6f552b559daac9eaa1d33045982ccc29661dab0ef99caaaed5739793e4e55aae39921cf3057982ccc296609f30bd59caaea1721628a955c780c3a0677f0a155c76b43ac27b1cae55c5d642d2a27a8a655da74cd3e574abbc9590ab4c95709ab0bd5935e2f15708012b959e4ac166609cb0b95852ac2cda4a2b0f7a974ac14420b95239555cae96560b333c9551cae1016172b0a5587facdb814b2b846e85cac2956166d251587df43ed95d2b84009e4ac1666080b04e587bd414422ba2bc95c5aac3b564d78b495c21b4d339492bb6a08564ae25714dd0ec9913f4fb1a0adb0aed9be0417ea169b042d858f42c8e0a470b3188a2ad457161d21fe528ae3fe2176cb915c2b2c2d66086b0bae508ae15d22c32be15c265418a55c2b86368dc12d8572f211543530ae2a3209c4ba15c2374297a0c74b215dd9541801442b8b4a94502f0571fad1bd4560ae7f5a6808b415c22cc156673f10a5985accd825402b856483034af967bcb0a949afcc3ced57cb8564824a4d7e61db6bde5d932c14ed5bcbbe1e82002d7970c010e8387c1c2d36085b047d87e6c7d72098cb6e5d9d2c2aa94dcb8aaa856943c6a54cb050985d9415ca14e504db872dc3d6e45cd316582adcb2065913063b821b4c91a635317908741c3e0e169b042d8556c3f366912b165d0d4cd8a608770bac831b49a1a47490b5b5532eeee60b76b265c2b242aaa1de925f9878a429527e4b2ea582dfc89c6774b0e7285b943efe614abba5d5f4c8e964530b3a5c2d14d225474b849785554168a17511042821c42ab6169b0e8387dfc5e415d4b8f2685554afa647d324a582cbc168a17510438955c4dc99494ba929824bc3efe4e8cb0a5d494c99fa6d32bf25c73244e0a2a391d62858a4c826170f38859a92c122d5a4b8fa88b4cad49715550e9f98a2cb2261d43111085bac3dd60b330f998262c1056091b0f15831348f160b7f0fbf85b7c3f7e635304369fa2c2e8a08cf0f3282194174a41f5050f51e2e16fe63530400855542b261f7f0b6f87efc10da7e8b0ba285514119e17af22e685654f03a09d50b4097d4c3af217c1058c8d4e4ebba0c52bf45c3004ad16355128f987a0442e1568b84008233c8b9a781d0b40857042eba21711790914c2c517155505bf97c2c2d7e1f51063687dfc2dbe7f0b0bd78551410e27dd11d689d44495fa1d312c689bb4afe1735b3119c57c2e2d7e1f5106369742c2aaa1f7f0b6f823fc14ca1e650fd2873bc119e0a1f0ba293554b7d95d0b8aaa87dfc2dbe4d0d2c39821c4299217450f788233c10ca1ceeb885c55542b4a1ce50b728239416ca760b0f269bb4aec177a0b0ba78207cada608eebd05d644c3a8622210b7587bac16661f3305c5820ac3c560c4d2a0598c4c139d540b840091734f03a16812fa99ed4c2f820b193f11825bc3e8a1e95184457fce294615432bf953fce2dd60b3317d955fce114609c30b61950c2f7e7154517d456fce3bda6fb2b5f9c5e9c97e717d736f95cfce29ba6e351b2482e3458427b710f495b7ce3afe4ef2a6f9c5554168a206904688756c5c361dccacf9cd12417f569f3860096fc4528a0b8ca8f9c300475a235510fd887c1c16626e30a779d9bcc3a7d76f3844485c24e91966f3860082b242aaa14dd2cb987ad4136a089f04c08305cb7a61de904c6823ec29f61cfb057d85a6c13361d9b0bcd8776c12b60b5b04ed822a4aee615a50b72878fceee71ded34b955dce159215550464853246c42170904b485d14168a15450bf7876c43a9e0c2f04d782b44174a23390b4a87934a2e1) (ReplayFast.packedGroup 6 0x15990e8a9f59443021db9162c9091c13fa0baf1480821b4d2254f67adb382f3c2b32218117d49ed9e848e0c1eadb3c564c3ec60c5339b3c246c16667826b1b3c55543f2a15d90edc82cec2e761f3b0b4d8266c3b360a9b0add8741c137609870ebd9c2b43e694167846e8737416c66e678ac98298c18a65e9105f55999e2aaa1f650eb29499c11ba156f3c5e857baa4cf4c67046e875f417ba1fa30e71825ba98cf08dd047182f743f46173d04b782c8c3ec6253ca433c300415921555064882a442d221e670fe38309c3e8e09110ad88556c3ab6169b04cd856ec3a0e09bb1aa88a35c3baa083504c2826e42bf175a7860082b242aaa08dd0ac985f54146a09352393832441522169105938799c3f8e0c270fa382444a14e44a7056287e8c17ba0b630a718314c124e091b0aec82cccb98216eb0b4d82c8c3d76434ca253d07642c4e35510acc8741ce46215f8a853c237439861d7d05c282f743b761fa304cd90764160e3550a393df49ce64e6e270ba398c9c2f8d73278bf385f3cc64f09112193d207442f17d278a6e8764c188616430597831bc162e091110bc8776c17b6380b0b4d8266c3d761dbb1a40856e42b096e27a31382a84122236753313c239ccb394627846e8564cad8e217930608239c2bce09e70e739609c2e7a782705998246ca84f0c530f698feb4164578278ed58d34ab04f08010564823742b260bdd053e82d8c3afa14e332ce82f9c2bb20c53048d8746c166614b30b058212c3b5616eb05f5822cc2f1663e10fae9db7416460a6304628271448ea1e4305628590410d25cc10b40822a42d3615c10ed487aec4e120804ab63c776c2fb6481d0b4d8766cc7da15cea563c73242b261d1d058e87c7418ce0c37064787e7c2bbe14ff0b7f87ebc2a5e14cf0a8b8cc4412221dab05d585eac16661f330a59824ac3c5617eb050d85c4c3e261d6329a39207442f24d46a9a3c555411ba1f650eb282bbcf17a161ea6a3c2374e48e1ebf2ca385cf4297a174caca3c555411ba0bdd05318b14429c61f7d05628587c2c5a1f950aec821fc9dd65cc0a323d890cec017a4784008790414821f78a523c905410017247a6aa92d22a48f35513b005891e133a15a8a123c23742b26175d1fd6876ac2f560b330a59831ac12361f1b050d8b2cc18a609c334268ed42808f0b830ec65fe1e17e21d6305ac852929f0f08b10fd69ceaccbd56787852b8585498557b878ef691862b70f096534c35ae1e1542091133128765aa70f7989047f58e1e18e21e970eab8235c106e16370a9b85cdc15ae08e70bcb9aaec2bad69878ef69021a930f1fb705638325c39ce0a970a5b85edcfea6402aa743c27a4fc957687bc0e9ad02ad0f16090f68879a28d0f52870f818f41c3b8e14cf0ecb94a62a50f6f072043825943cca1dc70ecb872dcc00e4fb322715921e2dd60beb040d8528c114646190aa18746c88622c50a043c5d742b2665cd0ed55bc1e11ba33110a67876ac175617ab0fd58799416661f330a59872cc18d617eb050d857ac3e264d078a518228c2e7a2c50b283d7d5410014507840087324162217110b585241e556209f2b883c300429922d45056d8276c2cea169b0bcd82a6c15f608410efa82e32f40f1fc104765681e3cca6b94b503cd8e413e61df30bf982ccc296616b30b75859ac2e3645eaba03c30043b260a5d0420964cc16621df50a56820cc18b950078afa82e32c00f15ad20245001e2aaa14dd0b1185b6c3db6099b0ecd8296c14761dfb04c382d6c96a61fa91028876c42c7a1d9d059a82f542dfa0afd0a619b5c4115a0bccbcfdc59d459721f2d0ac6527ee18020ac92aaa8d544157e1d070b8387c1c2d361d9b042d8556c2fb61f9b0fd8821c416621f31146454bee163215430e5c85c8c140a08f8b67dcb6148b994cfb8ed682eb4142d54fb846e87b0c3c0a160505ee82c6411f221690e5c543ee18a60bdd0ae18550c2e455f7b8e648564c2d2a175934f5965ec16661d3304c582e2c2c96091b327587d14f1d60b0b0a598532c13aa09150b148314c18d215c30f82565ee2a161f4b0b75967ac3971517b85648555411526b6b052a87d0cdd214e7b8aaa8764c3e2a1f350fca8315412f21f530fa18b962e4f715253a3d856b4953679133fa99e62480561d3eba3dd2e6ce0f61d3f2c3d826b43f7d587bbc899fd4c90f779893de55c1ee185a72bb05df824fc10da66bb0b179deacefb61daf054a822c499765bbb8600853743f62155b05ad85a6c3b36153b0e5d856ec3a0e17870b23873ec108e1e7904c282e145e42364933f5858e42942082334ce858f41826158d0fde8324acd771cc9355d821dcc036611ab55dc78443c3a4e8cb95dc7eb43efe6cbab15dc732413aa1e150f34858a2d977711b385d532ee1542490d0a8582c2c166614b3048d8532cf276092eb85ddc4ec1542490d0a8582c2c166614b3048d8532cf276693b3a9d87edcabb20ae105f082a6c2b36169b0ecd8556c3c761ebb055d937b2ea7771850f0882a6c6892729abc9dc564cf8565140b49dc2adc3c220a2eb89dc5554a6aa205129768556c3ab60b5b0bad85a6c13361d9b0bcd8536c3bb6163b0a9d872ec2b760bfb04838591c3a8e08db051d824ec13761dfb0aa387b6c39f60b7b1b249076c3cf267db0f9a82a54efb60ab72a76828baefb71615307594502cfb715550a6e85754c7b62f2134869b0acfb360ab6b1edc30042aaa1d930fdb828bcef5615af19d199fac170a78950f408208c3e421f5305a4832543be141db8564855543b2608d13ead87edc99b615d5044a87c543ea608a90f9887e74c1225cdb23989f36e10465230ae6dc5f0c13c64362a66dc55542b261d930f9a9c00c12324f5b04bc856bc2ff217590fa1872e43ea6150b0b69889d29eb70c010564855543b260a550b2a822a43ea61d9d0fa182b4c3f52166333be5f56e159215550ec9829745e4258fd34ce9b0ac9cb608a90f8a87cd4e0067e9b0f7c825e4116216850b2a9038a9cb715550a6e8764c3e624c5b0aea822543ea61f9d0bb4826243bea))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a704338599c2ace1767041385f1c3b8e17470f538569c15ca08b12f6797b749c624dcf9d4894f62eb9f68cf05d382f5c939e79cf9fd69a0249f6643e2a4e7c564c6c7238230bf987b4c47097ecfb9b182cbabd9f609d2eea94bb4900576cf8aaa873a46c720a970bf985b942d66171b32a68a494ecc562cf86008555429ba09b50ada8237c185e09af0e6f8305c3c8a4f86ac67c5844e2d968cf8ac99053c2dd61eeb0af582ccc3e661cb304f9852ac18d6091b0f8d878ac3d561fab062998d3c2eba14e9304758d3e10021cc938a79f63c79a608010e6482374162208910fa6876d417ba0ac328a75c53ed406514fac1587d543ba5414f840087324294608a305d39c13c29d2644f35038b34c2ce209712127829ac3e661cab0fb65093e11ba6a0305ee8546c16fa1f330e55823b2c89f0bd71b1c827cc166616ab0ed59823ae09f68092bc7831ac2cd60b330a5987d2c3b561d1b253855e3e10021cc90ac99b63c18a630390ae99d9c429660aab21f19f63e2ce209710fb65b63e3992091b058d82ccc39660a8b0b658772c2d561dab064587d742b3a1ec904d490f8c2a862339313b859e4f48e4e88a347c732414266af73e87820a4185209c9204785c4c10360c1b050d82ccc3e6614b306358246c3d5617ab04f58528c11466a033047c56742ab9408f8ac99dc3c2dd60b33048d9b322ee1f08dd0ac98528c11461ed30ebe8564c18a65431048d8b34c2a866c0ebe87c2374bfee17130f899303c921e4087268087d2c1196480f0e655243e10021cc9046e8564ca41e167104b885f24b41e14a3045185cf43da61d7d2a185683e2dd60b33048d93b24fee9520f8ecf8d8e4d40e09f3151c9b03e166670b0a607c732411ba1593058e855743b560bab0fd59203e16661f330e59831ac2fd615eb268357fde39921593040d8306c1436161b059987ccc29661cb304f9831ac39d6091b0f658532c2f5609eb0fe58528c11467af72cfb82c742ab959f78ecf927dad3ef78b1391a527de10021cc9046e9a80c6c72654d1492859c412e21601313b873749d920bc2bd7bd340466224086b57bc7e14108a0c450522859143daa17550a6a82b549dae49772cbb923dca1ee0b57061b9e5dce26d48f785938319cf26d50f7b89b94ddc3f4e1fd706478577c2a5e14cf198882cfc82ee1dab0b0882ccc2cee1d3331bb54dde3b3e4576b1bbc2eac2f561f330a5987b2c15e617cb050d900dc3e254577941e945daf2ef736728bb565de2a2e17e73c9b525de3dca1f9f3c9b545de88ee411d0f89505de3b3e0ba723db873cc15e61ef30599852cc2d66091b0bd58786c66221713223b87c4ac4ef08dd05ee831d416fa1e0cb63bc53742c4632db0b1e8c4a42f0544778bae876ac17561fab059987ccc39660c6b0bf5857acc26e08dd0ac98314c14c61ed315a851ede10021cc90aaa82374fe6e0a710b38879c43f9208370b008540415ae0857296b8312439ca1de9365b904743e265ab7048d8746c166614b30ed98772c2cd60b610e8682c343efa14bd05ee56ade607a164b0635984dc14ae1599128482d642bb25e40b65bc5c4c10360c1b059987ccc2c960c4b04528795c2bb22509048c85664138a0a56bf9bdbcdc2dfe7936b79bc23742b266537059f954dcba6e78270599831ac1236411d0f899059c17ba173d2a13574de507a411d0f8994a64c26d5537b8eb85c4aca6f67d72f1b9e4def04e0b33048d944dce26f411d0b89544ded9921592b09bc23742b261fa3384e578de2aaa1d1d0a7f87ebc66221dab05d585eac16661f330a59874cc3d9617cb050d85c4c3e2640370b3b877a439c6161f0aec894242b320b99112482bbc14fa1fa33b36500de10024f55397185924eeaa0b0d0ba09d0aacfaf08010aaa873943eca1d65101e82ccc3a66091b2ceb93d542c920a4922eb8587c15de0809376b5175eb9f2431d296e5675e2cee217520eb9c75e143614b30bd58d34a83af15930b8987d8c18a56ed78a7885a029daf0c0d33f896b5aadaf08010404829242f821724ad6bd2b1c823a4cd6a56bd3b2418a572d78421927f2a5af08010e64829c42ce20c49064b5b35ec7c21648a66bc2b242aaa08dd0ec985c4c3e261d630bd19255c3fca08150ffb8227c18be095f04a785abc3f9e1fe704889cd5c3eca1d650eb79e2f43bdd7357846e98e5c3ade1fa305ee8538c3bde15d90b52829ec2cf6169b04cd82cec160e5246a4abc30042aaa14dd2c2b828642c321e190ae38565c151e14f70fbb82bdc2dce0911262b9295e3b727257859d85cec2d36099b2d75826ec3e2a780ca62bc555411ba1f650eb287bdcf17a15f6ac2bc300415921555046e9165c3f020b710f1b82cdc172e1f970a738fdd4972e1f650eb28595cf17a0956a5cbc2374c72e74170b2b58e5e87b21599043d831ec2d36099b0e8385cec6aa22c58a2cbc233c3afe15550a6e8764c892e0ba305b38597c3e5e166f0f8b82444992e1eef0fb2856643a2a1e25043d831ec2d36099b0eed8756c42f22fa92123879fa992f08dd0fd182f7416c6243ca24bc2374a22e1ca70b8f830bc135e0c17190697c5ce82e176eaf8bc55543eca15990e8a90c5c922e21790eed85f6c2d361d9b059d821ec2f767916a18bc556c3ab60b5b0b4d8266c3b360bbb063d87cecf22f1e250edc857643989491797d49091c39bd5117bad39219cccce0b7f230b82a84122236750ba385f9ccc4d4617846e95b1cd7ce1d9f290b9d05c3bcd5217846e9705ce82e14aebe0bc7e6cdb955c17846e9505c3b9e74178fd18f542a82f4fe7280b9105e5f52734910c08760c3d0615b911245405e11ba6fe70fd182f7429c67b66b7f3d091c29dd4fe78aaa87e542bb25bad2e608760c3d0658acb5f3c2b14122e1d9f0aaa8237482ce0bdd0f1e85cf4e9ce6ae70fca85764adce41e70bcc885042d36155b17d49091c3c5d41e78edc82cec2d363fad24e48730c164556e78aaa856643a2a724710c098d9ad5cf0ac90ae7856644302424705d7821b410e21fb10ba890152e9cf15550a6e93d9c2b9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbed3c1e71806122e0a770b5f831b4ce927013268685ebc3f7e1fb10ee18d0942da23e14c900c73243ed208e90a74873a415d21f550e6a85b546cea6bff05eb858a413e615f30ef985fcc16661f330a5985acc2dd6089b0b3585c6c6522f001053b720062b265fff32107c006effe5bff0aaa8245c2e8a54bd3fff915843f7d7fff8ac997ffe3c4636bd284c8314aefff5bff0b5f85554122e17452e1556ffe3c3a08feb5ffc2f5c3992162935038e08c13e615f30bf98a8e439860b330f9985acc65ee16eb0f2585c6c524a654d2b63903fc877a65492b4c9a8acbd3258030f0b8279c2bce1617046485eb488820bf1059d87cec297662430b4d8766c10b60be70a6d856ec2c8e1d470ebd85bec6c92720305c6877d42b1140ff8e73821dce48e0ab6b7bfc280c1706355126568741c2e0e1f070b4d8766c10b60adb0bed87e6c98fe7c7f3cbf873a415d20c970e739a81c9aaa0876bcbfda5fcb70e0c96b4bfc77b4d0fd497fbd099d8d4166646e5359a505fea7221cc8bf3fc20043c9a644111108750c10a27e530b758250416660c6b1062529fe2b321d150edc857642fb24322be3fc2ddc2e6e1ce93c89531fec18208ff33df827b43d1a0bd7203f9a1fe8092487fa1f19186412360b333243501fe2aaa0ae935038d8e4122e58bd0ba2927eacf7f43d522988287c17ae1fa50e719ddcc2e2649071b1c50efe2fda5dbebedfc57b4f57d5dbf8b819eafadb7f14b306358286cee3955bf8bd69c6fc2bea17e30fec82e3440b25cc0b8dfc30047bd248ad04208776c2cea3058b75fc7324a55608e90a7482e9c17ae1628bd5fd1cfc15aa16d505d39f2fae57f15930ace8314cbd2216aabe5fc2f5c399215933f9f902fc2e3a33113b36876ac3f560b330e59852ac2bd6482d0451502fe3b3e79cebf9fd3cfc2a863fad0a5153cfe7f5a2cd30abf8767c87c5473fa347855fc3b3e1555046e9d73c3f0a08450622829142c8a1ed52d37873743c7a723f0e9385c9c3aae17570ffb8227c18be095f0eaf87f9c3f9e094f0b5782b94c756695f23af876dc3d3e159f0ef4940bae47f08cf2a2f87624ce5e615f0f36980fc29ce1f47060b8745c2e8e0b170f8b8239cd2be475f32b79c08ac07f15550b08877a48fbe79df06388231cd2be475f3b3151f7e180214dd0f5a856d4114e08d70617826bcd2be475f046f8737cf9de1fad3c15823443e864aa2bcefc20043992745f236f87444112208670b338559c2ece08270be39ef849f5e6f6f0ad351b7e2aaa14dd052e9a57c8ebe45ef2df79e57c9abe1fff0bdf879bc115e6c7704bf87eb440a25e1d05ec82bf43dfa08b10aad894242d361d9905fd8241cf2c60aad0b2a8295418b9475f84009f90416ea466f2ccf876ac2f6a0b3319b8820ac12561dc11fc85357ed05e795f0fbf943bc91de162ebcafc5374b05e1d92b4afc76d41286599f252f8d34ac2bf0c010aaa85374143216190f0c8571c2b2e0a8f0a7b85b9c15ee1611252b5297e3b560bab1c6982ccc3e66099d0415878ac189a174cba2fc531ce55d545fb7cf9017ce0be63ab0bdb8739c152e579eb82fc231c114e579f0ba35017e18e208d72bcf8239adf3f1ec70f4b98eac296d579f8aaa9a27c3b6a094328cf825dc3cee0b770ebb85adc156e0ac7057297b74f6aa599f063b9bdbc15425cf905865667efc820b750bd58ddc43c19519f8400873242aaa7d1f2f0f9927c3a220b1104488219c2cce1767041385f1c2b4e1f4d057297b74f6aa08b10f15949bc3e660aa105e582c32c93f1cc931d587b2471a634d2b44fc5554fe3e0ae50bb385cdcc7560b76bf8fd387cbc3e7d1f301798eac298e08370b1b85cdc10ae17970f6b8575cbdba63d926e79f7bafa3f08010e649f90416ea1dab0bd582ccc29661d330495831ac15e617cb296b938f42e2208910f165787e2ace153731d55387e1592155504bb879dc16ee1d770b5b82adc158e08772f6e9ed54d83e0aa12337915bad83f716d12059d07ec83e173124d85907e18020ac90e9885cc41152601f0ecc89a24d0dd601f8aaa9458cf01a0a850642876e43e7664490ecd878cc3af656b0adf7c73fc13fe1dff0e97831fc137e542f04375f7bedbde0b2f38775b7be29ba1d93396b9c5b2abdf0c012377853728bdf0c010564855543b020b81064882a443d221e6705b387d9c134e1fc70fa38769c15ca782ea377c28642c321e190547853dc121e0af70e87822c4a0d57cef8ec98777c2fbe0a3f046f826bc39be62cf3c158208cd4e2155aa477c78bce1df5ecf0ae7543bef6aa716d27b782afc3b5e6f6f8458949ba9edf65eb120582ebc3a625e1d3b2085a0c3a0e0b07195889c242d36099b044989cc44a12157b0e6d857646b11656f848b915be2aaa1611063b821dc12ee1e770bdb82ddc3aee16b7055b852dca7b20ae5054d97b74ade9466fbf2082dd4c2395a6faa9790ebcef5e0ba72397549be1592155538b6925b42b6208a90ea882954d0de0b3b322485a6c10467962b437c3004888276410b418560c3e0e4edd042d87764ff314faf85ba98d02ef5f08010e64859c412e252d7064b9a6a439e617750599852ac2ed943afb397936bc3d8e1e972397536beee5e41af28d7926bc2c225eaf04538235c8e5d49af8ee38765c8e5d51af8e888531c8e5d41af8ba38239c8e5d5eaf8600855543bd272af23978219c2cce15670bb38209c995e17c6b957c3004106e16370a9b85cdc10ae17972657d7874f7c2716d3b2085a0c2b061d070f8385a6c10b60c5b061d82cec3ff61f9b220e8fb549db9772f8e938755c8e5d672fa8ec855528e5f08dd0ac985d74a5321dab05ee82ccc2eea172b0a558246c2cda0c53057182db2aa5f0c010564855542f021f810638855c43ae208c70f1b82cdc3e6e14e70fcb8315c172e0ae52617858443bd20b49056d8276c2d36179b0e83822ecec822c5905cc898ba985f0a973b719175aa85f1fad0468822c495c5782f8fd69404ab05f08433f675a0be13fe1d2f3bb18733aa05f58cf31ec580be2aaa1d11046387b1c3a4e) (ReplayFast.packedGroup 6 0xb330b058212c8b49bb618aaa8537489821fbf6cb08245df2c2092f0ea2b8c04b00614c90464b74841676173b31218fb5c2d36099b0e8385e1c2ef6c5610bee878f4182616d3129e9a4b38ac30c015d3085373f2c316154cb0abe83b2c345130aaa6658611ba08517d30a0585d4c29c6115c682eac501e1f330e9e878ac3e998161846e85ebd8582a4c10a64823242ee20bf14a308a03c3cfa097d357285bac1666172b0a5592d43f4c3275905ae6e9862c7a15f52f6987633d4c308dd0ac9a7184501e1d3d7c3082ccc1056091b06268314c3e9a15c30f158bac43e459c618ac99ab942dd60b33048d87c6c18a61d95284c6518611ba153d059e87f14f2da0af8fc30c20042b261db30f39858ac2dd679a50f918570c16ba0c5315c6970f448ea151b3b43948443ba21f3304708302c4e4dafa1bf3f9b8239f43581305ebb66842b26175d0ed587eac10d60b330e5985acc13e6080b04e585cac29560c6b048d857ac1596166d19488314ca70ef9a1053b820042b261511047f9ab65208217af6160a930411920bf16a5085db43eda0a2104e998aebf343753d0ae19ca73b34308010bae876ac175617ab695082ccc3e6614b30500827cc1396172b0a55831ac12361f1b0ff9878ac15e6166d04008732411ba15936a508314c3fe2162904ce831443ee215a9046a875542c92509904a082f74127a14cce950c20042b261dab0599874cc2e5614ab048d85a042cda0c53060485db4a1221fc10f6994b73a94308dd252485db417bae0810f7a6128617aed8a0fc50dab6504421554ec50e6f04f226ce210616983f4a226ae2104f6a82841542497f3fa9682872a42b521053b9dd0c8a6216bf23769600c119214c95b90b8c04125db721860085374125e0b5d0f4eb74841676173b1f6b85a6c13361efb046d877ec2c9a59fd4190876343f9a08a10bfe85d0c5c5983218b3a877c42952414cee90c300418f208790ecc82e643e42308f04206d48665ee4ffd16ba6548610021cc9151cb1884bfe66e090b7587bac3bd60b330f9985acc3e160c6b0b4582dcd3c421d910f2085ac42fa20bd10b3c9aea42c519e2190628b29464e5ae21a9e990f8b9c43ea217a108d9d58c426e3d2523876cc9fea0bb2e310c2b242aaa498736f9878a429524e86f510d0f8c13da0a770a8885554125e16bf0fdf875142f5ae3016e1060886d2da5291059a9c4abb843178d05c6829d42bea1df51716630863bda0b76fa10db824c8262a39138282a85e042f82104f685d73f0435bf3053b6e08611f616fb0b4d8216c15361d070a5d99b03e0435387053b85afc3f7e08ff482092764d5b2dac1050f945042d2a0a770e64b0b042d7e1fbf047fa410493b26ad90b0ab6b0413aa0a1f0f4aac7042c519bc1fe40876242a22cb417da096ffda98292c10b5f87efc11fe904124ec9ab642c2adac1050f82004399296c158e08f6cc16661d3304f98202c3e1616290b3c87a54ad0e51410b408232c3b220c990f9985a2c3ef1b1c18e648564c2d921791576082ccc3ce61f4b3c419450414e6099512a36bb0618e63c253c41826543ae6214928a065b062d2a51410fa582ccc3e363c250b718ad13b5831555312197c449bea08c91b248222519820bd52adf64b072d02e4c16e60b0b07208217af0ed29191c143ddcc18be8a36042f2216b13c788becb1983712d043c87f649159d4c1848bbad042d7de4c1f460b1d0349830adb04ed85a6c2f360a9b0e83822eccd81e8c1846ea41042c2a80c11407859f575020b3305f5a360410c66a6cc060c2374127a0b3d46c0824542f220af9054585a2c16661f33046587bac81025f750f9171d06972aeb41048b7ed066522166b0a598746cf70deb418aaa85d151681cb41da40bcd0316831de92e157cd06159215550a6eab60540825bff482085afc3f7e08ff049785eb4d5b21d4518459c41cb0061771046482fc5428214a9045482c25e28217dd0afa8c23c171a6bcb0b7d926049c25f141971689c2414ea0c7934c085e3342831cc95f20858a4a87a09f2df20c732411bae24105ae876ac17561fab059987ccc396609f30f058592c10e61d732d819338c3da216690bd791104c4863ed7050f8758d8502157d0f6c7890611ba1593395f82e547b6635b30aceaaa04ce7a0b3304d58a03c2f5e080b0f0582e2c2c9614b3049e82cf42a7a44410f348292c3e4662430f68a6a043da60a1f0f6c8bd5320831cef24ec823fb4083d6810e64a5a042eba09ed56c082ac51b02cd810f54a6e0416661e7314f585ac43b8616d116ba95b1c2d7e092f1d0385ebb3703082b048d87c6c784a2fb304268a2942da217d124958b5d4ad8e096d0ee982654d29a494d13c385efb5b0332f733e173607eb028d819ad9ad403eb031cc9046e82aa43c2a1ea968c082ccc1716082b048d82134514a3435059e854f5d2029a8115b887baba3030801046e876cc3ce6084b14f585ac41362167d0ae88a29411c21e4114078746c2a7a5ac2eb40c2d752d0308dd0ed594d0416661e23049eaea061056084d1a1a66a062f8a63030fe26aa0611ba15930b3e8a7ac1666091b0f8d8314c172a5098e140c76942949828190bc990abf9039481055082444ca8af4814640827b4e0798c81a452823fbe903081d50406d20665221ded294c652077a0209ed3915be204e172782cfc40e82053c0208dd7f808d0943b560b330415824ac109a52491407b8206127a5340d040c2595810315030b01921b3fe0315550b5f8245c3f7e87010ba294bb4bbaa609d33609ebb4d52a17af32629a5c4143d87018aaa85afc122e1fbf0ba2831b49a925dd5304e94bb4125e7aed0b0a873bbc60308fb0b7d85a6c10b60a9b2f096f4071a023291063582ccc3b5669a5053b6340611fe990177006d4063992e10105ae8f6cce57e0b3304e1827cc55ca0bd10b1466407bc020a76f480c23741056092b042694924501e093d13b287c8bc2031cc90ed582ccc13e6162905e88b393bc030bed4f00d1b8c2eb9ee01db0085afc122e217906369cc336c031555630085d1439ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84b1cc58be2c63bee155f49888327b3163c8b17458c2c3d516370b9357b722c62f1e1cbf05bb9eeb4f57dd0b18aaabbcc42f1e163f0e5f8225c115e1e6f3d5f877a55661ef31840082375ce6214b50e5a82d7c9f5a5cf90f0679cc62aaacb310ef4aecc4161e9310dd98c283c2b5e0a2f357baacc614065e1ce598c2b9d26220a16f998c23742b260aa30b5185ffc3bdac331a08e82c4b0663bb91060685dfc11fe157f4898ae4c50a620ba70400855543b3ea1310640854dd3262c510c298c5b1c2d2ea130dc98c229c11aea130cc98c569439ca1f65064b8295c39d2081d5c0894b5b226316670b1ba84c63b3ecbd10fb4823a429d21ce9057487d5439aa16d51b1c827cc2be61df30bf982ccc3e6614b30b5987ecc151616eb05398562c1136166b0b8db08c42b5a095d056f82dfd08629ad0e118ec0c538620adf05bfa10c4b1799c318aaaa90c4116a0bdf041f8537c176e08170faf821b5f3a1a43185bfabc450863155504078563c116e0ae739f4823dc3c1e1ce50ba29c91b606308010aaa823743c9afbd1056faaf443fd20819040785a3c2b1e1d01045b82b9ce7d2150f047b858c439ca17450a829105c39edfbd18ac991384407e1e2330108314b57a332913a0972f47dba2b3d0c5e8ff7456902487ed9e8c2c3d87a20adf5a40877b490fdc3d1856f877b5fba34049056fb7746cfe23290cee8c570cebb9edd18f56826b42b5a0bad056f82dfd33a215550b6fa174439ca0a76c2e8c7dfd0221f9d1aaaa87395b3a31745690866746103a0965058787325f622ef9155a8a6b453da216c94fc8b434545a264ab059987d8cdb7d9ed18e64858a56da2a2d104cabad4413a9b6d18ac9a8b4418a6091b0e8d82ccc2966081b0b358738cee399ad184f9877cc2fe60b330a5985acc2dd6081b0b3585c6d5221a2d18e64b83442c0615031948950c418d60a6b0b35879ac16661f330a59872cc39e615cb0e55877cc1156166d6868858a4399215930eae826a4de0a09d532839a1b3a1a31cc90b649e4abc1a31cc979a8827554ea216c90eae992acf256417f0a5982ccc3d56166b050d8246c3e661eeb548869d4776a20b330b55905fc3ab9bb518e64827cc2c52eb5184d48757356a31f4b0a65a3e443995f35184008732411ba15930eaabfe457ca215d304e9876543aba582d040d8306c14361e1b059987ccc296616b30f858272c2e5614ab0b45823ac13d664ab0f79859e42cda1723378282aa418920bc10fb09e91c16da0b430e6e9941b7ca31cc90ac98314c1236151b0e8d85c6c16661f330a5985acc39e6160b054587d2c2dd6174b5af085fcc2f2a17a30b14852a544a21fa30478b8844d9ae6c94d128c23758f226e670b9e872f42e46ce11197b85b7c29ba1d93408882e8c3e2e0bbf0f3f87bbc2a3e1f2f21ec927ad342252ed043d94b85ec21c8518600853743d6a15b5060b8237c185e08d126f98a6143b99ff918e6485b24172a9f91b95f87573df231dab0bd587ead1f230b330a59872cc18d6091b050d857ad5221c7918aaa87d943aca096eddc8c5dfdf122a4915a488767d6722178f0b1fbb443672308dd4248be64414064fad0b818580c2a060a0f0f9f852fc2ebeb99105ee831ac14d6166b059987ccc29661f4b044d8746dad21f991d0c8874fb732316d51b1c827cc3be617f30599852cc2d6616eb040d859ac2e36f690d0c8c76b4161e0801046ea4c44296a1cb5048082c04b5ba422b2e7c7da46141e0b5f548875a46a53215550f56826b42b5a4cfb0491854fc127e1745304e97754a5dafc91336093524d52a4aed0ad7828bc3fde442b0fb77f2462aaa15930eb287fbc18a61f6304ca8774b19231cbf0ed6b424369231f0f0f6f82cfd262215fed248c20041102a890c248c77b4c7e9f891840085c043e020aa7498885d9b51230801064082b5d26221736d848d4eac16bdd0918b1fa0c44397de09184ca87d8c70d1c0918ff682ddb01231d930fa99adac8821df118bb8831233e2314dd04feb4c435e2309f30ef985fcc166614b30b5985bac1036166b0b8d877b55221fb118ed982ecc2f660b330a59872cc18d6091b04f5acc462c36a910e988c7bf4394193118ed690efbc62317a536ec68c4613da53874188deafc8042166b0a59877ccdd7ded11c688874fc3b5a7dbec688c74fc3b5a40210b35852cc3be615ed375f71446181aa1e10f56826b42b5a0bad40887a44693f6ffe0d488c23742b26771d194887c4c18a60b630f6982f742e7a1722c088e98446aa24cad0b838766c2fb6d611048b7384613aa1605047c7d84618024a7f0aaa758462aaa174510bc927eb4c231555048b85d14122216bf690887efb34230b3b0f9d85a6c3b360a9b0eed82d6d0501d2118600b6f8429b9e21184008246c3a366c950599852cc19321cf304598a273582314dd0afa877d42c7a9011182c8741b282308010b40874cc16661db30e799df0370231cf30f7982ccc2d660c6b048d8786c6522682d309b85c4b20230c010a6e859d414ea2308c008c245dffc30c010a6e824459fc2c9e16df0858bb9fc3fbe10f1763f86ce9221790eed85f6c2d361d9b059d8566c2e0e66c0fdf0cb22c61163b32edf0d8274a5da5dd559f0821e42cea0a7516146cf86180214dd304e94bb4bbaa0c794ef0856342bea1df51c7a677862aaa1cfb3fca8766c2bd20b5b2d256d7862cd60a1b19489a0b3cbc308010e64859ac12d614b30b59877cc1566446b0b406a78616b6642ae4f0cb22c61162d432193821c43e6220b2f0f0cdac42e49a1e1b7bfa480509421e4d67d0827b5adc27b0cf770c5374888232db059d822ec3f7a62bceb70c55543b12151122988284df1426ad905eba410576c21d4304a1824bc3a8ae3012c0185324119217716e9082cec2e761f3b045d8c5c4c4863ed70b4d8266c3b36179b048b8287c15361d070bc38591c2ef61d7b0623876946c924f350bd1a43843f7e4b952c898829c60cd90e186008555429ba15930ec9b15842fba1fbd0609876342da61fd30efa8314c3e6a0841048d828541882) (ReplayFast.packedGroup 6 0xfcc9059985bd43ad61cfcfae4c23643d8638592cbd657263e620b31138c69727861216950bac829e48dd5b9c98eae992ac296672bf050d9bb73939315550f1a829dc1002155505b2875242a9216df0b5f94bb44f02155b0ead85a6c13360a5b59648206c2c360b330e59874cc2e16dac9062082d442cea62d2ed64c3004108215c10598877d5f9920b592c1e6cb262e26d2c98e718287b259393110e9f78b262aaa1d930e698234c3e69fcc984008206c2c360b330e59874cc2e163468c664c53743bb60bdb0bed85a6c13361d9b062d878ec3a76167b0bdd85c1c138209192fa9a7d243cb2163d053e8a7a4c9c2a0c98a8585c2c16661cb306358246d66219f498a6e8564c54b214c50bee854e42d4a1d633a5e85c4bce9387492343b1d26148a08cec3a4c7ab4135a1dad05d68233c148a1f030f32bbe4556a29ad105bf85f5c2dbe8349048b70d262a127a06c1a4c5afc2aaa14dd6b24874d43bd215e90f74885e43f6e1d77063b9fe543bb60bdb29aa94bb42d36099b1c838556c2bf617fb7f249c5c414ea16750b1e9d23415fa0b310e5685b341761fe498600853742bea1df51a94821044e321ebd165c87cb41761d6498e9f879b5b491e649859987ccc18d6091b0f758306d5221da498fbf85afc122e16df053b820042aaa1fbf7fc4878d4106a0b65047294bb44f020a1f0e778556c39c6169b0b8982fec120e081b0599874cc2e5614ab048d859b4f276092f782483104d3a616810eba8542411d9f0498600a6a2410821e490efa82c259b62da8931267fe262b26bb8913c0a9a2416b60a1f0ecd8738c3db6171304648206c17e20b330b958246c2cda4ad6ddc4c300439921555061a85514168a17af0497b0c24143ee5894d449dbcc111214a90420858a41536159b0aca85a6c3b3609d5061d85f6c2c2a7ced0e77796261592167505a8afa242e12b18938838532415b6169b0eed8741c800e08a8d8c4c564c2ee209f10e77854642c2a09d5364a9cc237d130ac97444b5224119216f10b4d87b6c3bb61d9b045482d6c3e621db0d344d63443e620b31138c92bf4fba1da898e669d01b35130c010aaa85375091208410efa82cc5a912169b0b2d8741d59121e352655a77853e22098d0ade858f3591308c904ed85e6c15f6c70905c6752262aaa155b056d89e043c6a08c8c244c5554153652ed0b4d878d462d1e88986008555429ba1749056d85b6c3db609db0b4d8266c3b36179b054d8741c14b60b5b057d89e04720e1e356384857d43bea163d042082d4496a5c709860085374131a15bd0b3a858f4108209fd05988cc6316137bf30aaa7cc262aaa0b4532f574c26148a16450f7378c262b2625470f2570c26ef565f7ac184c7da439d20ae90f6a8d8e57c1209f30ef985fcc13da095d0599852cc2d6658bd0b75859ac2e363d0755e88c0e4f1fa38230e6198b3c2fae657d4610744262e7217d7770478426175a6bdcd084dabdc87c5c1098ad6b7744d5ee4048df04c5b543daa9ad11b1c7b82706621f850422831142c8a1ed50baa82b55d5e21ead04d6856b43b5ae1f1048b824bc3a7e15550a6e8764de7e2e0090b37876bc175eb4f17488927ec11a29de1304e94bb440d2551b0a9a87754106a1ce51c838556c3ab60b5b04bc85a6c13361d9b0b238751c13760a070afc85fe4fc3a0b990fa19754c2c79e009c1f8855543efef8715a78ba44493f64dd30eea87efc29ba0a5d04588bea42ab60b5b0b4d8766c15361d070f9d8281dcbe2151d0ea88f684171a1e7531887cfc629ba1d9304218310c148615bf173c829fb07e31f7f0aaaad3c49ba6e91124fd87755ebe208b10fdf7d7c63f62155b0b4d8741d33e1e5f1860085374108279630eec87f0c9c8217b8ccf8c53742d7e1fbf04fa856342cea0a753cb187f0c2c79e1f18600853743b261eb50ada8305c185e09af0e6f8237c2ebe08b10468b21441762155b0ead85a6c13361ddb0efd885e4179a14d33e777abc7e662c2f1045a8229c11ae080f0b8f8577c3c7ea2f18ef6aa2c385e395b14a7882fb5d9e2720d5678925c3d9e31ded0f376b3c71842f4f11462be1c3e9e31ded0fff6d3c62aaa09352193653c62aaa8bb10bc7858fc2abe17370aff85d9c17fe1fff044b822bc3cdef87105bbb55c43eca1d6504f7b7dc43a3d80f1d3b885d74f33a7830efb8db764141234250ed585eac166614b30e99827cc10160af36eb869dc610021cc90bae876ac175617ab059987ccc29661d3304f98202c3fe60af36eb885fc417120bc10b14a504418a26246eeb8c200439920c490b20823c42d0216290ee0879a3aae356c7219385d743b5617ab0599852cc3a66172b0a5582bcc2cdae1712a56a49c42bb20a493cce8747bc2e30801222082cec2d360a9b0b2d829ed34e2ee71db3885a0472f21fc1060485db36ce3080106008310410821dd90e988728417e2659d0b208312334e315550eba85db416da0bf105048758cb63a1d1ec938c2004180235512a568741c3e0e1dd90adc85a6c10b62181062d87e6cd22608410546831043aa2168104e082f05be21f8718aaa873943bd2ddb12b63a81c46aa254ad0f4687c1c2b72085b10c09f05b40e37349222082cec2e76169b04cd82a6c2cb615bb052d9a44c191a1f0d73d8876645921e7b18600821043bb21d310e508e3c42b623f17131882c242d0a2916c5d8c2b7d07621f0f1988876ac16660c6b19489abdb07630ba705eb8767dd161ddb198b88eb4488822fd1181f736c6159208d110348556cc7221d5acad8c5555f122a4915a48b8ac439ca1f650eb2acac5f162aab16458b2cc5fd621fb70507852fc145e1f6f5c089c2e4de6dfeb18400823742b2693110b8185fa43fd20c19045b827ddc1220c53048d8546c2e360b330f9985acc10961e4b0bf99cf7355638ab16048872fb156317ed040e87edb6563163f05af85fb54961e2b1c248a92c5b962085f0b2fb42c50961dcb1e65882ffc3ffed0b16458732c7a962e4b10ac7ad2c7262214beea58c5a3d26221f3ef258fbcc50961a4b185af93eb4a755)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17aeec2cd72ac122a64aaf42cc76243c3a60c17bd482324299243d505f885dc4cc62ab990fab82c7c102e14df05b782fbdccd28b09041787abc2c2a15190b4a85d643972150b058582ccc296609f30a658d8e413a9ab99848b820043992155573348767c6c42154546cc879c4c70e1e57042b8295c2c2a16950bacb878498558d99e74cb66641666859905e78573c2d2a17591e2661667c3320a1f3bd585ebbb333150b0fa587dac2dd6c19970cc8585413aa0a1f0b4a85ebbc333096f2fbd852bb83331dcf05e78573c2eb21cb90f8c8d4e416861722e74cc7d546c7209f30ef982fcc166614b30e598542c1516084b045985e2c1916ca994a4c824bb9533096f34f5852bbe533ba690eae8e56471b192998600855543c3a1de96a34a51a49a1a5873388387d4411f608c90b78876c42d361d213120652662c2a7d6af24cc55542e720ae505c1875fdfc321e4d0abf82004399215550ac9b94659e321f850ba282515b43217110f88820a412ce1747041382ba504324506e78cf546415620c6d4d08907751fc2087905aca6c643b3e9a190422831142b9d9b198400873242e021f010b8887c4411220967748c85f1c104e0c450ee182c141316158b0ec582ccc3e6616b30b75829ac16563ab2ea8cc2e9df5d2da18f28cc7ab4135a0bad508cba46512321f850622a0043d23315550ba3b67442b4d89198ecfa4465d2d2d9d10aaa644662a1e14df6288684662aaa17176ce8859fbfc3315557c0c87e142e8a1d4504a2bb065ac3215ad05d68585bac33ba19057485c5c15ce08170ba385f9d43c1ba19f50cb68663b3e9a198bbfa2063d43308010e648564c162217110f88820a412ce1747041385ac504331e7305998262c12369c1994598314bd8331cc90ac982c743e3a1ebf0a8b854bc2b5a0ae90ea182144741a3310fc0cfdba43d5ae0190bbf82e9c2afe1d9f440cc2b7c161ea1e0d80cc731c2cee15b76b3478066108a0c450b2287b5415aa56c7048b885e42efe157f0ecf82e9c161eabe93cc4910d414ee0c0104648fd2410f2dd210f908573c17b22774d5f4f67a415be092f040082fb417ae17af1a12911043b5617ab059d8fb5c166614b30b4d8758c3a66172b0a5582bcc1536165b0b369424416da0c090ebaad9c42d01d9e98400827b43e1a092f056f82f5c2f5e34252220876ac2f560b3b0599852cc2d361d330b95852ac15e60a9b0b2d859b5dce1f6e98ecfbdda42afec0e90bbfa63a551d2bae97d74c5914122dbae9f174ae3a555d2eae9856fa878355d308010e6485c441122174722839e3c4cb81e2e98400823742b260a810b6385a5c15ba1edd0a879d6543b5617ab0fd582ccc29661cb3048d85dac2bd60c53064198e3371d314df0ad3a878331d309ad0ad682afb51d3f969042283114ad8e092f0bd79c5b4888239b17334703a63ed21ce9057487b5592d2cf690abb882142e2dcf69eb3488215d2d1f7698616855fd2ed1d7698f989d2332ed3177f5eb4827b5f2d20845062285914ad8e091710bc9d6743d5e08270e7b876bc10ae15cf0ad69c5b43f6216d105988bf4b7ad3e5697cb482114188a56c710bc9d674b7e215cf58b4b8c04a00de569fcb482114188a16455cb47e5a6174ef668dcb4c579ddcd2b82128037a5a6102e0ae76288725a6c19217471b828731b62d30845062285914ad8eee6910bc9d6742b9e716d13848cd05ccd1ee6984f38579dc602eee10bc67d9a6161e0adf6288759a6176e08b76288799a642f26dcad334c75fd0cd1c669c98885cfb0cd3d1090abfba9a374d31ce97f548d9643ab9ea698ecfb29a354d352fb05ee729a788d208fec534c31ac2cd6096b0599852cc2d661e730ef982acca5e1fc69a2e69284c5b09dc6985f682ddb38d315550aa2822c4f056551b0aad879e4a699d469ae69a51a6171a2c215608691a6f7567812e234c5dfc15beb868fc34c2cc48719b8698400823753f5217e90ff485ddc148a1f030f329681c2a16170b0599872cc2c361ded0b8985d8c78499fa985d3b5ea3df531ec3046c82c139f530b190aa1853e3ef531555047290e63af530bd745d465ea611ba09eb0a5982c2c14361eb90b5c87c4c2e261cbd047e9694397531ce9062462ea70612dea9040e825958e92468777c8856b53552b9c94ad48233bbb531cf3057987bcc166614b30b59831ac123609eb40d4656a61002fea90a59827ac3a36d1a974d4afaa4408a4124f4d4c74cc15660b330b598206c12d6a910e8d4c73cc3de60b330b59831ad03531e1b54887faa611666cacdf54c568472f1dea98ef6b0425ce92b6a9698491a1ded530bad048b6daa6156217d74964830350d521e65046761aa62aaa9aa97554877a414ed9aa98f818233bd553c749234387ab4135a1fbf05bfbbe4556a2c9290467b272414ee0a1d0b6f87dfc2d7e08010e6482b242aaab9c90b64852a51a52092f046882d15e61249eb32469546ca6aa52ed0aad82d6c1152169b0ecd87cc42cb6163b0add8591c3db6cb29050fb4b242e26081b0b0d82ccc39660c730f858262c2e5614ab063585c2d4b92166d0bd782954f336fcc961a485ae396530c010aaa821542e1265e5404882d243f3a08950fa185fe4100a0979056082104478a0c390e50634a62af209156614827542f5e0a950ecab0c24143eb2297894876c41322c3c9058c8ede392530a8b732485a2be2530c010564853743b26155b0ead82d6c2d36099b0ecd82a6c3bb6163b0e838591c11b61edb045485c2501220b490529ac6241082dac911e2960f43be21f130f1c82b142c7a1e3d37336c8a615921f310598a57241152748d0eed831042ceab1890b4da33242ab62780e614c2b242aaa154517d4822c53bc2551b29aa8556c3ab6175b0f3c85a6c1336179b0eed858ec2a7615bb05dd829ec2f0e1647052d82dedaf92b9c96964852a42e267eeb045482d6414aafcc90ae099fabaf930c010aaa853743b261f9510a082614170a1e8105a8859d4147208231f34858f43ea64b537164856342e5a3fb8e1e4d50c411b21ec3047185c4c1036) (ReplayFast.packedGroup 6 0x95050e63bc814144d95059b1cb1fe4758a9a053f06614162c2a151974829e625a20a0a76f482c200439920b110f8887de3e20b0a8b540285a2ba20b15555e02ae814140638d90635859ac3cd60b330a59872cc3e961d1b0fc59e4ec118a4c2b274885dc42f466f810a6485cd4c0b1ba059d6294835340b2d8563107a81610021cc90538879c4cf0df205a4ec9bad45e421d070b8385a6c3b360adb0bed96763780b08010e6487da439aa36390538879c498560a572bac9bad45e421d070b8385a6c3b360adb0beda57e3300b084b0625aa01616661f3306358246c3dd62778e802c77cca57a2a38f002c5b542cca0ba50432bf7e5b7f28ff94bfc857bc2b6e64e30ab763fe6c1921cc70f13916d4144d97f9e5fc82ac490f6c7f98501829dc3c3a49d90e7776fe6192e0a570f2b9dd248b69cbf9c9fc8280c71b208b915fcaa0e327f33ac522e68b61439ce1e1d63107f7e6176e0b6f327182fbb3bf30ab110bca67e52bf2487b05db82dbc3c3af7a8cafcc325c14ae77497bd4717e63d5a09ad0ad682eb4174eaaf8ccfcd8324398ef7a90513727e62b26c1f90535859ac3e6614b30ac58746d3831c1f98ac98e3652df21d550ecaadbe42a860c532a188546c5452efa8db7cc73e47d62f258cb7cc2375eb920bdd67d482a2c2d160b330f998246c3dd6da58d57cfdd643b3ea2f8c57cc7d2c29960b330a59831ac71b2fea8d17cf11e531f1c2f98aaa8791539f215d527ad9c00b39f30c010564855543b261f350f8a82254504a08a923a087d4c3d021cb13e6d7e3e62f1a0b8d053aab04331f3ab79048b855542d7e17af0fdf824bc2a8a53554ef0822c411a259f5217682ec4aa36648d0aad8756c2eb6169b04cd85e6c29b6163b05fd8241c2c8e1d47049d877ec2a8e0b7b1b24aa9e356f30c05048b87efc2d7e092f0564855543b260b45046894d54a5da9de122769546c40a2648d04bc8556c3ab6175b0b4d8266c2f3614db0b1d879ec17f609070b238751c127609bb0efd82dec6c92ce790aea87c54112a1d15045487d4cfab61f310fce85da415125cdb2398739e618020ac90aaa8764c3e6a700328bd9fa6c3c524e7b062c8255410820c330519be1a354f315550ec9af1e42baa16550fca945ec3ea67d5b0ece8798c3e860ad2de3cc2b242aaa1d930f9a87c54112a1d15045487d4cfab61f9d04118778c2c65c4798abca20e54672e8b90b3282f5c10021555046e853743b26091741dc85fa43fd208190e808783c2a1e1cf7045885514a6aa9de16bdc82a55a172ddb9102875ee7a772669d0e5c8748ddeb20b330639827cc10161e3179dc8275411f2368904657cee63992091570dc74ee6161614b30a6582754122a89b8c1dcc5afc3f7e0adf50dc776e738d25bbb0aad8756c2eb608230fe185a6c1336179b0b1e8591c42821dfb05bd829d43ea60b510ac6b8b242e5a0bccc4dcc73242ce61df30505878c5c37338b30b14686e76d72aeb91c6c931ac13aa14cb0a5982fb5fd51aeb9863582ccc3e96d4d904ea6dae639920a950eaaaf2e43a4638d90635859ac12d60b330a5985acc3f661cf305458222c156616791022823e439f21d190f28872a446f1bcb98aaa85ebc2a8a08b129aaa7785a1720bed2dddbfaa42966088b0f45826ac2f5609eb0b3cb1ce564b21ceef45cc245c2aaad739476c831dd4e720baee85cc555429ba21790f748776c17b61fdb0b4d8266c2f36155b0edd85aec17621e793acd89c63ae731555043b876bd4e731545104271ce629ba8b094e348556c3ab61cc30fe185a6c133617230b1e88504190e1e43053ab276346731f690a74873a43eaa1cd50b6aad4e5aa721e0f05738543d253208b6da9ce876411cdd53984008564c6c7209f30af9877cc17e617f3059987ccc29661cb30b5987ecc2a160a8b04258226c1166178b064585c6c2cf20c535b1c85464f7021f790e918794412027d6adb1cea0e58c72fa39043b908b411ddc639863b908b429ddfa398aaaa4a643d6e16b74584855141162155b05ad85d6caa36692b0b4d8766c2f361e790add85e1c2c8e084705bd8d9242aaa14dd0ec985b4c3ea61e630b8a8324c3e6a1d630fca8774c18261cc30ffe8761350731ce721168779b1073e4d978ec8245d07b21ce90b3282b7d77b20bd72635aff6611ba09d513d487d2c119614cb0e658236416661f330a59872cc18d6168b0585857ad54d1bbd98eaab6f663b2a159306298246c3a360b330a598542c151616eb0b3594beddbb2f258c1ecc5afd1db21fbedeecc5554166a173510287b7662b260b550aca8765418a65431048d8546c11b20b330f998542c14e6158b0e5c85ae416f25bcb77d47276612c61e59063e7c76612060b03616c8245dfdb2a1d98aeb87b5d25320c96ff6cc5afd9db236390ef9852cc2cd65e30e76cfdb651db39299053b7db662aaa08dd0a6f831dc17ba1e1d24ec877a418d61e6b2c39853bc16661cb30a64821942c2a15193bd58212c3f16177119c970b6639d21665056f8237417ba0c6b0b3582ccc29661f4b0e8dad165a9b3091505f69e4abc9b30801046e85fa43fd208190e808783c15ce150f6aaca4a64116e16653aaa99a743a46092377ac82ccc18e6098b0e8282c142b2a1630f7acc7ecc151608f9048a9dbb3eeb308010aaa8237414062f210e8385c1c3e0e169b0ecd8216c2ab60adb0bed87e6df2b217e90ff4820643bee1e0f05738543ca6aa21790aa2873ddaab21cb93aaa82e94116e09f70f0e90f53aab315930a8582ccc1316091b4ee88314bf2b31cc90aaa8564dd0b20adf5d2c827942bca0be50aab857242d3e17e704cf856dca6aae6690e74859942a8a17cf268089ea4155e1f4b0a6582364166614b31da4874cc16161d1913b76e96617aeaa58ed2cc23742b26f5c9287d6a96614ee1ce90b32b0963e4b354fb0b916c9662c2a15193dc087de486121d5ce12cc245c42f2e66905f6bfaa4296614cb0e8d824bdc8b2f459ea2cad16728b209d4ea2cc2454e9559459b9848564bc8b38459055fa2c243b5d84598aaa990ac2a8a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b0bcd8216c2c8e09db0623852ec6c9214c904c98b1642ee217a33d8a6ad962dbe1d7f0fbf82dfd1389b3658fc38211c2d361d9b054d8776d53c18365c76282f1c3d9e1d4f056782e5c399eadc4e6b2fd59517a21d5efab2ee5951d8aa5650b53bc595dcc9a565d334bc5942dae175f65526e5968d0e1f670fff87cdc17fe1dff0f1fa0f13e2cb15116f32af9955d8a1fff0f9b82ffc3bfe1e3f44e26f9962f6eb2a4ef32c7d9d5d8a0ac6f732e99a517a21f66e732c300429ba1f85042283114148a16450baa8535415aaf465050c858643c3215c70acb87fdc151e16e7057b87ddc29ee8c655e328ebdc2c22a1a50a5b6f1962aaa17b90edc8280c15caa3450fc763196e4ae1554fa32fb295834a16df52326519618da42550ac669196159215550ec985e9d8f4a17e5060a85d5c18be095f04a787f9c3b6e1fcf0b57a8694153effa50572afe93ff4bdfa55fd2e8bc43abddfa586008284c17062a6722ee911043a620b3b0b4d82a6c10821d99106471e974cd20a136652aca95434a8ba50aaaaca9415caf3a4c5d2c5b5d9549f3a585c187dfc3afe17d70a6e8764dc9320c430b2182c5c165e0c6f180a8e02c123e21797188b16942b7e0c6d1034a6844c3c5c5a584008d0943b5617ab0599852cc3a660b8b0b2582bcc8f8216410b4095b5d01e21f44d0d2deeb5e549c1a58550a8a956d4a96a505e387d1c158e0911296e85a9c2a46f2a4db52c753dfb8a320ccb52f3295cd4bb2a5296e8548de54a3f756552824443a2e0b170f8ba8f13954b1f3f0a5fba493e54b0c0d3d5f6ca963aee0a9704bb879dd1389a2a584a787f9c3b6e0911296e82a7c2a467abef652c7625fb8ad4a4e652c7b3c159e0b970e67a0f13a94b0c010aaa94665d14a0b8105b385a9c178e1f470ef49219bd14b15555892b5c942dca8f256f92a0295b24a1ecf0a5f82e0d378980a58eef8753d9e4a175eef92c2b243e520b970b6bb3c9617069224c792c5d5c113e095f739275c974cd2a3450eaf79c9618020ac90aaa853743b261623050985b95b24a17e5060a8317c12a60a9f04a787f9c3f9e16af0f0e82e0c3bd246a322208a99c8bbaa4c10a6482cec2e761d310b4d8266c59ee0a9b04c385f74108208c3185c76497524a1f3f7492c5cfd4789a9258ebfa4895478a0b8305676c4961406e1250ebfa4893c24b0c010564855543b2617e5060a85d5c113e0c5f04af82a7c129e1fe70fe785abc39ca1de95260911041676169b6ee882a6c3abe2a670f0e874c4299208410a6082b0451ed922586008555429baa669050985b95378aafc50f5a826d42fbe0c3d0ea78305c2ebe70c93ae0876343bd21e6d0a92823ec15f616fb0b4d85e6c10b617870b238276c188e14bb1b248232410f21e9305f882d643ac60c130a5285b4dc611afc5860082b242aaadbc50ab8875c43c6e0b970a7385b5c3bd21e1d2c0182d23b78b0b7f51e266f1629ba1d93051e8768c166e1ecf0a5f87874732d93c586068220cf57da3c5c4e282b7d078bddc57ee2c3034a0f27abeeee2f1d255b8a0a1323436b717338acdc5e2e2874fdeb8b155576228569429ca16e50bb2a95138b8b0aa104679173412060b033bf8667170cd209cf0550b5c148b9989c58b9ca9b15ed8a8669056fa3b1517a28c9150f0824442a2215a52fcab842416edaec584b2b0204f2258ec58606a0c43ed8b15550572b9b14181aeae8f362c2b7dda21a6c58aaa87e14108a0c450b2282b55368a0a130572bd315598aa2c55c62b4b16145e15af7e628285b458b0817041787abdf98b7b552f6eb7316e2da6f6f6662bb513598b0c0d724c733161592741f0aaa7d316154284c527dc8205ca5ba09110a91ac243098bd8c50606ae316a0f2473eec62ce5d4814a15550517856bc142e53d93daa97b7415361e9b0acd82e6c3f36169b04cd8766c2f36085b059d87aec2af6167b0f2387eec3e0e36493b2090074298ae3113c18af5143fdd9b45c33482a85268ad345044b858441222c8b0e9a2f0d1546899345d95882444102da345e084a8423868b17030a9194b7472e9bd4585f887e548fe19d45a7008c0a3da8b1623052e87ec42b62240b0ea8829b441ee686ef2a2f9264141da545853b873242b26b145672282c743f4e1fd70f6f82bfc299e0a45794c6c5162a4e1557058f8297c3c9e0a45457c93403fc8b0c6b0b3582ccc29661f4b0e8d9e4eb9c8b0adf0467829142efe0bd705d3a91a4135a431b4322c240c71b20c6b0535879ac12d60b330f99872cc2d661cf30ae5872ac11560ab35f5487bd42cda20452515b97842c91ec458abfad114119dcc45cef094bb4a6aa690cda22c29142efe9445e2fca1c14161ebf850e7482ba43b3e538705d382b7d608a0bd71b1c9caf4d40db045e022995f42f2e08e7235187b5b808b0ab70e739848c10edbf85c6428767c17ae0ba7056fb8c15150a59313cc4aaa15350a0a777902bee141406bb84fdc2fce15770b45cd16c2874cc11660b330a5987d2cfdc5f385840083004399209031c6c8efac18d60a6b0b35825ac2d7e0b330f99852cc2d661e730fa585aac15d61df30559826c43d620991049787efce9e217ad0b14be3e42b2208fb0a7d873ec15f616fb0b4085a6c13361d9b0bcd8216c2b8209d1054d8776c39761647051d824ec137615470ebd8276c108217af30608d9245ad2c2f8cd42ff1a514d238d8d542cb7eca2266cfac542c29dc3c3acc851c6c831ac16661dab5e4285afcf6fa0916de42c793482020917049793a343f7dcc85a43d8245b190b166505d282195fbf28ff96dfcbe2142b6ec7050ab77e217de0a0a0317908741c2e0e1f070b4d8766c10b60adb0bed87e6d3bf2bf057b82827b4929a0a76df82c779c39ce64e305f37bc172e0af705541cb5c1490f5f705eb82bf1a497c5d705a94c8e3632e0b09ed053bbc81439ddc7058f0ebc8130e0b0b0f7002a8c1439d2b3050a938555c163e4d011d6c93cf3660b0bd705d382b7dc60b67ab3c8968c163b3e0adf6802a6015e20acd05064b9dd25e40aea04e682e1414f312) (ReplayFast.packedGroup 6 0x83f51e268ad616feccb5045a8529c3eae14d704ef820fd138a154ee65ac2dfdd16a164567328239c18e214c7046b854dc3b2e0ad75c5ac24454cd20a1356627a2d62dbed7350bd3820043992155505bfadcd5ee6a0c710538859c4106e1537064ba87842b4a0ae565d4b76a42e6df7358bebaad936e6b1d97665275cd62d4e0ad745d279cd6181aab34d39ac73a43daa1cc70bdb822dc2b6e16770a5ba1253566bf335719a72cd615be0b0f49e27ccd63e1e1edf225ca71542cede3358ecfbf4d415be0b0f41887f4d63fda08b705db856ddda21ed35fc6a830343b5ae935409a82fa43d8e1e970bfb8303c191e1d8f0fbbb39942c221fed0a5b7a4d63dca1d270eab82fdc3e3e1f9f0f2f8253d9cca16110ff6876db026bdcd50b7085f842c22f235471a830fc3dfebc34c71afe8d4116a08a7046b8203c2e3e15df0bdb87fb56d49fa35de1a8747410ce0837044785e7c13be94350f3b7c8d63a2214c704e382c9c294e0c670eb382b1c3fdace64de1af9755c86a0c7104638265c16ae14d7061b874dc152e94358ff6a5a93c86b0c01042082a6c2b361f9b0b4d8766c10b6155b059d87aec2af617db0f2387c1c42f2a9d504f6a9b5411ba159367ea827742d461ea304b3bcb539fab1cc90aaa8564c16fec1d5050982b94ec8236497eea877943bee0b1f055785f3de54a401d20108740c2ade0c6b05998582c10960beb043198ab3fbab080156ea85c043e0252ab79526b75610020b7f0587a2714190252d72d02bca93cbab1ca30ab3854dc2b1e165f041f85bfc3aee1fed73526a75611ba1593576aaaac5ddaac1d5055185a8d866217fee0eac2dfdf122a4915258be2c4161e89c4f76ac2bfd6921aed58aaa82dfc15ca764118148758c2bdabad5536ac7c3c3dbe0aff225cbca9375ab1d9f05d3823742b2682d504ee87a8de5ab09370abb829bc2e5e43ab2aa098f642cfd82d585bf82c3c17aea6c4ee6ac2dfc3a9e154f0bbb87b3c3b2e1dc70a6782f1c2d9e0b970e678793c2bda83c4fc6ad5eb4a5c61d4f0aa785ddc3eee094f0ecb8771c299e0b4f06278213c178e0b970e678793cf28a71812de082a6c2b36169b0ecd8556c2fb6217905f6a5a94135a15ad0fa798f642e9dbb558b6fa0d5418e2083779aaa255412c2d554f9aac55542e721e610ab08325c15ae16e5762260d576aaa17390f30855842fae1d7f0aaa874fdd88a16e5053b6d55772aa8954eaaac732572aa0c710be4820dc126eb455064b6e556fbaa0ab30b59825ad92a9a955ac018c9bb92ab177f5e2a6255742aabe550e9b830fc117eacc50b676855618e208d7056bab3143b2dbe558b6f85f5c3b3e15555b2a82b95c932173f41f26d9562aaa1ccf665282d3dd88a16e51d136195639921fd7061b8577c29fe16ff0ee482f2466221dab0599874cc13e67dd516c28c585c93214cefe2ac55fdd8a9bc55a010857b5e5499c558ff6bca93d8ab0ba70bbf82c3d18ab1d9f05eba515368ab155561f28765b28ab8d95056fade542e1ee854c22ac555415ca1ce50fc782074296de8558aaab415415ca1ce566b282fb51841d055ffcab359580aa1ded04e7701568b9a1f03047f7fe562aaa16e5053b873248c2616290ef98233def2b14b3365e6de562f4e9b9504f685c3c2dbe0b9f0fbf875fc16fe17d751e266e563efe0b9f0b8785b7c3afedd950b9c9fbb48b9a0a030f8182dfc3a7e17d74eca823fbbb2b17d776ca67656d64aec44f6cac2dfd07ca08cee6cae0f94139d8d958e6485b2415be17a70fbf85c3c2dbe0b9f70ca827b59aca203d050982ccc18d6571d41b2a3b15174a1e1d5b4aaca93c32bae95554abd5943bda15554f4a87395b8d19e958ef6a7254139dae95c74a914c5eac98e95850985f5dad29b695a3718d093ad2b1d7f05bfb1a55b92a1d3ee34ac3035352a173922e6baa5568899a95e2888233bd52b0a033d126aa562aaa0adf05bf85c3c2fae16df0bd387dfc3afe0b9f4e4a8233c15ca83e4ee4ad02e4eaf99c95ab8ea6a14a87a0c6ae64ae52542c7ea6690bf68544416bd94958509857b416be15115662612563ed208e90a74873a415d21f550b6a82b7de1298895ddf282d7be12b0ac90aaa8764dd7ca1739698aa44543fca0c150eab87f9c6c7209f30ef985fcda00a0b330a5985acc3f9e16eb0b3585c6c168a38d914929a81c704678fd0acf87a7c398616af04589d533a62b0ac90aaa8764c113a169d041b8745c6c7209f30ef985fcda00a0b330a5985acc3a5e16eb0b3585c6c168a38d914929a81c294678fd063f826fc3c86086f0fd6823442f9a4cb131ec64457f42a0b670a9b82cdc3aee363904f9877cc166614b30a8585bac1166166b1c6c9a81c294646bd05509e2c53fcaa668fd0ac30041592155577f28d8e413e61df30bf9b4014166614b30b598542c2dd608b30b3585c6c71b2292535038e08c294678fd0e618790c8d7a0aa13c5882dfd802a0c91054885a442d4e1f4706138769c3f8e1e4517d48556c3ab6169b04cd856ec13763114e00ae99a4ed9e9fe50fdb9e62580899fe5b7a0995f3dfcb0c710a63858dc192e08e773f2a99a43c22a890f3f2c5554142616e56df28303577cb1e115a2276f9615ae9be58af6a4f13d7cb15557ef2831c4298e1d57041b858dc2a6e1d97064bb0f9639ca83e5e288bb443fbcb363904f9857cc3be617f3059987ccc296616b30b758226c2cd6171b05cfa479414ce0a370e7f827fc3cee1d170e67858454cd20a135662a03942e7d91e58aaaa039551ca51996b72a99a416ce16a70fb382f1c3e8e32910ba29e3f454724866eb72c300415921555050985b9525ca9ce50ab8875c43c6e0b970a7385b5c16920b830ba287874886992e585b387b3c297e0b830f0e9b264fa26c8013503673962f4ef8e50f269a81d90020a0376888787509ca0acf058bb658414fd84e5ff0cbb113f1cb0b7f4c7287875462198e5b2beab315da21a8e58aaa82b1c152e1d7704bb872dc3f6e7a45580c82b954cd180e58af6a3b13fecb175f386482e0c808e4559047d82bec2df6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89cd858e87f5c2cee0bed794c64737729a854d0fbf82dfd98ea0aa10ff096f043dc20a9b0f4d8566c3f36169b04cd8766c10b6155b0f1d87aec2af608870e9d876ec150e1e470f838d9245e42934d04f6822342d1a90cd5e2682dfc3cf20a7705eba1915fd5214b3044587a2c299609ab0bd58746c125e15550ec982dfde8b21679592c873bc2f5e2c6344666a3363eb208d914f4623363f2a1f3505c285c54bc3590cd85bfb5d343cf20a7705eba1915fd5214b304978287db0b2155505bf85ebc58c6b34ceba6c555429ba1d9305bf823449bda1d1532ec98f643e6a50f10b1e824e418661fd306016cd36c3daabf523f564d3616fe6eb54ea282f5c9bda7b0d3592ab534136e70bb0f5b6b537fd5214b3044587a2c135617ab52a6b91d439dda54d85e7932ec3b9d854d8adb82fb56289b94d8aaa853942ecace4d0aab8597c9a0215b70af7855bd628a1f4b0a65827b4166614b371fa831ac16160aa11c6c924339c9b1f7f05bf82f5c88b638d96326827b5f49af5c4e326c2dfdc7eafa4d8ff096f043dc20a9b0b4d8556c3c761ebb26f68287c125efe450e77789362aaa0b450aa285f1d93f20826de26c23449c624e7b6bb47b1362aaa09350af487ba598ea1fe1270d751362efef84d059f87edc193e0a0f5c267e1363b5ae734dc26e5fd59369d84d8aaa876243bd216e50bbf82e9c29ba1d9342c6a96343c221e1d73fa8568c3b4615370ac78597c107e513365faa5e3414060b8343c687b3b2f1b0c01500682e342cea4fe0c3c6c555416fe838d0aad82d6c2d361d9b0eed87b6c108e43d521cc82a4c2a3e1eef059a9c9eb071bf3095eeca2c243e5e0a930b3787e1c148ec3090b4d8216c2a3e1ddb0aed90f534b1b0b0f0ecfb9b130b1b1cc90ac982c743fae1f0f0f6f85bfdcfea0b3f0ed682d74d16214cf0b08bded3431b1f690474853a439d21cd50abfbba333d1bae8d776a7ba363b3ece8cd746c78454cd1ce8d8aaa823742b260b7f7986827b5f11a09dd0aee8728c154616a304d18259c126e15771ab0827cc3be60b330a598212c103608b3058985ffc80821e1d045f876b4ddda16cf209c85d14c13a76412976a684418f24aed048c857142dddf88d8400ab0341426b08d0b8087c04c1920aa70ed6a3b13611b155505bfb2c342dca1e1d4b86b5fd4b07216970ac78283c2eee1dad0ba298274ec824d49244c823db2e1b08010e6482374cfb2eb0d0bf487fa42d2e55eb0e5c7ac37092a1dad37a072c374e6a1dad3cc47cc37c61aac0d050982e9d6c19e30d846e8564c13ba15dd0e5182a8c2d4609a304b3824dc2aee356104f9877cc166614b30a858212c3b96081b0459b24342ffea6690e8987c0c8271c90d8aaa8284c2dcae7f5045f876b5021a67d90af69a7db021b155505bf85b3c82721745304e9600cec8214c92bac9d8436c1b08010e648555411baa20d0bf487fa42d2e158f045b858a42dca09f373fa82ccc3f66150b0545a9fd4cfb21cb8d106e12543b5a1d3f053b855543c2216e57606c7dfd98e9ac0d8e64a99a41542c80d0f0885845f122a4910b14827cc1666150b334ea12543b5a095d5cc8872fb901ba735045b8731c16ee0c9705dbb803612babe08d006c555429ba1d930b7287845cfea178d0ad18768d97e9cff5ceda9e51551ca6c99663a75fd7092a97f58ed6b76d3cfeb1e11663a69fd62aaa0b7f0ac79cfa42eee5839047b85d14b5c5abf5852a89c6397eb1555057da77842f360b35062382a4bc7eb155505bfa51143c6acc44fefac5b7c3efeadf55334878451841adf58509829dd1beb15550f0885b953f69d5f585d6a315415428874d2fac2dfd7deaa1f5048b82eb42dbe8c55055087dfd06a9c9f585bf82eb42dbe8c5564da82a843aee8354d0fac225d4cd20bad0550a31537deb0a134fd487c0c1542f6a922e673bd61002081d7f54b76a52f52a0c90a5985924149216b90f5c8746c1682162174d485a0355eb0c010aaa853743f0a08450622829142c8a17550a6a82b5541ea0be9050c858643c3215c70acb85fdc151e1f770b7382bdc29ee8c654c7a8583c3b5aab350e729857b31eb15550606824443b7209350e72a1155a36a09ad0ad6957bb41eb17d70ecf82c3c15be17a70aaaa2dd4114e08670ab38771c2e8e08270be3b1dd5f1220ae543ba71dd616feb8b4c3bac2dfc154ef8910ed6b8cd4f6aa5edd0b08b731316ebc3750550bb4d411ce40a5267daa6d4142dc3758aaaa99a414269d7505728233b3aeb14dd0ec9ac5d4147a1da305a9854dc3d9e1f2f4cba852fc3b5ace6564da827b59b6a3996ccbae46d4170609ed6732826b42b5a6de2d8bac30042aaa14dd05bfad1d43d6a09b5046b8777c3a9e0c170617bb1d4181a0b834a328237c2b5ace6564da827b42f6e40472ec0877a411f60afb0b7dbfd942d36179b042d8212c2c8e09db0623852ec166636490464821e42c967f870f497b1d62ebe1dad54da731d616fe0c0d5662bb11368ebd7b50467751d63b5aa3b4ca3ac291588e9e475d43a859e564b1c475fc3ab61d4154df875d83a82b5db0eb1dad4df2661d7a8b2dbd95fec6a1d62c2adbd938b5621d74cd20a1347da6c1d697361d3ee83ac76b42bdacb34f03ac31c4118e09970a6b82e5c2dae0a4525cd67ed6181a0b7f0beb875fdd8898fb585bfaded3ef6b17d76bda6ded776aa8c54ebdac2e7dcf6997b5e732b3593cf6b0b7f53348284d598a9bb4fddac7e9c3e1e1edf432a66ed7876a1dad739a855fc3b3e0b7f0587a8ed43e4ecc95455a68ed62bda8310e1dac2dfdca8a0b3f064fb76d616beed10cedac555415ca16e50e5b736d7ab6a0b370f67a46d4b299d5b5f2da85e9df369e5b5856482dfc3e52a95505cb7e6d6119e0b7f5662857b4ac2ad2c4d4dac57b59cc9c9b58ec4b9cd4173e0bed68dac5c3d5d6991b58aaa853743b261da305b387c5c1222a669057282e0c732daeb585d3a8ad42e720a450b6fa2ad50d6a0c970b32960c4a5ad86b585bfae59548d20a130563875dc152e1e7766e262ad616fe14a70fab8535c13be) (ReplayFast.packedGroup 5 0x836d0f56826b42b5a1dad04ae8327c127e153f5846bcc3306dbf09576b68327b7adb1f0f059fa75b63b5aed6d8af691cfb5adb0c2d0fd6b95b31adb0b0f683a82d7d28e9d56da8ccb0ed4169de56d8f26a81b42b4a16d50abfb65b372dbc7750a67765b63b3e0adf05d385dfc161e0b7f6436bd9b43b1216657688a05b43ffecd94c0b6c53743b268e6d76268568c3b461ecf05c18a88b1cdb9d2d4be67d9b748daba6d7d36bb444181ae7f567fa82e0c3d9dfa6dfc26aa39374db0b7f05d28219528ea0c0d7136875dc3d6ecc752de09e624dd69e26d8aaa853743b261de90f08b9fd43c3a1da305d18fe642a3e08895344b522417aa169b053d87a9348db0b7f533485cdc3ffe0b770550b36543c227eed0e5f721b614261e6504b2a99a5c0da0c0d4988781b6a332a8e4d036e8635165aa6690550b9cb4181a09110f0896f043dc20a9b0f4d8566c2d36099b0ecd8556c3d761dbb0bed82aec42f28ead7756aceb42cee1cc705dba5ab3675b1cc90ac982075db5a0b1d0fd387f5c3e1e1edf057fbca64299dedad840082b7d4d5a170104b3820043992155505bfa9ab4162217110f888771dc49a1f034bd4a83243d7216b9048c82d65315a155505bf879e42f8ec9f90413822c4c3daabf504c27bab62bfe163f0bb3a5ab31d5b1df70adb8557c103ab144cb56e9ab417dafdf4d356c200411ba15934e5685774154616a3049b85ffc2d9e1577058987c0c1036161b0f0d82ccc396616b30e9985c2c3de66c34ce56c555416feef2d7b96822dcf48a0b770f81a5ea541921eb90b5c8246416b288ad05a2a62b611a263d977e687454f7e188ad8aaa82dfc3cf20ab7058c87465519a30190b5b826dc2a8a08b10fca82613de5b0801044085cddbb526b86fb96d0294161e8645677a823fbce5b0adf439685845a899872d8bbfa9245f1220b0f65968273d26220b4ee596dfbb43a7d8b2d8509b6135a89a0c0d05d3b0cb43efeec4ce196c5dfc15be0b0f73e6a7f353a5b0c010aaa853743b26162305bf8568c3b460ba30fee820f42ca615530f6782b942e8a0b8304889546ca5da20514d08acd953bc21e6d0aad8756c18f20879064985a6c13361fd50b1a8536c2a7615bb053d82fec120e1587046d824ec13760c7b0efd8781c130ea22d04688deb4166214a10eec8563412f20a23280d85fe3445b0c0105648588c14ba0b7f0f3c8530dc85a0841481687b0416a21ea50416885643d11e42d860082b242c460a5d05bf87a04166214a10eec87564144609250556857c43c520c5cc816c300410823fb9059c87b04f3f60b850b96856333f9bc77504677bf3616fe1fe12de087b841536169b0aad93c6b2f9b40a5663a79f362aaa17394ce682cd43c6a0b450aa2a1535739a0a7705ebb8f3413da86450497a61d42f5de3cdf60682dfc15425bc1054d87e6c2d36085b0fc387c1c17dac5cd72e69bad45e429d4556a67973629ba628d0ec97173616fe0a0332ca9ac93739b1cc944e68564b339b1cc90ac99546d239a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16450f6a8535415aaed3568f662876161e95ed720e87c9c163e1edf04ef858fd983a09ad0ad682eb429be1f5f56b68205b983b8495462aa2ad4102e17ed0f0882d7bc83bbfed0aff8557c3bfe17370bb3a4075092acd6550fa827b43c2216112abe95d34139d901d84d6856b4175a097f0bdfab5b4112dbfedd5f682ac53d1a1e110b08be2c5f122a4914988b19a4169ec86d0f81bafb43d5a09ad0ad6854fd40da093ef5f6e1254fea5abedc5f6be7b42a2d8beddef6876b4175a397528cc85f9c11ce17470e8bb80354be9bdedeaf685f9c11ce17470e8bb2cc5092a151152fa9c603abdb0ae97e2a657b6107e1fff5a58878443e2ef9ed857482eb5f8a9d9ed8aaa8284c2dca1f7f6e76b47b4161eb2ed70f6747b62c8a15176676787b615be9eed0a8b82ba4175afc550550beed33ddb8eed05d6933ece24acc74c776e1bb42e8e0ae97e2a82a8598ea94757bda8771b0ddb9aed0bf3babb5d1da1ee6cd76c2ba5f9d9eaedc24aa51d598ea0aa17e2a8245b65db1d1d04338277c3a2ecced057482eb5f9db8c550550a3ed3b9db15550558877a43afe8cece676c7b5555e98cedf3fab23b5aadaa4ed0f6a855fd55e9a4ed858782b7db1da1e4f0a67b51d3b1db157f05d3ba3b616fe1d9f41f2723b611ba0b7f0b9c829151ada08e90a7487d5439aa16d533ecbddb43bba1f27058f87b7d112a1dad424a7ddb6100208dd5eb6a6db42fd21fe90b6385a5c3bee1cb926388d8e336dbab6d4eb682a9b56db) (ReplayFast.packedGroup 3 0xb89de4da82edbb13b15170bf3adc73d13ba6690509b5c75213a9f1d0a8bbeed5f8a9909d85bf8559c2e8e1cc70553bf155598a1e610ee367c779e3a165f47da85f9b9e3bb71d64fa854dd35d9b71de4da8739bae3b0b57061bb26d4152da71d860082b243b12d61d0638855c43ae21f2904638265c16ae14d7061b82cdd99da831d0a7382ba5abe9831d8aaa82dfc3bd2891d0f56856b43b5a09d70b6b878454cd216e50f0e82d2415b609db0aed85a6c2f36085b0e838591c15f60a4739f962477092aae1d0f9bbf875023ac11d0b9cb81d3823bf7b505cb60477ef6a8df4ff0ec2a843c2216110b6b9ec74172dae1d8509a99a52f6a1e110bf685b5bac3bd9ed533482a85143a1f85042283114148a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc19dc74e826b42b5a0bad048b85f5c3afe16bf56b687efb1d3ba7357c2682c3d293a8a9d0fd387f5c186e1edf0b7f82cfc6622167763ba85eadef2a14cec54ec7325c53a08290e6382fb55d69e29deb8ea0a74163eb89cc14ef52742aae165f0adb8327d8eea1e4f279e8599416661f4b268075277936a0a76ca4ef6275f8aa0aa1744e82c7c3dbe) (ReplayFast.packedGroup 0 0xb9f0b8785e9c2dbe177f538eb0674148a1ed56676b47b5f09a0c370b7fae5b4167d))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b47 : f 47 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 94, 97, 106, 113, 124, 128, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 94 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h94 : (2 ^ 94 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h94, h97, h106, h113, h124, h128, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 94/2=47 by decide, show 94%2=0 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b47 : CertH5.Sinz.extAssign p w 47 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (46, true, false) (by decide)).mp ⟨i, (coord (q i) 46 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b106

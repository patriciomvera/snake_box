import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 92919001325703) (.fork (leaf 92919001325701) (leaf 118482109704489460334379140)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 1187857) (.fork (leaf 18143082815497) (leaf 44532435656713))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48932092846101)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 1302559)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)))))) (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131404458746023)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 31339638464533) (leaf 64325255864341)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 1499191)) (.fork (leaf 31339772698647) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808731320451) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 52232775720983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65427317907479)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179297) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 149916247450678124873580752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 70926889607277)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4309255))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4325687) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4227457)))) (.fork (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4407711) (.fork (leaf 4489633) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4506059)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 113261241024556)))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))))) (.fork (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 5702213) (leaf 5784249)) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2ffa014e50a7487fe07ff1804cc0380fe607f3839fc0e80075e075f03c381e1e07c507d381f501f9e07e807ef81fc01fb68edf7006224fc143c0541029d21ff8c026601c300f22a6c13ce5a590f41601316d7dba383ff1804cbbf689df2fd7039fc0ebc0f0e07e7dfdd83ff03ff81efe87c46fd737fed13bf77ee0a7487fe07ff17fd01d7c0f0f03ea03f6d1dbee001051b517a829cab6bcbfee8a87043d021ed429414e9bf5c8cb704efde1283ff17fd01fbf7fca0a7484f6bf5d07fe07f303f9c0f8a07e803f8014e50a7487fe07ffa15c84ffe865c465d019a09c86079544f516e8d09e05fc90f41053943ff03ff8bbf689df0278013c4bf5c07a043caa3f9c0e800ebe078781f140fa807e807ef81fc01fb6dfbb16d7814e9146e52ed44270e0b90d8006d40a5201ff810b40edf45934400829d21ff85b5e5d82451b8b8d1a5da8e0f442d01b001dbe893f05932dd9829ca3ff8bcec5e87424e177ed09e004f10279015100a780a7e02a097e641fb40fde078303e7c0f3c8f2656d7df90829d232dcbf1e8e4f0733839ec0e84072a472bb587029d43ffdbf0a876003c483e381f5407ea03ee215c410b55f820802df7f420903aec0a7485e9b21f5f4e2fbb17de90ef20780bee75cd443c201f080fcb7d4e1d1c075203ae561f8200a14e916ccdf57425081298129c094f039481de81dee078103c281e180f140ee643ba217a4146e12e20898a36dd0d80270342b803be98e26885aa3a35f53477b01e10ac441dcab9a887d11e7aa15c010b4c80e1ffedf43439201ca00e620734039d01cf80ae4085a2be407368200214e90b64dee2425082518128e04a503a303bbc0ef00ef6077f03bfc1e0e078403c403b9d0ee4de992f900dd810a320a2f077521dd9bdee0470442d01638663e047c445b011b12760283e08e08fff42ef04efd0e0c8e0e4707a1c210ae4085a02c7035ec1afc06c0036081b681b7c0dce037701c080d920d9b037101ba80da8071e037317a501dd4b31f2f7203bedbddc8b1e11a322ff8acce07765b17a22d808f886714339219d11974065e066301a280d1806b86c6f04014238a14e9b89c077645178c2254ae68495042388cea1862acb5133d7b651d1c0779077b81e000f0a078a07ffa15caf5ed7b3c1e740798074b03cf80f34058c07ffa15c810b5602e67ae5ec442f501d700f8407d103f281fc810b4058e1b6407daaf5e22a7c0ea407b907cd81f481f56085aa23d085a02c717ac90800847042048221c08880eb7075fdbc68238214e918b6ac062f4aa1654165e07cc03f201fa411d408ee03c8b7a7871dc8a2f07b328a4c591c845c08d905de07d725729197e069c7c29053a42a60e2919c7a5292ae8b5f3608e2853a428c889bcaf1689660295013e40a6c28424503a243d17d558660a72853a47ff01db80ed80ec6076781d100e4a0770076da1da4196e5b934278013c409e5793e08d0098f2f35a14e50a748ffe03a103f79196e5e1242785e5296d7814e5bcc484f0027897991bc4979521ffc0e77bcc35e12b3a30539429d23ff8bca80fda078303e7cb3a2879e451b013c41e4c85e9acbf05396f09213c41ffe8572bc87053a43a281dc41dbc0ec703b501c980ec88765451b817a47148dbe60a74893f2f1d178cd1cfc0e87072b21cb18543787208028412041303aec0ec4074a6f0e8e97829d22d990c5cde2a42e281718181e06082d7adb41829d228d8bc4c8b26b26d0b262d99d26987278399c1cf607420392a1ca91cae85e9b2d304014238a104008220867021a021a8090a04862bfed6dd829d24524bc0e8594039c01ce80eb0078007bf01fa8bbfa1db20a74ddbc451d0397c0e620e9f03bc81ef81f1c0ecf449f82c9ae64414e508d0049c042d01ff81ffc5de5073f81d781e1c07c407d383f3c1fb6adaf029ca14e9bb788a9728bd21458a2cd4c3608008470429d23ff8bbb08408023d023d81cee8e7a03a0832dc09ed731a0a748c5b47ff1774118cc0c6703f6232deee143ff8bb9207ee03ad01e081efe0f9e84b3053a465b976fc08e0853a6ee0a11e009ed76f2580c1149bb790fff47d7215c69ddc16c918b687fe2ec1216e40b7405ea05eb02f5c0bd80bda073d01cf81d6e0eba03c283e180fa407e607efa1fc4bb42885a2ed1912c03ecc3ffd0ae21f660a748fff43b724908b990858802c883ef90ae405552c2b210a44ffe885b032e232ed1974065e051b01a441a5e068602b5221bc2edc8f276ec183cf971da85de157712fb0a73053a42d92316d0ffc5d4145bb02ddc180e06040302818180e820e86075f81d840f140f8f07d583f580fe40fe66eb4a1620ba8c5cc90ee10470429d23ffdba9e0770449f97321b09885722c25215544ffe865c465da32f91974065e065f834fc1a8c0ce60577a167008f88b0744930582829ca11a009385d466ea496e56dcc414e50a2c085aba870fff6c98215c47dbd43e0742c3ede0800853942d921ff81ffedcc6454f815400aa2055202de039980e680751075303bdc0f740f9a03e883e9d1f54040404071734cb9b0dd24424e1733010b45b7e0a748fff43b4b732d127e059107cb215c8b0ac884e042d828d80f92dd0c2e7e962b108e08fff44371624508f88cba2e70a34fec4ac3ffdba068b4702b7234ddb104865e043781a004d3411c11ffed8ac4437021bcb46c11f208e08fff423902d1cb122856e465d034dd0d388d3a6c4121a440cbc0cbf0663021bc15768680067b8351c1a1c078e42ef02c1968dc08bf0249138fc3cd4316d0ce48674432f0331819b40d46035c1172031a573540ed28b26b997098f042d5728829ca1620b996849c042d03ffdae8a85710f93053a43b4a24fcb1348570a0af040042d921ff8b89484a104a30251c094804a5072701ca00e8c0e8f03bc03bd81dfe0784078721e240b705ca742b80313c0a74898f051b95be510b40ec66b39024fe813d728cb944dca1442d57fb82c458abae4f83b19ace5626a0a728fff424e015c810b412842e2595acd088286684334a19a91974065e065f819c40d0a0d3606af035ac1a0e0cde06930236908d8dc4f2e2e01df10a72853a6e3583b9d139e84e66c9d817d814bc4ffd452f81dc90c04b31f03bb21c451c4e8eea4517835ec0d82052a06d301bc2bfbc11c10a748fff44e397138116e055e6b9921dd908f88564051781224136c565f0ee50470429d23ffd10dc086f023e21dc9092408b6027301dd91dce8a2f71db05de157f08bb2dca24ec0236410b094bc100108e087fe2df5210c00862043204330391c1c9e0730073381ce41cf60e7f43a102018080a08e72e0b83ffd0ae45c282e1721620164c5bf7442d0725829d239adb7de0725449f81472342c2c58b83c4290429d2213810b40725449f90a51146d186a1cd687fe07ffb6fbc0e4ad8546e08291f829d215c01cd6dbef0392a24fc164d6fee27ce8bbe02ae017840d4c8d4e46a7a32e80cbc0cbf0683034bc1ab60686069b8357c1adc25f602b535cc9b2762f9a189e053a428e13fe6bfe4ac91adf286684335232e8197e06a60693239e829ca16c90938085a191f34e48200211c10a7287fe2dd1a2218110e0444039203a381d3c0752075781d700ebc87602dd596f110ae05bc8424e02168b78c57fb023535be519b68cdf465d019840d4c0d270a2282c5c55fc14e9b6521d1210b4058eb0cf05396dd6211a00938085a2bfd811a919b68cdf465d019840d4c067e2dd695be53f7014452342a14e90a30051a074db0b543a64163ac36d62683a2416201ffe85722c28214e50938085a02c85684829cb6e4d09380fff6dce815cac98416201ffe8572042d016410f7c164010b41fb844450570b15d0c3a4c8d053a43ff169a0b6fe0fe703a003af81e1e07c503ea01fa00fe00edf449f82c980ffc58b147db215c02051421a0a74db002da836dd50e520748078b03b1db6a2893fb44d0fff6daa015c808028471429d36ccc131e5b5642088219c0868086a0242812180e4c872c6150824fc9d5ca7ff432e232f919740cbf0334033982d2c4e43292335ff472b56a0c1d5567761ffe87dc42b8da838394da6a829d22d990c5c8fff42b90263cb68085c502e30303c0c100e8703b101dc5127e0a368c875b332d9ea1ca6c9b55ca1109c27ff432e232f919740cbf0334033982d2d6ca20a748b6643172171018ee063c073f03aec1dbcd85a449fd057829d36c600e8a076a076d01da00e4c0765451b817a4b156a8fb436001b5029484e43ac230401429d224fc146c5b022d87a10440bd24e43a49104014238a10f0a4d2882604838103809000e975e8f236790bd257bf5e930e7603acd9f0829d23ffd0b105aad2c3e0f3d4b5e805722d7a96265127f6a0a164c1dc61ffe8572218884f9c9d5ca7ff432e232e80d225ae843b8a1646d4ec14e91ffedacc449f81644b5c2a9080efd053953ffa1971197c8cba065f81a441adc13bc285d228780a220a272d6916b46c06ca4207ffc3e5c1e9e87b2513790b803c8414e51ffe8745076381da81db40768039301d95b3a4b0f113ffa215c0cb88cbe465d032fc0cf00d060340835b8134e13bc285d228780a7c3446051381d9110de16804797057005ad96a09b5440771076f03b1c0ed40ed66c28b0c46751c3ffd0b225a9d2d4db61883bf43ffdb0c41f8a1ffeda986c310fbf829cb6a0c0f9442a6079bb0c4427ce585153ffa1971197c8cba065f835981adc13bc217010b6d1e3e85110513b358a188cea4a188969b0164c053a47ffa1d140ee20ede076381da81db40768039301d95ad408a3702f4821384ffeb46e03b2221bd412c5114a071677a0e90589a1d8f053a43ff0263cb4a80fe703a003af81e1e07c503ea01fa00fe00edf451b024fc1f6c8fff42b8942190b1162f20802da2e4208039f81d0e0726459303ffdb4665728439b215c40a728fff542931d954ffe84290437021bc10f40531065da32f90cbc0cbf067b01a180d0209a6b3a909a64673a198434143ffd0ae4431109f39680439b414e9b44a8748078b03b1d127e0b262152215c23a9414e91ffeda1c2d08a3b79146c093f02b902c9a932414e916cc862e42e28303c0c10076203b8a28d8127e0b268c870fff42b910c4408028471429d367bd111c0745451b024fcb40093e72d0121622c6043aa9b19c14e60a72d728442709ffd0bd20b2623a9a32ed197c896f032f032fc0d0c06811429364a23b2c2c9a934d67494ffe8429032e232ed197c8cba032f032fc0cd00cf60343033980d0216962cee16775164c3b5ab2703b5a0a728fff54293390c8eca886e04d3014c49c7e88bf53894eaeae2107fe07ff03ffd0fd80fda07eda1fb81fbc0e77039e01d681d6c0782078303dfc0f800f9e07cf83f181f8e598b6cdc96620b0dd5c420a728ffe07ffa2138b3500edb424e0213cb2568cbb432f033bc271e85711412a5db90a62cd660a748ffe051b01f611ffe857102f4814e51ffe8ac6021e09ffd8ecaa852465da32f90a62086f032f032fc0d0c06812160a269812de04e84268a17d872fa36de1ffc079e6cb987d8829ca16c91ffebcdd453f815082d2cba1a4338a339910de5028465d032fc0cf80d0606a784e8579dc1381092c0b7a87ffa15c40bd20ffe07ffb658910de0f265d0cb659d0a74898fb01d053a47ff03b6d08580a37b227053947ff1656920500edb424e15195504b64ae1ffc59571d088f26829ca16c918b68fff6c9e229fc2d2c867143392339919ce8674465d01978197e06610663034181a6e0d4f034101ae0134e278411e5a18d10be2c9ca50a551960a728c5b53c23969829d224fe951414e91ffc0748078323b1d127f1d4a0a72849c2c93a145810b546ee0800842a0427840a8298c2c1829d21ff81ffc2daf2c8ca301c1d0c078a03f903f990fdc84f604c78216ab2f41ff81ffc59152c598fdbac880216aa32c3ff81e4cb8a46d1d5892b21d0a37a3214311042d10b2ca05058f70918963f0b2060efa2b7cb5fee15fc10050a748b665d0b35f60adf2d7fb7b5b07da5d0b214e5a7368a2663a105394220b0ad80cd08669466b232e80cbc0661032e019e819fe06850687835ac1a2c0690035e02698b1be87da6c6b95741144d4e6e0b648fff6c6a23be9a7a00b7a42ab02c5caf6c14e50a2814452367053961888216825085728428a42bba7573632d126d1d961ffec67427572a1490852085713ffa21bc0cb88cbb6c540cbeac5f162c83a2c1644b0c81d5a0a7287fe07ffa2c980b200edf43f02127010b5624e10b54c36862362be0ffc589a1dbf085aa2cf18b1442d1fb8ac44d88e829d228dc0bd351ae1974065e065f819a00cf0068e068f81aa419ec06860340835b8134c13bca09b57f80a75053a476385ca5146e633e166e0c1715df055532e5085aafed0d36080322d1c2b74316d8d165882031a22d182b743ffd166e0c1712fb22bbd0d328cbf0d430d36469ba32e80cbc06680339280aac3a23ffd1c9e0e67073d81d080ae4085bb0ad0fff42b90216c164c076c076796e782b94eae829d23ffd0ae458672c2915fe03a2414e50938229311ad0fff42b901554b034c31113ffa4f9c0cb88cba03488abb829d21ff80fe08cb72cc3585445930769ac2922c98392d59c8b09e8b260e8958182c2501640b3541dc10b221f861ffe85552c2322c983b656111164cb01ab06e07702c1e10b2c5008581a02b025116b7cc14e509e4054402a096072b88414e50a7485b2462da263cae20d820430201814146c16e24278013c40a88054103d0a1e590c50d65f435a217780cc20d27861905396c0d215100a8257fe4b6f06a6a1658a011134416c918b68bd702f601db90b220fbe43ecb0b8988e21a46146d597e0eca85910f3905b2462db44750c0806050314235991ad48cba0663019700ce20670a15913e7a17530ed6023098fadf30539428b01452b7cc24fe3404529054f42d990c5c8c070607818200c1207f1029ca14e9afc48a1e028b02898a0500f5b4797217a418ac852a04b3190e83ee2c741d0b414e509e004f102790151014fc05412be6b203825302538129e072903a401de80f020774451b817a425c51c4e0b648c5b6bda217b0aebd5efa0b648c5b42c70db210c0806051632818a1a15e359a72d410ea2cc68695434b234b919740cbf03308336c197c0ce7a15905b2462db5e410bd40bd605eb81e140fa407f1062f03c9d1e7c87d96bc7011c10a748fff5c77228bc1ed4858e2bcb0d5216a82d7924334a5dc808e404360557231a822e02b7908d892991a6d354859dfb541abaa35e290bbc058e2ba90abfabae053aabc3a3eac6ec21f2aaec257824603816386d901f72aedad7626bb1b5df50fe4dd860a74b8ee428c8dd850b648c5b47ffa18100c0a0c0e05b503d690b1c0aae031424ee52a2414e90fb40fb72726a163869b2a2930517811b108b81ec60f2cdd860f42dd860f14058e1b640efa82c615d6dbe6c1464c2a422e808d88cdb466f232e8197e066a8b89058e02af211c11ffe869146932349d5b9a8cba065f819840ce2066a066f8b0d4236410010a7285b242a8015441dee07d003e883ea816de572c6b96a13c00b1816dd465d01f251a6c0d5e062da1ff80adc8ade464f0bf682c716df829cb5ca109e40b172dbf0539429d216c91ffc0fff6b8822a7c0b780e6603a881ee80f980f9a07cf213d8146e05e9272915619164c076942b901270aada89760a72853a47ff04524adf207ec073b81cf00eb40eb603c103dfc0f800f9f07e303f1c146e05e92a35213c009e2079e6b2f8f268200a11c50a72853a47ffb5b6108220485024301ca00e7c0e86051b817a4adba50282aaf34a690b100b2602c81597c0e4c8e6f4396215c80aaa049c32e505394278013c40e58d65f1cad04004238214e50a74d6b34407810c41c8e0730073381ce4146e05e92b6201c95127e0b262ac3213c065ca395e0a728468024e07ee0ad7455864278013c41caeb4390e550fff42c4016401cdc857202aa857b5592411c50a728fff6b2f21620ad408a3a074f01de01eec0f7e024102c980b20076847bda15c80938190c5e1905396b3e211a00938569443a303bbc1dec0efe02c807ee067ae89261ffe85901fc987ee0ad108eae07dd215c80aaa0fae429cb59a19d1462c50ae056841e80a2358200211c11ffe8887022203aad11ac85552dd50fff42b9159a4ace40b2602c801db01d9e074420d8d67185930ec6829d22c980b20076a28e60bc08146e18cf31630b260edd05412dbf053a45178d7880982053404cfa2769136e2a7a138ee3ba0a72d6462b1ea126809380a872b29a1d481dec07b907cdd2ceab01017a4ac9a8eaf077f81efa967414e9aad48e8f0763228dc87708570aba50539429d21de01eec0a3702f4956e509e004f18ca30539429d358c5127e37ae0fdc153440ed40ec602f49561909e3504e1ffe8572029cb583cac1484f0027881504ac3e5624429d21e49ac383ceeac40d61a429d35870773c1dcab0d414e90e928e96451b817a5c76c17a6b0c424684e3414e9146e519021de3584508d033b79c9b4fe328e90764829d23a9c7f260a372934876aab01017a4ac085586475781efaae4c1d181ddf58020b280efeaba304004238214e50a7485b247ffb5724aba2894604a3812901d1e0f0703c4028dc0bd2077c61de33af0aba484682aef01dc910de04424334219a51974065e03388341c09b08a7605273940829cb574d139e84e642fc8297c9ffa8776666634e9c112c3baa68283b9ea0ae3b1a0bd3561a0b648fff69e802de90aac53d72a5c3939829d21d641dfe2ccc451b817a41c0e86c0071b041500c588eda47d7a74c437482b261f770471429ca14e916cc862e47ff028e80a400521052301cc00e640e9e03a801ee81efc07c047c303e3c11fc0482296704524a0500a37078dabfd420d2c6680377237791bbe86f043b4235ec1afc06c0036081c183c468e360713817d00c588b8f462382ed81ebc86024288015c28ddc10010a72853a42d923ff81ffed56a42a8039980e680ea607cf22dac16de04f6051b81f250ae2556f424d012708778d0570ed316ef03ff31ee829d224fc3f701da60b648c5b47ffb557917ae05ec06330319c1cf40eb703eca15c62584100508e2853a47ff04524aa008430043381c900e62073a039e23a18a534d2ce2814028dcaa5c073647ffa15c4742ccde0275e0a010859606684334a19a919ac8cba032f032fc0cc2065c0338833b80cf40cff0687835ac1a0e06980355033780d2006bc04d3552b829d224fc3f701c9a0b648c5b47ffb54240e4cd24869e802de90aac53d71c9ca13a112de05f9031a217c0aa2a0e5b6901ade591b7e8d7e1b6d05396a892287e9dfc100108e08fff44f794ce1a79c883f1cbe221b94de4c7250a728a2602880396da4068e5e4a33a4e406dfc14e9146e04014238a3ff8a934888604470223c1c8e0e9f03ac03ad90ec204802967140a0a32089c72a6883aa91ffe85711d0b337809d782804216590ad80cd08669466b232e80cbc0661032e019c419dc067a067f8343c1ad60d07035501a400d7809a6a99d053a449f87ee03a2d52c40e8a84004238214e50b648c5b47ffb4f4016f4855629eb8e4e509d085f9031a217c0a97085101cbe34ce110dce5fa08008fff69df876b813de533869e7549f82d922d9908dc8d9e436934f401af60d8605bd237680e0c071c02e402e3d0c5886200623814e250141008107e0abe613b221b898a4100108e085b247ff151cd08620866047b039dd0e8208e7281401ca9a82643bc42b8039ad564886684334a19a91974065e065f834d80d4c06980693151e80e4ab23019198b7a882a33fe10d80042e038f10b8885fa39baa8bc0fae03aa03ddca8d4d2ce2a34215c07a410ef21ffc07eea86954656a31a3ede81443ff80fdcf376a82643bc4220b5060a0ac3b5a08008470429ca3ff81ffe85712a1ca221c0888047803ad23afc080c462e68141504c9c720744424e1512471dc3a5a0a7285b24220a19a10cd48cba065f819e819fe0685066f0269808d48a77028810b3027343ff8a86607ee07bf83f18a050e8660a74d42221c1150a0a59c5429449f87ee0a8268770a0515427877907e98a253a166a0c940a0a83050560ec90c5b44d59504c8778d40f4318818c8a59c3a166a0a2c7410a728a260288539da82b0770829d2126812762f977a4143bc6a05ab01908d1490a0800847042d92316d1ffed3be282b147490ed842cb26f013af0500852ce215b011050cd08669466b232e80cbc0661032e019c419dc067a067f8343c1ad60d07035501a400d7809a629e802de90aac53d71c9ca13a10bf2063442f814f7172f8886e1cbf355ca9df827bc1d9cd3ce29d38766829ca316d1ffecffd4299021b88b9218d27bf605f8139f053942d92316d1ffeb93942742f7ec0bf20b7a431a2307c0aac052604fda2e5c55f54eb029cc14e5093853ba67348441829cae8590cd0866a465d032fc0cb80671066f14ebd144cc7260a72d3a8428831c9852f8e435727289776ab9539d63931467438ca1c691c6e8d7b06bf01b041b740dbf036e534f829ca14fa9c6c14e916cc862e45ed82f780fe40f576814017a409ec079453de225980a54676e08008401429d216c90ffc0fff69a422da816dc0fb747b723d690ae24e301d0b217a409ec42cb0334219a50cd49467465d01978197e0719438d238d91c6e865c0332019e41a0e06ac06bd835f80d8006c105e3835e81b740dbf071301b70a69e0796443794d500814841405570209d2ddc89870234844c5095020be08008402025882af9478a26da0a7489661137814a8a66c84d244d512b087ffb40a02292532242b88e859500842cb0334232e80cb80665020034ca80814b55ca65939395efd84c08200a519d0e328e3746bd81b041af406dc0413a261dbcb43ffd155c729e11740420458b816c91ffe8abf42af22eb889ec14e90c5c8f4e43d8a3c7d0bd2052a04b3089bc28f09467453581c650e348d7b06bf036e81c740dbf04d50428c63dc1ff81fcc0fe703a003af81e1e07c503ea01fa01fbe07f0286bb4b501dbed2fd29748fb6829ca14e90ffc054902a602a682948d17a436a228980a2006c003d621ed91c1e2e3428f10539429d21504146f45ea0a72853a42d921ff81ffe8571177ba8798a2f48541053b93af0500842cb04f5143180f40bc6d05bd21558162e157a0a7487fe07ffa11a0127e051ca1d30539429d21ff80934049c02a2829e814fe0542054385a590ce2867246732339d0ce88cba032f032fc0cc20cc6033401a280d2206b90343035180d640688034f0353c0d0406b82955145e90a383b7e1ffed29f02b903b591df407dc075501cd88d008faf03de505782d92316d1ffe8571225952988743140a072b54a3d180e0e8603b081e281f1e0fd603b83415e31ec14e9a050505b08a482698a3fe8a360200a2d99a4c8525805b3218b9a4f885c50607818201d0e07628c87040142d923ffda4de52694208817a4a49084e842fc02de90aac525b157d3d1e42f481b410d800e26292dc6b6a92121f38599885e909fa8e0785b3218b9170c05c4063b818f01cfc0ebb282a16618200a2d99a49e84a604a70253c0e52074803bd01e041e2c0b7f8dff523b291f149211cd40ea707bb01f3a923d49029235409e34054640a4848e565bb0072ca340319ba813c3ced71dc1e4a16cc85c516cf07a28200216c916cc8c5b47ffa2b185648c78d02742139910d6355c44f7817d80bf205f8041f818d1187e0b7a431f017200be005ca05cb897e413f6064442ba02cd80b08900c42d102d791c0c8e07438221c151afc06c00360836181b7e0e1a03680389c0de23d1e0300241a417d6d2032902a171482a5409d0f9c415208028471443513d7472dc10010a7485b2462da3ffd0ee20768076f01da80e4c0ec703a281d91146e05e928e92ac918f1a04e842732d57113de05f902fc025bc107e0634461f82de90aac05f0055f297e40b940b9702ba027ec0c88858443b322cd80b44379645af2476c6dbcdb983b2c1620a39a8b2602c841b1a8e0014e50b20166a617121a451a4cc2cb465d032fc09e0066a22e2276682340b160157e85de28dd0c740220c10010802853942d92316d1ffe89df0278013c409e41dae1614943200abc8aae02ab0102916f48cbb465f219810bac065e065f819841a8c0d6e069f015d00b0485a205a3018d10c7c5189132494630a320518b42088395971da1cb20802882603a52e3b474bc16407dfd46211eecfe4e0b201f8a08e2d185424130eb8238a18b9a2fc85981bd703ced6da01e4a3218517b02c8079c9878a25d83ff03ff81fcc0fe703a003af81e1e07c403e283e9c0fa80fcf03f403f7c0fe00fdb68a521620a2bd459a859652aa0ffc0fff42b902c980b2042cb076fa76b83f0414e50ffc04f205438151067ae515316d78bbdda1900b261dbf07fe07ffa8a4ca2960edf42c881f810aaa8e662538d3660a72853a43ff143c5a2708a9b02a7144fd09e004f10543d0fc83ff03ed91ffe8571140210b2ca25f41620a7287fe288d944c50934049c28940edfa892944ba89644f9e883c1ff8a1f23eda0a7487fe076fa24fc8d008fb642b85086829d21ff81ffe8572288f03b7d127f10020b1c34d95149929c829d21ff81ffe85de288321268127e0edf42b90163869b2a29302362572908b40cbf0335033985648886e2021058e157f053947ffa15c868a0053943ff13ab913be04f0027881e810f2ad0ab1f6d3a164334219a919740cbf032e019c419bd42b20a7487fe07ffab6bca1aed0e7076fa24fc1f6c8571a10d0539429d21ff8093850d903d0213c013d40fff42b910c445cfa9284217350c8829d2279a869c14e50ffc42e5427887958200214e51ffe8572042d0b81d080450c8427911a10288a510611740b1764010539429d21ff8144c051003d621ed90a5405340a3c22a792464b8d2884ca7ff432e232f90cc48cba065f833181acc0d6e035442de865d019700ce2058c58230fff42b88b6bc0802853943ff0b7650d800d7f06db8383c1c6c5086442d0b81d107c0827684a228980a2007ac43db2b8d0a33c1ff85c680967062d218b14c8a26e6426821ed90c28096f022e01f811636b1720ffc0edf6340214e90ffc0fff4563010f015ce86f446f5235ec0d800d7a038301b401b6e5058283294171109c27ff432e232f95c680cba065f840f90cd00ce604f505a589c861e560a7287fe04ef813c009e207a043caab29c5c68d16a5c690e46288a0abf62ab2e16a75c85398814014e909ec0b6643173409d170e0bdb02f7017a6020414e50b648c5b47ffa11018ecace430437014c409d084e6671fa17e40bb00511031a22de90a8c855602f80a0fe2f7414e510b6430d094210b2c88e0854202890e8590cd08669465d019780cb80679225aa26ae227410010b64cfe344a3812900e8c0eef077b03bf89ff205e9029ca4151951e06c0070d838980e3c50104278013c41dceb4510ee54ebc07ffa2b1865ca4ff8462d23b9d085c42cb04e7a139985c405f6052f03bed0c00c7fb217e818505f5c11c10a728a7a029895cb8427011c50bd242dd082a32a3c4f8406c0031621c001c0e4fe7447d12ec1169e092e024c1280846f411c5121eca3a15a7ce968238214e50b648b66462da18b99d9c88f7051d81478147c0a3f03a701ee00f7207c103e3011d008ec0c5f07bbb3ebd109c27ff465da19890cbc0cc6034301aa00bd232e5082a32a3c0f3086c003162316909e004e842fc038980e3c04e642fb02de912de060042e4013450c8a2e380db505395e80a15140a840a8702f482d990c5c898f082a32a3c0d8006d406dd81b800dd80ddf037f0381c1c4c071e279533dd08704b2e503162316913540798430c818289f008cba03428345c09d085f60300217d017d40c7b4311018800f5c8b8f4284a11653afc3ffd0cd00cd7034501a445648c2e20435810d808a04f5d027f0f4787ffb3ce41e34b45104d501e619eb48cba03340335c0cf0068a03488ac9110d6043627ae83d1d9d5284506186218380bc28c060a748966029509bf829d216c90c5c8fff434281a9809d084e649f3817d80bf0096f030022de917d40556063da2af91a4c8d27465f819840cd406b41592210d8200c897703d7229ac2fa40f47460dc45387ffa21bc564886684334a19a91974065e065f81a981a0e0d2609f388f2d0ac82afa9dc8cf20078d2d1440f30cf2145ef818010bed3b4a9e3f3b4a9cd43ffe0b648fff43cc217e09de64f0b465d01a9816f493e702ab03ffd0adc8abe42d101a4916bc865e059b01a602b4411c50a748fff43340335c1a0c0d2f159228f2c086c0f1a42b72168816bc8b3602b42155408a00f7a675482cf81e8e890f42954e9882d923ff81ffe8d36469ba32e80cbc0691069781a901a9c0b7a49f3815588618984608e2853a431730e0965ca062c43cc33b490bec060045f5031ed194c0ca705af22a790a5849f5121f04e8456f23439198c34ea0a7285b2462db3ae90b720bd702f6031981d6e07d203ecb3af8896084f0079f217a5972c9ffd895832ee0d0ace2e0d0d0c4f9c794ead275722a1c0a88053c02a082c58884ca2d31b8b311809f3d0c46347c9ffd0cc48cc603544ea3833c01a2813f484fe460d84b0a347a4f9c085227ff432e232ed197c8660465d01978197e06619c93053a670c8a9e8238a14e916cc862e47ffa2b1820a8a7c2036001b281b7606e006e30376c1bbe070007038386c1c3e0e26038f02a799cd04e7205af32c55167e048e032a8237d0c0086d145f5a1b040ba406dc2025062e432b031ed0b52a79d142892e5d861f2e3a10deafe28a1619a208e2b46e04d50e4789cbc891f048d02d798ea6b922728b0471431721389137e8bea063da195816bc848e23a9a237d5be3392e0a7284f0027881e6971dc1e3a1e6eb8ee1e3f391e04b3b93f83488359819b40d4606b7034fa307414e51ffe84f104378440a160af6bc2744c3b436a538e10ea405e926f904718238a18b99c448a9f02f4938a89750cdec97610d36469ba32e80cbc0668033942b08238a23e80c5cca8e65f0a18b90cac468e20a904714317337d91f364e10270d223e80bd3301e0bd3375e14de062e46c7836ec0dc0071e04d5031ed17d4717608e2862e66fd937b508e2c17a45e701c191c1e870846bd81b000d820d9606cf01bb80de40def036a01c781bdd374e08e288fa02f4818b9973d2f8608e2cdd247d5817a49bb0cdef447d4c1c8238a18b99bb4892e05a78126094042bbb023724151951e06c0062d21c78941631ee0d148d16465d019780ce2066990bd047165ec890fa6eb12ec25d4411c50c5c88fa980f4a21121f05396602213c009e20a8702a2014f014fc054102f4810050a748b66660fa2a98154e0554040d02df80b8207ca478f23cd999624db2429a029b84f2086c0038c038d8965418b208e2cdae447d12b2256b411c50a74862e47ffa2b18949a849126612325818d40bfa26b702a79508486ee46ef21bc10de286c006bd835f80d820d86036601b401b6e0e360370837ec1c4e07050316231690c008b5e430c8188890f28bdf059b016850f60884e02bd011b908b2049504ef225bc9a2e0a16468ba1a311a348cba032f019840cd00d2f065d819c81a9c0ccf1b92856c8238214e90a544d44438ca38d91c6e871c46bd81b000d820d8606d301b840dc806e906ff038e80e420ddf070383898622806dc0369013e0292c0cae556a8180111bc846e43d821864137c084e0224844c59998096f023e3345d6f84316d1ffe8ac60316231690c3206210311018280f60cd11436001b501b8c0ddf037f01c001c0e0e26038f02d7955aa0600459b016850af40bdf04df026e808dc89da4368a25bc0d8206dc0809221389a2e2b244334219a51974065e06b581aea291c11c11ffe886e1aae211f108c0d79e18b686cc0368036dc0df20716030c333d50dc28d7b038101c44575a8b5e430021164166c0bdf04df044c512de0a16468ba1a311974065e035c81ada291c11c108e28fff643ca213899c4857a023721164092a09de44b7828591a2e868c465d019780cd006725869047045af22bdd0e08844903608389c0c0089be0898a25bc9998047c4338a19c91974065e033401a3056488a164230355c862da3ffd10dc2b244334219a51974065e06b5833add0ac14e94f2086c00372837581bee0718071b09d200c588c5a462732ef8118c273e454f2140027c411c50c5c85a202d51327c949a849805a702d3c125c4a0202373283c21588c7b471d235ec0e33248608e2853a4317223e80910052c264aa31a8194c202d0c590471429d218b998dc4a0225a582a790c588c5a4377237790de086f1430c8182896bc0d7b06bf01b041b0c05a9471d036fc1c4e070513ac831ed08dc863e05f50309c0892091a030021e99138c85f60254045c5e82414e90a6807b06616218f817d44c64471b21b000afccf5a0c588c5a430c81828184e07a6662921b000da80ddf07130983d4fac86004435821380bec2def7a0904004238211c50da00db7038c12ca411bc846e44270112412344c32030021c491afc0dbf04e3212a013fe868a468b232e80cbc065c0338833b80cd2047c4c438249d08bc102a0bec09d71e82244c5197404a822e12842501681b000c588c5a436801be40e2c071825949107808dc84540c314c0c42d5130689682cbe00c5d04714248823e809300b4f04971280811bcabbb023722138949eca0f19448f178238b302511f52ec20c5cca4d654392f999741293e08e2853a431723ffd158c4b9c03e5017a4976a4bcb25f292f98121e8da6436a236ad1af606c006c301bb81bf40702038c838fc153c8b5e4316231695c140c8e0b434a7597450471431732f64121ecbdf46534b9fa50112d2c0c588c5a65aa92d7a51d436991b4e86d446d5a35ec1afc06c006c301c641bfe0e0f071f818b14edb28ea08e2853a4317223e8951e105465d8231690d800b4f06ef81c78567241920c5c86ee4378a35ec1b0c0e3a0382831ed0c8c2d7a08e2cba125d292ea109301054436001bb01bbe06fe070381c7893ea2d7a08e2890f49fa86d48238a23e8973c4a87949f062e465392a3c316418b90cad2d06944a4a4d4244017a4970b2c9e16cc88de48092134508ca394553dc2275c0ba4180216ccaca714288a3d409a2b94563fa81310257e18020a748b66431723ffd158c4b704635032980ca8062c438d238d9405a8d7e0360014b01c340e26030022fad16fd2a3e08e2853a65a1128089696062c462d32d780b528c4603120161408dc891b054f21bb91af60e2e9655053a4317237f91bfe8d7b06bf01bb81c764700153d0471429d2161408dc891b054f21bb91af60706071d276d829d218b90e328e3646bd81b001c740ddf15020c7ba59e90b7420a885a9436007008200a2d99154c055405bf017048d1c06d0037c81c580e300e36220f018b118b4cb29023721150900818620afc313a0a180585189d0401429d22d99951c8aa605538155016fc05c1256412b5914bc0a8e258aa1b001c6c062c65890c5a83172381c0e3c9d5608e0853a431721b401b6e06e5037401be41bee0716038c1107895c00b5e4381238190e088d7b06bf01b040e1c0e3a06df8389c18f6863e03228180117f689d704eb014d009a2c75846272213809c48b0e44358116428128539462da24d8302ac68b0334218d1197405a52e550471424702cfc08dc88df430c24210140e899e04b34758829d218b956be4a11463da1b001c7486f9038b038d81af6441e062d21bba55b414e90c5c8c6a255092ad016bc8e064703a1c151afc06c006c301be00e2a0e3603789107818b48a9e452b06188238a14e9091c0490054f21bb91bbe86f146bd81b001b0c0d9a071d01b401c6c07050237218b14eb3294208e2853a43172329c14d6062c438ca38d90e388d7b0360036181b3406fa070381b480b0c42af16bd464008030401431732a1c949eca7546539190031642d990c5c8b3f05af21c091c0e870446bd81b000d820706071b0389c0c588c5a4322818483220180208e2853a653002d790e048e074382a35ec0d800d8606cd01c181c7406d0071b01bc40c58a76d054f218881236ad9608e2853a424701240153c86ee46efa35ec0d800d9a0383038e80da00e36031629db40c44ad960c5c93ca18f704714487a36991b4e86d446d5a35ec1afc06c006c3036581b3c0702038c8366c1bfe0e3f02f4928e082a418b9194c16a60802862e440d0207c0c588c5a6515232980b528c7b42c283098184e045808dd062e45af2191818f6913c575b04714248823e80bd327da08e2853a4317216a8169c0b4f024c024b815d60c7b454f211b957760c8e052b87ca022c4381c21022d7a0a74ca0b052d02fa9011c14e90c5c8c8e06130309c153c845846ef235f86cbc14e90c5c8d9e436821b491af606c006c3038e81bbe071c159d0c7b84c7c9d785b3218b91ffe8ac624f409d7c4ede062c462d2191818f685a1431014798238a14e90c5c8fff456301188092c2754054f242050c588c5a4324818800b42c2ef030b052ea188924411af60d9e036d0375c0ddc0def06fd01c080e22071924a7926b820a886c0038f02d990c5c8fff4563126dc16bc862c462d21918575a8c7b42d0a11880c4042f728f30471429d218b9169e04980497031ed153c8a5a56ed04704238a14e50a748b66431723ffd0b820f364316231690c14496845a702d3c0930092e054f2237908dcab76452383238109c04490281026ac18f687a6471da1c791afc06c00375038bc0dca0c4e427c014141434896f24bd221b808f8867146732516119740cbf02a101a280d104f0208e08c5b5592219a10cd28cba032f019c419fe0685067585a5808f889a604e7a245d72728c9f91410471429ca14e90c5c8fff456302d790c8c2bad42d0a2318092c061602bd01ec1153c87a642972237d143e0a5f04d5821388f1a1696727104014238a14e50a748b66431723ffd158c0536054f3249816bc864902d0acb95154c055402e0818b1575a8c5a430c82318118e0495030b015e80f60af3b43d3214b911be8a1f0360021380e3048984627225bc17f426b62263047145a702d3c125c32e5429d22d990c5c85c103162add90a540a5a063da38ed0e3c8d7e036001ba81c5e06e518440c4e8200a11c50a748b664317235e80d9006d6036c036e80dc206fa0387038b81c740721240aa271c0a6c485544b781304130c48e242d502d38169e092e0627031ed91ca884e1653b0b2c154c0554031630b880e348f9746bf030980df02bda11bc86d25e77862c8200a2d990c5cc8d5463509e410d800e36082a22a9c0aa827480627062c8317231ed192c0bfa06572186465ca8401429ca2d991ffe8ac605530155010340b7e03d8321c10d8006cc0368036dc0df20e36062d321e5109c42cb217103e5d0c2c07a6450f9226008dc857a05af238190e088d7e0360838681c4e060045ef82fad90ce89ab2450221b86ab8949d4230488782382316d1ffec68b1592218d10cd08b3a242f0470429ca3ffd08b208db057ba2cd8910e04414334232e80cca0671023e221b80a4a042091070539453d05a594d6a285a08008470432e019c408149696023e21105089c12190cd30471446f2404911be849505030adb808b0857a16bd0e07071302d790c008b3605ef9219d0852176e51f1485d4230010810cca8666465d019780cd006720b4b3a16820023ffd2edc28251592210290cd28aae4c6104714317320c88f02884e1653b0b2c85c40f97641b031ed23488bfa026a22779092a4840436003898508489ba0c0106d006db838d808dc9131462d215e809b80b5e480406008317231a8184c13724f2104014238a14e90c5c85aa05a7824b8125e0c7b44ef213b10bfc04d4452d0dd81153c881a06ef2377d1afc06c006cb81c800da00db70325211b96f2c0c2608b1047145b3218b9135447f445a781260125c0c7b640221b008ff68bfb63fa81704594e27ca4e7706d0071b0415111bc884e062d30b2c85c40c261f2f053a43172377c1c4c0a9e43240600a3f10b66829d22d990c5cc7bc63e211f2420a886c0037f0381c1c360e2605af31f8541dc8a6f0647818010bb82fee08028b66431723ffd158c043c0840a31a80b42c7cc043b0209d0932845604630237d131cc30b05bd82fdc17d6180208028462021204998200a14e916cc843c040fc7bf829d22d990878042e1653a21d80b82137f131d053a421e11da913564765216591e05085c2ca7443b03cd9856c42e207cbb1ea10b3c0a5a05f502d7924fa788e08e0853942d92316d0c5c8fff463da83b8192c0499446301ec114be478d0b4b011f10882b9394437019a1097809772345832e816f48634533b45c98338a19c919ce8cba032f019840cd006860341021fd134c11476ab90471429d218b91ffe8ac60268b1d4d1b6c8db7436e235f80d8006c106fd8377c1c0e06d1071b82d7911bc8496054f219255d2d1d610d800e0705af31d9108531c8a8596444e078f0b29c09a2c753436e30b880d820790471b815e862d436dc20a884d1478f2213a2274a050268c10050a748b6643ff01284094c094e04a783a380ef2077a077b81e000f02078503c303c3d0f140b7f077d240a08e30884e0214813d82cd286da46db236dd0db88d7b06bf01b000d820da606ff038e80e2a0e070368838dc11bc88df42f4831698e324721424885db9429411c50c5c890f422a8123808a82759131d8618a38a8539829cb1bfd13be04f003ba214e90c5c85e902bf044c50db48db7436e235ec0d8006c10370838e81bbe2ded071b82a7923480c5a46470c7b829d218b98622468f02f4813d8226286da46db236dd0db88d7b06bf01b000d820da60370838e81b7e0e1a06ef8381c1c4c0e37062d218b10c1446dc05af2329818f68645064701380889c3b9a08e28539429d2316d0c5c8fff456302cd80c8c0c7b464b018880ca40ca70777227680c008a9e43ba22f7c17d68a470248026ac0a54090f4775a1244143e393842a285a590ce28674465d033180d7206b88a47040042d92316d1ffe8abf62ab0e8590cd08669466b232e80cbc0661032e019940ce2068506878345c1a3c0d3606ab035ac0cd80ceb033c834580d740690055f215580aaa0aae05bd21029478a31c822c2b161831a44f9e186c1b000e00057e0b530d6b435c232e8198c0668033a280aa245c3bc83542a011198c0662260b053a43ff03ffd0ae4466e2327a1e040f9c0fce03f423f5c146d0a7e0a7284f2042d90c44288a430d8ccb07fe03bd03dd81f0e07c543e44655829d213d80bd2f63a0a72885b094210b2c157ec55622382e8590a7c05120334219a51974065e032e019e624ac14e9146c053a427b42aa83ccae3b878dc14e916cc862e43ff118f50b8a05c60607818201fce8a36027b010050bd20c5753b7a9d5108450c0a0ffc43fc223e911e98c6884a1077b03c398c4e14ea0a7487fe2316a3a380ea446270ebd444e0e93053a43ff11891153e0ef707d3a28d809ec27d88bfd053a43ff11488854845ec4427017a40fa80a36171a211c50e0c8e0f53afa35ec0d800d9e038101b5011be85b0489905b1829ca16c91ffe93bc058b10b791576851102ab0155416f48574061b81609160e8b4708c30471431722f3c0bca13bf483d838391c1ea75f42d8235f80d80092e06ff848810cac16a6173e852612bf053943ff116e913be04f005438f4048bc43f2222eebf28829d21ff80fa40fdf62e08f3e829d21ff88ba4431b02f481f505dee87e0451b0b8d1107d0bde08008fff4348a349919740cbf032e019a88b88b12a4c643ffe168c0b0642c121878230c3ffd5648886e29170a3605e7817945a1e907b036001b52166c1ff88b6e85e91fcd07fe1f9421ff88b6485e91fbf040042d92316d1ffebf22229e91500862242cb055fb1558742c86684334a33591974065e0330819700cca067103428343c1a2e0d1e069b035581ad6066c0675819e41a2c06ba034802af90aac0555055702de90814b1c8031a315888b0a886e8b030470423e2522d7bf64fd208e08539462da11c88ab63a0d4294011498aca456d1e368151925de0c7e0258027ed13de8c3e0230025ec50b5159c084085800230017690bf0299e12f4097b14cf05394543027dc322416c91ffebc6e42b2017600adc8aff08410c5b47ffa2b1c16743fbf0c690539449b85a5928c206714339232e80cbc06680333034dc080085b247ffa2af90aac0aae05bd2102910feac6742b2a54783ff01ee489921f1208e28539429d21ff8861a87b903e22f4050a8a0542051b013d885288bcf02f28383d4ebe907b036002c5858d405b042d8a1b501ef4892e861d06440c690539429d21ff809e4085b2284a1e001f3607e407e7a1fa41f5cc511028e1122d13d6444e0f230539428a8f6b48a18446988df067c465d034d9f0a4316d0ffc44e2431901e281f560fe64238a14e91ffe851c20bd3122d0e0c8e0f44f5813d01af606c003cb21e851b3c0702036a021bc10fe85b042d8a19a10cd28b36065d019780ce20cee067585a5886d810a1565f053a43ff113501eee0efa03e503ed90fb2431121659135488fe051c891743130a73053943ff113190ef207b903e081f117a02854502a1111980a74c382428e4496829cb0c448596128422550266d1334c4b415b08b859126e16964a30819c521140cba033c1123e248416c918b68bd702f6111c8088296964339219781a6e2b7a0a72853a43ff028780a84053e028a8144829443a164334219a51974065e032e019e4892a87d207efa9aa513d7122e1ffec4906247a26ac10defefa8558100208008fff4201048a8a4fc11c50c5c8bce02f2105e920f60e0f42d8216c50d8006d4038f4402829d227ae229414e90ffc3cf00fe1053a43ff111d5153e0ef7877d053a451b0528a221419a11974a1027412b85a0a72899a44cda11050a8a0b1688bf06a6465d01a449f0511581334899b458b02afd88be929d0d2305b2455fa349d0cc206b40315218a50b9c05d916f50cfe466301a509f042c58315511381e3e92314942444da1568fff829ca16c91ffec31942a1029dc08828668465d01a1479f448ae0802853a43ff110710fa8881a027b0f3f90d8006cc0368038d808e2862e4316231698640432e02d8216c586fe8646047d024b82158846e4281015e822c44f810d228d27465d019840d4c0d6b035a42de859f0115457bd0ff80a7487fe07ffb0ee01fcc0f0e03e203f3c1fbe44002205a27a80f2a886f142910c36172c11c50c5c9054436001b501c0e071e02d8216c5471084984719053943ff43c783ff10ee03af41778878610280a5110fc50a7287fe03c201fc179ea84f0876d43cc4200a11c50a72853a45b3218b90ffc0aa702aa03bd80fa885c121db213d879fcbd0f027801b001e6c8df7038c038d80c588c5a619010cb80b6085b1619790dfd0c8c0c4e447d042b1093004c12407053943ff10ee01e1c43b644ef813c020a8ade30f41053a43ff02a7c1dee07d107d3a28da1dc4f3f90d800e0f071b4363829d213d91c6c14e90ffc0fff61ac040a02944438507f301d780f880fcf07ef81fc0862213e71e8790e45109c27ff446f232ed197c865e065f833bc19cc169621cc227a885be1e560ffc1054616881b000f408e07085085b0829d21ff885962ef76172a20f813d41054436010b880e3c42fd0fc1053a5e78045261b243ffd0f8c42ad1e350471431723ffd158c4280093d90c5d27648c5a4316235ec1afc064606fd037fc0b4285a9424701614237411c108e285394248824b808f8846e452713ba8a51238d85b3231690c58c3202197016c10b62bce1471d235ec0e22644e08028471429d22d990c5c87fe055381550171c0fa603ea21704146c04f61e878f3f90d800df7038c038d818b4862c619010cb80b6085b15e70a19181c748e3b46bd835f825f48dff2197831390b5285340260823e8240642b24e910c960c5c87024382235ec0d820e3a0713831ed0c8a301a08e285b042d8a1614565cc2960c5c8ca60329016c12010180a1ffe85555c390400617342ab8238a18b91b4c0e3a203b051510b9141783542a0254024a03c6cf42cf8487d0b2c9f050ab87ffc10051b3c86d146bd81b041af406dc0413a259c809410051c6ea76f4360810996c5418b94ea842ef4316231690c40f50e080287064384a35ec1b0c0d9e03610b29e153c2d994ea80c5a430a02e3d0e12b91446c301b09653c12e1ca4c1ff81ffec2ad0f2b0fff42aaa51987ffa21bd42942c5a16dcb8e94f3ab8d20c52862a42d92316d0c340c376e3105b244cd2266d097441ca20a8a7c203600381c0e3cb6ca764a130208e08fff4348a349919740cbf0338819a82d2c127c24270fff443790ad87ffa5091086c086e289d144504cd2b86809702ecf08010d2f434c232e80cbc0671033485a58220c12395b2c2c68a12c21be147cb86c2054b869767c41a50ddcc2981bbf127111bf053a451b0ed6829d25289146c3b1e0a748a360e4d053a4a1d23b690e048e07427b024fc1af606c0082a21c189dfc14e909ec0a3609dfa38d9169ab248238214e518b68fff56d7907411476053e053f8150014ec0a4e02920293c0ae509c20e32871a471b235ec1afc06c006d304ec81c0e14a40b630669433521978197e066c066f3ab48221219a10cd2866a465d01978197e065c0332819c419dc0695069b01a981ad60d7603320341c0d3006a5066f034980d5909621f8cf376843c0fae062da18d10ea804004238216c91ffec2430735811f10abc8aae02ab0102916f48abf45d582eb80bad08820b648fff611aa2ab80aac0b7a47358100108e0847c420524fd10b6485d8750504004238216c91ffc0fff4735811f125228561059da2bb80ad485f104d782de9105e2e7f020522af917560bae0328a24982104100108e085b2462da3ffd842641eb4433023d80c68bfbf633504004238214e90b648c5b43ff03ff81ffe888604438111008f20724074703a780ea40eaf03ad21d700ebc876003a6211a80c68851a03a222c98127e41f142ab02de917dc0b46061dbd04829d213d80bd232e5074b22d19749cf6b47c280470462da11f10c6885a50493b0768157e855e42d921ff81ffe855605e3a2eac98d410010b648fff445f04c6908148bee0557095a5489c2dea1ffe857220c8a1620835441c920cfc1c3829ca3ff81ceeb4ab459301270392c14e51ffc0fff60dc03dfc79ba849c0b4b23b6d0ce2c1ab596f0fff42c802c98580c41b110f7857bc76bc14e51ffe849c0b4b23b5d0ce285552dbd04004238214e51ffc0887022201d69164c0744424e04b1c46b411c10a728c5b47ff03ffd0b2a0b2f07e321640164c0fba43b621554093849460800847043ff03ff881408886044381110088a08ef023c011e40e480e8e074f01d481d5e075a43ae01d790ec0080720bc875489f98b668238a14e90c5cc0f30221219a10cd2866a466b232e80cbc0cbf0330833fc0d0a0d360353035581ad6067906838337819f60d26034810434146e05e9027b1046182540744449f841510d8006ec06ef8381c0e3c3d1404db3050d79522e8a208ea12c515be8a5e027d01688153c8b5e432481240297414e90b64862e47ffa2afd157c858902ab03aad16f484b142fc013e815be85a2057f02d790bb4859e059f012f018f6852e074da29ac54f414e50b648fff4235229dc144c411d0915a16c916ce05f802588f1b84db416c979522e8a05bd22eb8274c14e51d2c89a71349013610962c1104513046a829d21d11127ec6060a7285b2462da3ffd288a3cee05bd22af981ee09a713c20136909b0863442b202fb815b68c9b0326019400bb484c80a8d05396067a12e414ee266a0a72853a424d012700a8a0a7a02a101d110a3840c66073a4b14353416c9288a40cf1d5982de9258a0cff06b5835d8134e087f42d92316d0cd2866a432f032fc1a0e0cfb13c2026690c6885d802ecbecc82d92ac910cd08669465d019780d0a0d071e7d3d93829d216c91ffe85e9027b0b8e864e20e965592219a10cd2866a465d01978197e0685069b01a981ad606790683834581a4c3d1404db212a07a4485b245b3817e0096284e9427f225bc0c141131462d2647c36e42d990c5c87fe07ff101550b8a05c60607818200c12063a063b01d081d0e076207c701fa81fce8fde540201f71250828350238214e50a748c5b4221219a10cd2866a466b232e80cbc0cbf0330819700cca0671067f81a141a6c0d6b0675819e41a0e0698035d034980d203ed104d381e894d2426fd53c20136109e83f88031a212a017dc0a3702f484c6818aead9e5f0ca11f11c6c8a260360012c51eb693aa64af0b66431721ff81ffc400f45c38171017b605ee063b818f01cf60e7e075d81f080fca07f047ed2a0100fb4a835807f27d90c010539429d211090cd086694335233591974065e065f819840cb80671067f81a141a6c0d6b0675819e41a0e0698035d034980d203ed104d389bf51e7ea784026c213d009500a3702f4818017c3287114713235ec0d800da606db8529009a09054026083b790a203dae0802853a45b32316d0ffc0ffe1fec21298129c0e4f039481d200ef2077a03c001e041e0c8f0f540203be9506a04424334219a50cd48cd6465d01978197e0661032e019c419fe0685069b035ac19d60679068381a600d740d2603480fb44134e0774537ea9e1009e80634451b817a425c411315e7c8db78200211c10b648c5b47ffafef908640866023d023d8564886684334a32e80cbc0d360353035ac1a0e2784026d218d10be20b7a4735a2fb856f414e518b6bf9143dc83e6c500807ca541a811090cd086694335233591974065e065f819840cb80671067f81a141a6c0d6b0675819e41a0e0698035d034980d203ed104d389bf54f0804da431a22fb87c328a86053b8f1b90b6485d67ce104680fdc21e583ff03ff87ea0859403df03f1d0fd0a8041fc38faf8a22bf279e88011c10a748b66462da11090cd086694335233591974065e065f819840cb80671067f81a141a6c0d6b0675819e41a0e0698035d034980d203ed104d389bf51e76a78405d5013d00c68b7ae05f70b331263407024703a11f17c328d7b0360028780e0c0e3605c7a2f3818b4ab26030a83eed27701ea618b68fff5f90217787e4c3d010221219a10cd2866a466b232e80cbc0cbf0330819700ce20cff0342834d80d4c0d6b0675819e41a0e0698035d034980d203f295f0a0fb44134e26fd53c2013690c688abe45f7283683ff017a47db4fc0829cc1ff87e4685e90f89283543ff017a47e7cfbe50e62073a14020a0d40a7284424334219a50cd48cd6465d01978197e0661032e019c419fe0685069b035ac19d60679068381a600d740cfb069301a407db61cda364419f242890f06908008470429ca51147d9667ca7d8a8e9f03ac0a0101d5492841e88014e5088486684334a19a919ac8cba032f032fc0cc2065c0338833fc0d0a0d3606b5833ac0cf20d07034c01ae81a4c06901f688269c4dfaa784026c213697c328a86053b8fb35f3c414e57cde8a770cf93df182643d6685a30651825c829dc099884aa02052f911dff4100108e0853942d92f6217ba43d010221219a10cd2866a466b232e80cbc0cbf0330819700cca06710677033fc0d0a0695069b01a981ad606640675819e41a0e0698035d033ec1a360d2603480fa19288a3cee095da2de914ee0512028a0fa207d1284b90266212a8081484e649fa013587d1c3e4408f90470462da3ffd0b2a0b2f15ad0fae78353cfa1f0a3c1a829ca16c97c728a1e0543029dc7ccebe6f13490269c16f4a784026d2f85018b6863445f70f9cc794cf1ba1ffe8aae173f82d19e82410010b64bd2502052f17016f485f81efd84e98200211c10b648fae02b08f37579f88b671f1f2f95c08f8bdfb0274a2eac4ad213f40815040042382316d1ffebe44020522ab80ad4a5f602b4a18d109140bef0417a135812b609ce4ed6012f05174316d1ffe897a0274af7f82666f1322292308a0ed60f8457b1c1da208008470429ca16c918b6be0e08a489a48134e0b7a53c20f8641f5c05611e6ea18d17c38054643260f87808f889275f10822f820543ffd155c2e5b459d047042393e1a829ca299863d6f84a0a728c5b5f0a018d117dcf3e208e0bdf318b707bc029d2f631127e3b5a7bec0fae1e7e211c10a728c5b47ffaf7ec7bfc063442f90451916740640023e214c42a3414e517de053209d3040042d9225e8175c256908150470462daf7c50b2c0b2f0add04004238214e50b648c5b47ffaf7900814bd25453d814c40a643d3808f90470429ca16c918b68fff45570f17016f485f812b4a2eb809d2928a053d814c808f8863449e4a89b8238214e50a748c5b47ff0126814f405421ed3228e8147e0f7f5603214707b5c07985ed003ddd564886684334a19a91974065e065f819700cf4068503530341c1a4c04e842732f4687a4a05f809813da10a7506684335232e8197e06a606930511523c411c118b6a83542cb02cbdec9413d1972c16c9564886684334a19a91974065e065f81a140d4c0d07067d8f3ac79dc2dea1f5cab2442b7248543344415128d441a60a748f37476b228dd972c10010ffc0ffe03e201f141f9e0fdb577baa010107c04021e88011090cd086694335233591974065e065f819840cca0671067f81a140d2a0d6b0675819e41a0e0698035d034980d20f58a364419f24a2284a1de0d414e57ab49b220cf92511414ee05121e983c1a829d2316d0c5c87fe051b8f5080f40a69204d38279c4f080634464b076b01dbe893f13aa0415118b486c0172d81c780fc08c2618f73d30429ca16c918b68fff453b829ec0a6205320808218d1279205f21d06a19110ad889b645cdbac3862da3ffd7a4a3cfc44bd013a517de13f4031a240410be4f1320b648fff5e3682de9795248aa0a74854c79ff04014238a2238111e11ba080085b244bb812f00814bc5c16f50c5b47ffa17c851f8ba6e258c5a5a1b3c86d04369235ec0d800d86071d0381c0e3805b15e7085b0862da35ac1aec989e08e088f74be50a9a355d04714703a37e82d92ec9c7ffc12e5e3641b01422c2b7d742006500a8d053a45b322e181e7e84f42cc304f62cc30d860e390fff42f8825584db416c979cc04b9093022eac274c16c9097204aa0274a2eac266418b90c588c5a46532698829ca14e90ffc0ffe07ffa3f681fb68fde039e03ad81e0c07c007cf83f1c77fa8a1e053b814f8757e886f02f48f10409ec2daf1e43aa01c0b64a8040221219a10cd2866a465d01978197e0671067f81a141a6c0d6b0675819e41a0e0d261e5489b7d175c0bab07ff013a40fb0bc9a794d05b247ffa17c5740416c918b6a692137ea269c17562784026d213610c6884b144fb3c7582d92316d1ffc0fff45570f1704dbe8bae05d58157909d2058803cf2269c687aa784026d211a478ea18d218b68ffe1e358a01c0884a6fd4334219a51974065e067f834d81ad60d0704d389e100c68b1c80fb1047047ffa2b7915be856602d28245c23e4a0dc7ffc25e80bf013a61ffe85721402011090cd0866a465d032fc0cb80665033881a141ad60d2611cfbc5987ffa17c412bc26da080085b247ffa102978a6897a245704704274af11c789cbc4c77fd05b249158fff862da3ffd17de05f81d640634862da3ffd0be405f1031a22fbd36fc100108e08539462da3ffd0a24051402b90a010088494450334219a578348cba032f04a100cb80665033881a141ad60d0709968133112ac04aa136fa102909cc84e942102135817de05f808a3218d1117c0b3a08f90400423823ffd0ae404424b8b019a10cd28cba032f019700cca0671067f819b019d60d0704d38136909b084c8025501029157c8555056781148122e13f408f90ffe07ffaefe5500aa01208008470429ca16c918b68fff5d5d2eafd10de3b875de622eb816f485f105cb82e58087c86684334a32e80cbc06710677019e81ad60d7606838e8a9136c84e4027281500149c0a4f023e218d1779a857102d284dc0124e86514507020fc2604a01dcaa4ee88500e04704220a4dc00cd08669466b232e80cbc0661033881a140d2a0d6b0336033ac0cf20d07034c01ae80d203ba602b08eec8776011f20a728a4e75a5053942d923ffd0a62128a42a321399175609ae098c8b7a82382ba2875e2128a08f90470429ca29ec500e044149b8019a10cd28cd6465d019780cc20671034281a541ad6066c0675819e41a0e0698035d01a4075e2047c49452ebf5d81c14e51ffc3ac11d922ed95149c3b74421f219a10cd28cba032f019701a6c0d6b068381a60500e3b3f0fb1043e429ca316d0cd08669466b232e80cbc066106b58341c0d2005464272014c9d614100108e0853942d92316d1ffe938f42b88110528c206684334a33591974065e0330819c419dc067a069b035ac1aec0d07034c01a4008f885311d9f81519149e063442fc81694124e8651441f828380bb213020a728c5b47ffa1500767285f276510400462da3ffd136cbb2e136fa25e82036ba1004170eb1031a416c918b68fff45cf015b10c803a100c690b7a491f132882ec04e88238214e51ffe85720220a19a10cd28cd6465d019780cc20671034281a541ad6066c0675819e41a0e0698035281ae80d203af1023e214c4251484e65d7e815847606054644d713df862da3ffd192e063442f9019008a3414e50b648c5b47ffa17e40bf0063445bd217c8149e05561d6205468200214e518b68fff45270eb4975ba13c902a32245d0a64063442f9026d90ad8a1810322210540aaa04fc08a5053942d92316d1ffe8a7b0274a325c0bf0063445bd217c93e3c14e50ac23ac7453d8316d1ffe84e9464b818d10be40b3a228d0539462da4f907ffc19002b6413f0258c9e1031a43ff823ae1f620a748ffe0793227ac5a14e86a0a748ffe07ffa1e7909e82805754f08a608d50fff4437825580be2099b433e233e91974065e067f8341c134e13665b5e3a4f1d0d214e918b68ffe07ffa26ac10de12bb0221219a10cd28cd6451b832e80cbc0661032e019c419dc067a067f8343c1a2e0d3606ab035ac1aec0d0703480269c4f0806345d1903ff874fe1f620b6485d902d206518200211c10a7285b25d372e9bc0a8c8a4e023e21694124e883f025f225fd141c05d80ca33a6818b70539462dae88413dc3a6702a32327dd16411c10a728a47053b0293808f885a50493a2b7d0800853a42d92316d1ffc0bee064d02de90a10277203da210290a68045a1d138edb82d92316d1ffe85de1d0ca21bc088486684334a33591974065e0330819c419fe0d3606b5835d81a0e069004d389e100c68ba2a136fa2eac0bac0ffe1d18ae8403ec411c10a72938f5d160a0482a34316d0ca02b7e0b6485c905cb84d9829d2b43d0d8006d406ef8e52054f414e518b6852402a329a29193e064e0bb505e907ff03c9943cce85229503ffe741a18d21ffc3a0503cf2263dc774316d192e064c15bf053947ffa2ce80a50245e0a728936049b81508a18414e50b648ffe07ffa1f610ae228041cefa1268126c049c053d029fc0a841696476da19c50ce48ce64673a32e80cbc0cbf0330819a00d140691034301a200d04087f44d305db909ccb95a041f025dc12f4e5960a728c5b4220a19a10cd2866a466b232e80cbc0cbf0330819c419dc067a067f81a141ad60ceb068381a600d540d26034802698731e39a61cb4a11c10a728fff5cd4229d80a62047c459d0245d736c09cf42fc09b7d0be09f1a0b648fff5cd7815b10be00b7a45d70abe8200216c91ffe8556020b02de912f4e52a72b41314157d04004238214e50b648c5b47ffa21b82584847c42988e4e509d0b95a04bd020fc0bf20abe536fa249d0c6885c9056d04c1c2b44100108e08539462da3ffd14ee393942742e5680bf205f8031a29b7d0be0397c443704b0972cc11f20d809b5e08008470462da3ffd4bec856c456d02ce80c82047c5cb70249d107e0506098104b802640b8804cec2e7e1af61b220c68853202fc84e8841f981683da227bc0abc8abe536fa16200b940b9713aa027ec28ce1eaa0b648fff4557015587294a3cc16f50fff4334219a51974065e034a81a600ac2056a443713f19714101b8a22899a8238a14e91274e50608e2862e424c0195829c41278487ccdbc23e4100516cc8d7a03830209d098a2e3e7246110608e08fff4220a19a10cd28cd6465d019780cc20671067f81a141ad60698034801af008f889a61c7ea21b82778e436216019a216cc84c404c38e4505c7c12d00be804d2436d236d91af60d7e06dd036fc13541382080287064384a35ec1b0c06da03611757829ca316d0ffc0ffe07ffa297c71fa84e842732325c0cb28c7f0320017e012ee26760ad90539462da3ffd14be04e842a3213990bf205f804bb818d1258426760643832182b64b4280802847147ff0e2906ec0888e044782418120e0484075b2205c081c08fb0240014e9717a8a5a0317210f071a038a7436001b281b760dc606ef838980e3ce30a0c5c843c1c6002c9808dc8d9e4368235ec0d8006c806dd01b841c740ddf021d0ad3863dc38990d8006d0717338b8436001b40714e8b2608dd053a431723ffd158c043c06c781b281bbe0e26038f010e0153c8a6e021d031ed60228bea4dc1043c03620217dc17414e91ffc0fff424d01524152c3890421801c900e500731039a01ce80e788e86049f81c990e6c8571042d376c8200211c108e2853945b3218b91ffc043c1c1322138705c86c006c781b280da80dae0370037181c4c071e1c19839dc0eb40eb603c103dfc0f800f9e07e303f1c68b4b7b0036d236d91db68d7b06bf010a8109e0706070b81c280814865c465da32f90fb08cba032f032fc19d40cef06730e128171ea2e442fe0125008748600425026ea117d40488063da11f10c4c08b70c0b214c03da4100508e08471431723ff81ffe8ac6021e012d00be8060044e322fe809180438463da243d0838049102ea211f1185c0c2f5047053a449f8e09c7058885a0e8b0db70707975c947da1b000da814a4442d0768842d0eda829d23ff81ffeb81442ca01ce41d5e0eff03df03e681f8e87e607eb0deb9127e0eda42b90dd847d7c3ff8701e875807bf0dfcc7e3411c50a748ffe07ffadfed14740730074f01de00f7407c047c303e3c11fc0482049f81da10ae41f865bb087bc87ff0dfd86fe28e8f1bf9878287ff022180eb4b7b01becb7c88238a14e91ffc37df472383a7c1d4c0eb6475d01d8411f60480049f81d153f0c8fff42b90dd8475543ff86f6037cc5bec83dfc1f3cdf56294886d443600de5547dc3ff81ffe87ec03f7039dc1db6857207ff37b282c6271a87ff0df201cee0f7f6f8114a446d321b511af606c0036d0383c6f00a3ee1ffc0fff42b90de250d800db707078a3ed6f0014a403f601fb81f3c0edb43ec2dd85bd4c14e91274bbf60a748ffe07e3a24fc3f703b6a0a728ffe1bc4a1b001afe0db707078a3ed4e3e37951bc0052901db6b7824288028980f6887aa426082598898c100508e2843c024a010840874a1fa43642259c08300d7b06df377387ffa2b18087806d406f509c0d29482b9a6f0014a46ee30da646d3a35ec1afc06e21bbb013414dcc84c202fa1e5c85b3212d0133c51a64dcc85f4138d342942c40d31063a0355c302b0471429d23ff80e78873e023f01204127e0726439b27e190b1cdb220802847147ff010f06e108867021a021a8090a0486039e220581036047e02408c0450d8006c4036601b380da00db70707838d82eb8885f45b322c980c588c5a53228dcc116f605fc04c3031180c4026e644edaae5856ca89660370a16a408b0857a06bd81c085af42d99171eab26025a017d00c2a04580270aad951b7c929a4edb04004238216c91ffe8aae02ab0102916f4897b043f2108110dc045e08f90634460b0b7a823823ffd58ea94aa46a72353d10fc865e065f821b819de0ce6023e222f8c0b43ff86df2ad0f43600377c1c0e10691b7f23f1d164cb33268dcb4781a402b29d68a41c2608e2862e5b73214800a420a460834a1bb91bbc8ddf46bd835f80d8006e106df836dc51f692b00f0221fa8238a14e50c5c8ffe07ffada390b28059802cc81ce41d5e0eff03df03e681f8e87e607eb018d81db4849c02b9021686d8a8db743600381c5998858807d7a89750a7285161169b4e6829ca16c91ffeb45a5b54214580b1c34d9441f087e912ce04d0426083d9d08b8046c466da19c144dc8cba0663015580d4c0d6b06b502de927ce13bc030e0629829ca3ffd44ba0b5e4381238191c0e870446bd835f80d8006c10370838680d880e361a5c0389c1eceac20028803ebd1f768b1b02aa8b1602af414e51ffc346e44270d1e06c9c33d71b3ca12701db68ecf03b601d100e4a16964338a32e80d22344142c80b96cb354d9780ed8074407ff0d9781d8c0edb476781c940ed207700767214e51ffe8c4f1a20a16400b102f004b352bc090aaa055e4b8b214f065b8846030a70400429ca16c91ffc362544a3812941c9c0746077f01e096c9c077642880d4390b1cd8e20802853a45b3213040a68113144b3812d043f484211172235ec0ddc0711054f21378136e09be1808a18010d8005fc252908bb6c5f0539462da14f014fc050844fda30d80c1818d20a72846c466da337919740cbf068b819a8141e853c0883053947ffa2b18087835a64383238391c1e87084384a35ec1afc06c00360836181b9c06ee037a01b241b3606e2037501c784e0686e6036102b996bc436001af8ad3910e5c866a4288032fc19bc0b172b3104004238214e508120887022203adc1d7e0754474da144008d4b5f242c722939a5a344182382316d580c35e842cb02cbc1f5cac8c1a4fb4419ad735db829ca19c928b0865e029e2ad28200a11c56112a5735aed01088092a233a162ed7520802843c1844a95cd08cc04220875350e429ca1458586635cd5add232e9addc10010802b5bb465d019700814a64a420a019a943f48cbf02610108819bc262618448236908983d1a0cd0992a08008470432e019c40814a64a4335232fc19bc046c446d222d9385c100108e0853942d923ff81ffe855002a8b5918200211c10a7285b247ff03ffd690086c006bf81b940dd00dd6037e038586af6855002a8839980ea207b803e603e796a1c851602c7015790d2286924693a32e80cbc0661033881a6019be046c446d2116461120f5f445b011f110dcc8426aae07541ab8039ac1f5c05395ab7a14580a200a261a87262f82c434418200a97c86abc883e0413a259c106c26e642fa017516ac487d907dbac739a870d0e50c28057e164f35591a87138f87ffa21ac086cc5260fb20fb769b30539462da3ff86a3234fb46330319c1cf40eb703f62d4390a2c058e162c0b0cda94410010a728fff4220a29f86a82b51a302b0400423823ffd2edc17b01a98a32e80cb806710205211f1155c044a02b52236927561a6208e08ffe07ffa336c1a5e06a4046d22b5909142cee08008fff42af22ab84e143310020529ca00cb88f56465d089bc19b615981ed508b64dcb05b2462da3ff80c0806050318818c80e820ebf03f72d43444bad0e60a72851602c70b19458b0046c5619810011ffe855e4557010294e143310045d89ca01edca26f1eb504004200a11c10a72b4d8428b0163845a6229302362111069c834e15603020f808b8082744b38134109820f6616238b16055fc100108e0843110fd0470462dab01869b285950597823a811dcb23a5b9ab1d60a728ffe1a20a162069680e7703ad03dfc1f8c34c416e68bbfc1ffe855e45570406d4e14331013940d0ad317c10050a728ffe041f0209d12ce04d044b7813040f688510022e2c5c829d213040a68340222630400423821620691834961a558d28d110e22742e030400423823ffd0862087e42c8019a934a639ba580c349f13850c740c0ac11c118b685950597823a811dc2c7e02c8076b87dd414e544c8051005130cdc866ac0590112eab00544de1ea20802853a441f0209d12ce041902682130409f22c335985214a8503c3898689485fc04c30180122628bea04df2842829d218b90db48db746bd81b000dc20706071d03899a31c14e90c5ca8fb4360037181c4c071e1a2d21b691af607061a25217f0130c060045f50417950848c7b429b2bbc8200a134509a4975c42610259c0e12882746c306c29416ab21854385a5950080671465d01a45239c1b801bbe0e26038f2940829ca1444144e0ece5137876686278d0e4687ab2e568290ffe076dab4350d80b43e0a728ffe07ffa11a009383414073b81d680f040f7f07cf03f180ae4085a68530b17045db200829ca3ff85a1a86c006bf836dc1c1e0e36147da18b10c32264503da21440162e31d0045d8b0cc4db6046c494cb1f68238214e5660e884e02bf0cf5c68028936049b812701d8c0ecf03b601d100e4a0769023e2cae16f8412d1364c11c10a728fff59ec03b181d9e076c03a201c940ed2077003b703b5965c6849102390cf850a7833d64360036dc1c1e0e3619ea018b11daea64502aa8162430a6b2dc422f0ece8b8b011050cd08cba0a458b96c4cde8ed7436033d499a633c882b90fff836a01c014e2c1b101c6c2b26462d218b1184c062017052bce856fe0e3a494aac2099c20cc38676e07c907d703ddc64988b17045bb2008200219a10cd48cba065f8197019bc149e08150470458b8ce886762847a0475b24c8200216c918b6ac061926222dc168e046c59c32336d0aa40606065d064301a7615d20800847042d92316d1ffe859502cb02cb8165e073803e6023a811dc3386445d0b1f80abc8abf455701558200c840a465d032ed6646865e05d5834dc56dc11b125622c1a0a728fff42a0829dc0a7c051005130899066ac335859b6221b866de33720b8b0cdc13b5c26130f510e9b5137874c8ae58470845b8605966181106088486684334a19a91974065e065f819c419dc0ceb0693076b84c26074c03d4011c1162e3354023e222dcc0b41ec544de3d3a1cb4a26f0e5d04704473858bc4c2607a507ab03d683c5a729e08008470429ca16c91ffe89460252839380e8c0eef077f03c1c0b6c05b803be215c8162e3323465d019c419dc332f023e221b86654b31c0288028984c263baa0a728b47045b8605914cc487608e0b310198e011f11df6b31f11a98eea83ff01a441aae0bc7157f0539429282259395411c10a728fff42aa85bb9197e066a0673019d80884847c453f162f8c0aa22dcac9411c108f0c6620cd08cba19dd05394288028987a34a3ed0d8006d40370037181bbe070007038386c1c4c071e072309f8c65e8b20f0268a13490984096743f5053a43172b7b44c828a9e452d031ed17f40b4f0300232b9137c2bc2426928a6c3834b8e85642ca2a0ed232b802bf0cb104cde86c0196d2b2482c489d997b5c100108e08fff4334219a50cd48cba032f032fc0cb806710332034985cb6040a423e2ca3508280aae0254098b1089c20be0a74862e441f087e9564889670334219a919740cbf033283499953c11c10a74862e47ffa21b82edc847c441f019c50ce4a1fa465d0197812ce06910333015f85cb60ed75946a1b000da80dc606ef81c001c0e0e26038f039185bda2746454f2296818f68bfa05a78180116bc89ba1296846911d9c896f292f0b66537322ded647cb8e9938c14e50b648c5b47ffa15f864e20769076b21dc00edc07644278821bc08849422033424bbd197405f202f8834d81ad6063458e40b7a829d218b908782d0f436001b281b760dc606ef81c000e3c2ded026a02a7964b88c6a05fd0ae692348abf70261043a8317231ed566e0c8e13b78c5a8200214e51ffe84f1026c21369082a0bdf048ba2cd80acc9dee0800847042d923ffd10b4057219142102008620866073d0239c1cd6ab244334219a50cd48cba032f032fc1a6c069806930c8c057fc8b17056f22eac55fc16c91ffe855602b5297d80b9222ce458d85608200216c96406855002a881010101c0b6b05b782c5c08e08fff42af25bb90d228d27465f832e80cc2069908032337c10dc08da42450569836d236d91b6e8d7b06bf01b000e0c0e3a0390836fc1bbe0e264fdf0b17138d222e808d88cdb466fa32e80cc20d3b03510349c1ab4181330090b66433d0345c142c896f04bfa134117545d621a4c06ac05e38abe820023ffd0ae431e4420401d04638c39ae0800853942d92c68463ac8550040702dbc0f1c8b170278815794d668a4e46ef053958e80110909e2079618d50f1f8334219a919740cbf032e019c419bc0b1758230bee05a30adf8200211c10a728c5b58dc210c408640866073d01ca9564884f103342a40c334c11c10a72b1a118d5213c4088297160334232e80ce2047c452709aa44d2476b21ffe8f27058b8b1600abc990c0557015582e00ac9208e08fff443709fdd08f88671458ba36885bd2155896ac100108e08fff42048221c08880445022303adc1d7e040603aa215c46302885a029ca3ffd62fe046a43a4a337909e2086f24d70744571d2b48829ca16c962d8a82d12930c56d0e888e9b4435811a919b68cde465d032fc1a2e066a0221214f04b1c9d060b64ab2103a2211a9162e0cdb466fa32e80cc206a203530349c160e8abf42af21758172c2dea505a07444235219b90cbc06a018a8a1b004c1e8b4e5f4d0fff471b0ba7c18b48eab430501554163615e208008539429d23ff80814976e432e232ed0cc08491049b032e80cbc066103340336c0cf0068a0348833bc1a6e06890220a277c09e004f2029e029f80a822f2e18880c3ec0e780eb6078301f001f3e0fc703cf23c990bd20a37188c898e50d80271f076da22dd845c3ff85dfa0edb445b860583ec418b90e3c0e4617d10c7b8238a14e916cc862e45ed82f7818ee063c073f03aec0f2885e913de21c450e248d7b06bf036981b7e090f4296159798710c3490b1030f343e522c98302c88b70ed5053a451bb0eb85ad852910da898e743600383c9dfc2c980b202f0c42f48c39516b6c0da442c0abf56b607658200a14e916cc84a604a701ca40e90077a03c081dd11dcc85e9051b84b8809a092064c730401429d22d9961428aa60553815501cd40ea707bb01f381034081f05bf017041e6c8f1e42f4828dc0f94b0bb449f87ee03b5498e50d8006d006db837581c6c0c5a4305098140ed49816422c811b9089208bf04f781ec109fc04c1139f21e990a02134208e2890f4ffda42e0862414e9610e0faf051b8c2280f780f374755017a40e6c0f1f531ca1b001b6e0e0f071b041500c588ed6532281ec5116c0b1708d92ef90a75226f027c273e829d2c0ac146e30361840817a5840439d97f94100508e2b07244478241c1d2e874a518009c0d0b6086c002d101b405e9c249e08e2862e421e0c1650a400521052301cc81e3687994834a1bb91bbc8ddf46bd835f80d8006e106df81b101b6e28fb482a078102560217e0802847145b32c12d10d4072c472b26c594e0690b803600383c1c6c30420c5910344360035fc607e0f175180041200b60a1950ecb2f3a0a1f86b1c5c7c412060709816422c822d85f4289ef5eeb076457ab9816829d21524152c093e049f87e185fea0eda039301d14356a1d9608028471429d2c03d0868086a02428121808fc072c472b217a4146e301942a482a58127e1f860e4d30114360036dc1c1e0e360316299145c62397a0a74a6d40c5d0471429d218b95fe42fca429001484148c08fe078da1e650bd20a3717fa841a50ddc8dde46efa35ec1afc06c0036401b841b1c0dbf06db9e4f829d224fc3f0c1da208e2853a431721d6411fe0636079da1e490bd20a3717f10b3310a920a96049f87e1876d41c091c0c8e074382235ec1afc06c0036081b840e0c0e1a0362036dc1c6c271f147da389c0c588eda5610099141f768f67458daf76829d2be5c5f148a3702f4810f05f780e97043ba1b29302c86c0082a022dc3b2c100508e2843c17d4a2238111e0817020701d29087486c84364a35ec1afc0d8706cf01b681c1c046e43e11816422c815f97d0c14e91c8c2790453701884a2e422dc5eae2f5c5687a9dbc117e06c0031621e310c44ae360a748549054b01530127c093f0fc302d5c0ec887450a52217a4387c7c5a0a748b6657b283a5c0bd20a3717b52605908b208b7045f816240eca8f2f43ce29dbc4ebe062c462d2311ca3cc22d8236438d84d2e862c462d217200c2a06240305012c013f63d1a5b562afe302c847047ffa24984528157a0a7485e9051b8605908b22f4917a70bd6c116e2f570ec92e3a1687a1b005734ae364c7286c006db8383c1c6c2d0f031629914117e3b3a080284714447011b8116e1d160c5c8d9e436821b491af606c006c301c181c740e0707130ae680e38276d571d2b9a4f21062e4388a1c491c4e8d7b06bf01b041c740dfb037801c105c2a31ee08e2853a45b3218b91ffc05c502e30303c0c10063a063b03a1c0ec40fde43d123cb90bd20a37062b2b6790e328e3646bd81b001b4c0ddf0487a52900a580a9e43ee214d01ede88b6302d053a4593016405e0418b142a482a580a9818cf449f1f8685ad8888876b46ad4c58c1440144c98be08e2853a424f0424938fc24fc3f703b5a0a7487fe07ff03f981fce0e7f03a001d781d7c0f0f03e201f141f4e07d407e781fa01fbe07f007eda28dc0800853a573ea277c1534280417690b8a00814ae3017672ac910cd08cba033885a580bbc95a608008fff421b0b8a0205410010a72853a43ff03ffd13ce09ea03d021e555c50086f020524dd1564886684334a19a91974065e065f819c41a6c0d6b06758341c0d300d260b4b0ba71155e2676420b020b80fc08baa02fc0ac990d8006d407038ba8820208a4e099709b68238a12444f8a243e16cca69745bdab269748ae9382d92316d1ffe85f102f902de90c688bef15bf0abe57450adf862da3ffd168e0b460808218d11674a26e0a7285b2462da3ffd0bf20bab031a22de90be00a4f05cb89b682d92175855f410010a72853a43ff03ffd5c0e07a042780b8a00814843617180b9750934093f0a5223b7d1b4c86d446d5a35ec0d800d86038c8383c1c7e2e34062d218b15c1407e042c51753971fa177972d41624c09c18b90ffc0fff4563010f056488668465d019c42d2c0aae0af722c5c0b120edf43f0241510d800dea070381c7815ce05b142d828e210b3c065618f72b244334232e80ce216964ad31054494c2db386bd831ed0e0c0620171f0b6642f4017985c7c22fcc0b414e50ffc0fff42c402c98155c0edf424e15ee832e232f919740cbf03340339824f816964db10539453b8132826fa42b60b121582473e3ffe0b64899a44cda12e48d2c91e0220c14e90c5c8fff4563029b8194c0620054f22d79564c052c0b43062e461306b2159342d990ffc0fff56fb217780bd005e605c7a383d0d8006d40a520b7650b10059003f0215556df414e55bd489360b4b25db96f8435ec6cf419c5197406685649053a429b029b95c6c1ff85bbc858816f102c5c1dbe905443602dd9829d21ff8127e0b171dbf07fe16e583b7d5b9a2dd626e90fff4563010f16e1c14e51ffe990c02af21558155c17000220a150538d410015b763ffe0a748fff4563010f0127e0b26082a21b000da80dea070381c7815ceb6ca08008fff42b021a451a4c8cba065f819700cd4040a421b2b2493cea7a08238a14e95ae218ba0ffc0ffe09b98b4287edc14e90ffc0ffe16cf0b6251cfc0ebb03f823f691dbca7bc449f82c993ecc10050a748b66431723ff8181e0608074381d881fbc8771462b224fc164c0e3753b7a9d510d820422026101b70268c11c50a74862e43ff03ff81ffe8ac6021e0b5b00e800ebe03e281fa01fb68edf449f82c9820a886c0036a037a81c0e071e0573816c50b60a388429b029b880ecb5a00e8a0726168bacb187ffab2e008028471429d218b91ffc043c16a222238111e09060483812101d6c840e0240024fc08dc8d9e436821b491af606c006c301b200e0c0e3a0703838980e38043a062d29db457342b8b18f704004200a11c50a7485b2431721ff81ffc0fff568c210d010d40485024301cf1127e055e42ab01554155c0e6f42052197119768660465d019780cc20d5706a3034f8178e857405d501758564c85824360016881b8c0e07038f02d79567049ce5a1e86c0036a0377c1bd40e07070d838980e3cb4261afe2ca751f70dea071301c796644196829d43ff859742cf9076da1da01db414a40200214e51ffe857e1337815790ec88aae027892ad8200214e50a7485b243ff03ffd5990893f08348b3300abc855602aa82ab80814865c465da19811974065e0330819a01aae0d46069f011054c940bc742ba013c40f2085d6031721609160e85a2022c89e4116bca76f063502fe8167c269e55dd0c5a8238a18b90b30059916bd062e47ff03ffd158c043c03e003f1c15cc27030301230190bf80bfa09491b2187ffab2d130220ffe02c902c983ef43ff81ffeaca91db70ffe07ffa35fc51f6aca7076da4dcc594c85900c088ed7882004018200214e50a7487fe07ff03ffd0abc855602aa82ab80814865c465d019a01aae044145e3a13c417542c8f482a29c7c127e3c9a564c3b5e0b1c22d359010401441f0209d0adc841a034e244c5197e096f0260833383bc43d9a58fc2480157f0fff4348a1a491974065e080321a60086c0aae0ad30abf45df27388200a20f8104e841a0898a13040f62845c1149846c87ffa1554473015821ffea294157d0539466f219c1197e0cc60335035a8088285440c51046c42102336d1974199608008fff4348a34991a4e8cba065f819840cb8067103350337c08d8ac490c43040a82382b0d47ffc100108e08fff49f3a1a991a9e86a8465d032fc198c0cdb0348833980cc4046c42af22ab80814845a09092b248200a20f81174082742362106819b69131465d025bc961c1a991a9e86a8465d032fc198c0cdb067301989608c31690c58840145b323ffd158c043c1593218500bf80bba13732180108342c0917d7046c446d2100108e088b7045d011f10894102a09b8085f421089db8238214e511ee0ecf424e25f287b301ec53a621eca0800847042d9210c40e8213755649247156490471429d23ffd158c08fa024a824bc08722ba315f0a35ec1b3c0dd70377037e80e04046e454f22d790b42ab210457052e8200a14e916cc8fff4563035e81bd6070603908209d15d60cae55dda367d0da08d7e036001be01bf60e1a06ef8381c1c4c0a9e45af218010b42845615e1217400ba22bea16cc8fff456302e3d17d68bba04dd11a49400840185b323ffd158c05d0030a018010e248e2746bf01b041bf6070402d08b5e87ffa2b181b3c0dfa038101c6408dc8b5e462d215e82d0c10050dc286e246bd835f81b3c06be046f27958237436ec1b8c0ddf07132b4e8317237f91bfe8d7b06bf01c080e220e3b15c60c7b83802b3b862d22d990c5c861203230191416bc860042d4a17f01bfe8b8f46bf0e0e8370a1b891b8e8d7b06bf01b040e0413b20380a63a8317236781bae07190237231690a040c8e0a5d0702438221c151af606c106c3036e81c4e06f1569d040142372237d0844233e1ffe886f5043053a55ab02a791bbc86f146bf036182764070516bd0471429d218b90c920a5b05af241ac487c12405af414e917f40a6e159c2180123ec2a7a0800847043ff01024088804460477811e40ea40eb703af23afc11ccacd20b529e4218b48c8e153d28390a75047153c8224b82d4c3ffd5656886f03a4a17a5590c243d091c11ba1a2c865e0d2505e903aa2abf056182b210e930b6647079916829ca21fd150e21fa0a749054436001b500dc00dc606ef81c001c0e0e26038f0990555aa053613af82a79528085fc04c3018011374276a0a728c5b4278821fd0cd08669465d0197819fe0d360351035781ad60d0704d38a3f545bc100108e0853943ff03ff8109c085702148a998549485de055d0157055a284440223023bc08f0075203ad21d7951f686c0036a036ec1b8c0ddf03800381c1c4c071e02bf02c9853beaad503a4a135009e2288e51350471429d2a799320c1a3050b411c10a728c5b43ff03ff80afc2aaa428f028f8147e0e5f03dc83dfd0f88847613ffa401951f68cbb465d01b000cbc0668036a037181bbe0700071301c781c8c068c05930aab01e34a98442a081508220414e509e2a18e08008470429ca1ff854ea8b261544a10c810cc0e67073faa3ed4f8429df436001b801bbe07000703838980e3c2a920395213c543fc11c51ffea64154a8a24b819740b5e469782cd82b4c11c10a7287fe13ffaa149197c84f10543814f0197e29c446730116453ea047c446f21e55092206d043602a2b829ca1ff81ffc0fff4563010f01fb68f9f14832a3ed09e206c00793237a815cc9c0e08028470429ca14e916cc87fe02530253c1c9e0e8e03bc83c3d2cd2904e5429236d91b6e8cbe4278835f80d800cbf0773236fc19cc047c42488984082f414e50ffc0ffe07ffa2b180878291a14d322a1c0a780541151aa2c981fb68f9f07932a3ed0d800dea0573017a5381c1ff81ffc2a2107eda39dc0eb40f7f07cf8a77d08b2a71208e28fff4563010f00da80dea070384179121e8ae72501047043ff03ffd158c043c02bf0a6ec54060e7f03af01e5520a4a9c4465f21164197e08de4673036790da0847c46bd81b0009220da606ff037a81c0e0ae74e5d0a5b153d0471429d217a453ea875203a4aa3ed4f8429df4360037181bbe0e26038f29e78238a14e953ae28fb53e101b001b8c0ddf071301c7853be845914e221ca94fac8536049701254153ca7905366a26e920ac23794ebe0d9e4368a35ec0d820d7a036e28f582382399c1e3ca7ff54e2232f908b20cbf046f233981b3c86d0423e235ec0d80049106d3037f81c0e990608e0a7ff465da32f90cbc0cbf067783398302c11f208e08c5b43ff028f81cbe074e03dc81f111e34a7ff547da32ed0d80065e036a037181bbe0e26038f039180d18a61608e08539462da1ff81ffc28f8148f8a5cd0a3c0a3e072f81d381efe87c4423b03c69200ca7ff547da32e8197686c00334019780da80dc606ef838980e3c0e46022021a300a8405e9029d218b94fac8536054f2296818f68bfa05a7832b90c00861904dd0276912de04c1028407ae8200211c10a74862e43ff03ffd520ca93d1429221981cfe872a547da1b000da806e006ef8381c1c4c071e14a8a32e81a5e05e913eb214d8153c8a5a063da2fe8169e060045af22f7c96a41ff81a6c0d5e056f215b9168c0bf645d50a5010e0c870946bd836181b3c06da0361017a481f42d99277e27e3171f0471429d22d990c5c87fe03af21d250bd228fb53e101b000dc00dc606ef838980e3c27d653f1814d8153c8a5a063da2fe80c0089ba1366a2769092a098613af8b8f82c40a41d08e08ffe14888fff8238214e51ffc0fff44d5813c451e485881483a397c0e9c0f7f423b040190b220cba07bd21a440aaa2aee164c0ffe073b81d69429432e80cbc0d3606b58341c0adca78405a3063486bf836dc1c1ea3d61cce075203dca8528200a2d99277e5d8a08e08c5b43ff03ff851be8a3f072f81d380f720f7f43e2211d8200c8cba13ba81c001c4c057e02f4a8638200211c118b687fe07ff015f8511028524222011180ea4075a43af217a420a886c006dd837180e000e07071301350511c289a455b8a2d119740cff069b035781ad609a7145ba1688168c28a2431a21a694f088cc60d0905b2462da1ff9452c16c918b687fe06978a18d134e86804341219780cc20d3706af835bc514485a2056fa161119348bde18b68fff53c822d79192c0b36031a217c82b6410050a748b074583218640b44062c53c829d514ede8a6e021311a48351235191974065e1431a1a004d3c100108e087fe07ff010c810cc0e67073ba39fd0a748b6642f4841510d800dbb06e301c001c0e0e1b07130135050c68cba069b02b790adc85f602d1018014f208b5e453704691260484c202e809d5062d411c54fe8a7fc425402f7c09a48600436d21b7117f40d7b036089e411af406d102d4a24b939dca0953ffc100508e286da436e235ec0d820d7a036889ced11be88c702321269864b02fb826309e420a748ddf4a7f0d3615bd0539462da305818360634429492c885fd029b827742af90ac82b7a2d2c86714673232e8197e0668065f09ffc43fc9e7420a886c003700377c1c4c071e072327ef832e2a03865f41f7927701eaa503096964338a339919740cbf0334032f8260a21fe088092bb4334247d4982c1b71213c237e149c065142d2847c86bd8d7a865d032fc0cd00ce60b4b04408663019893ffc3ff81ffe85710fb10fff4a11221b8a2bc2379083211ba08008429042b840a829ca19a01a0c0440453f84da87ffa21bc0f1c5dba0a72866806830110114fe13620a748b66431729f8c171e85fc030022fa818f6905e4537016a13ebc14e90c5c85f4025a0180117f40c7b452d02a7913ac42ea24c241524f3a4efe0c4a32ba08e2853a5307a4179121e891e05f502468153c8600446fa275c0da284d1436086dc859d015582b642cf815be85a216bd0da6436a235ec0d8006da0b34905485b3218b917b605ee0c01053a45b322e3d0bf827ad430021351137409bb054f214d9307c14e9087805fc04c30276913b684d1429b010e90db88464036081b4531449db54ea884644edf047143832383d4ebea78546bd81b00118e085e06cf01b50121e88a711bf0471429d218b90da80e07038f02d7918f68b3f0840a14d8487c9e00200c14e51ffe8a4f02f904da8384a9d7d1b0c04640361082787038389816bc860042d1017d856dc1b001c1e13bf20a90fff42f88257826cc1c714b269d5216cc862e431623169188c06210f318b8f820021a451a4c8cba065f819700cd49c120e0c870946bd836181b3c06c24e77062e4316216140c42126c16bd0401438ca38dd0e388d7b0360836181af406dc03690209d10bc40fa118e0b4e161d047143172243d20bc85a04c77067a068b825fc507c14e909820534143504015314040fc46f410011ffea6fa42f084f9d0d508cc6033101029086c98da08e2862e482f25994487c2369273627ea08e0865c465f232e8197e0cdb067302369112c11f208028d7f06db8383c20805d72080084705385021f90cd0866a465d032fc0cb80671066f0102908d888da445b8112823e410011ffe84360bb721029116e87f2310e102a0c5c8e26038f01809180c8bfa2797053942d929a0c7ffc14e50b648c5b47ffa922816f4855602b021a451a4e9716465d019840a880d6b035a018a90c528c16030d063493710b668236210d824c6336e1b6e0e0f4bf709d60c0105b247ff01fb00fdc2dea0a72853c029805db8221437a81c4c0ae60c0506e006e30377c0e3c26cd4547029b8bb4c14e90c5c84ee52b68a9e8200a14e916cc8db7070784150171e975c42fe0261809a0896710fd2108445c88d7b037701c44153c89be0c010672432f068c829ca16c91ffe84f10437811090cd48cbf0b77216d1349414e50b648c5b47ffa2f5817b40f274278821bc09b4939c0883062e4981098100c008c5a45fd0191863dc2d991c1e0e3605c7a3118316414e51ffe84f10437817c408848668533d8669829ca16c91ffc0fff43f601fb81e4c84f104378508808848b7a4334219a50be20cba032f033fc1a0e09a74797040042d923ffd0cb806a60205215605bd410010802853a45b3218b90da80dc606ef81c001c0e0e26038f039184c722641429b02a7914b40c7b45fd02d3c0c00860242fa026e837e811a445c7a13080e12887e46c3019a10d840cba0413a1970839c98e443f43ffd0b2005550efd08bb0a150b6642608311c2eb0134208e2862e4487a983d20bc891f0635016a45af421ac2edc84914c1f05b245bd21a9919748c660be00b3a0ad9124e0ad90ffe03da289bc3d541c9843f4876642612626821708de83288634829d225982fa48536029d287e9098404d046db236dd1afc06c006df8377c1c4c105e45f5029684c0e428e44de23530f650b3b0ad10a5a2147053a43700377c1c4c105e45f50296809c4860044eb0a9e8234217385b321c651c6c8d7b036001c181c4c0b8f42fe060085c7a261826843ffd166e0c1e0c890c5b47ffa15a90c8415a608e08539429d2316d0ffc0ffe051d028ec0a3c0a3e051f81cc41d3e0eef03bc81ee00f7207be07bfa1f040f8407c443e303e3808e80476062f818c0196e23790767a24fc4734857007bba91ed13be04f00278813c80a88054103cc23c69146c24cc0593017a420a886c006ef81c001c0e0e4612b2096404ad8a5b50803232e80d2293720ffc0fff421b02ab84b508cba066381a441a5e06a406ab81579489c2f1e0b6486a605bd217240b940b9702bf0842c0a748fff468b01a6013f6056c47a3a2cd80a540b5e454f214d814dc16a61b0c042e036908de82d922d9d2c64283d0bb214261ffea56c528c232e819ae0678034501a440d60257f12bea1579086c911a1ffe8aae488b07fe07ff03ffd0d220d2f03520356c0abc8be602c4a35d829d218b909820534054f2277914b479824ad21006465d252c87ffa10d8155c087e48300abe8200216c91ffe883e0201094944a588cba03328345c1a6c25370316231690c32060a129ea2d9c4a840f4752a2219780cd20692043f22afd157c856502b722b7915fe05d808410679068b2301829d214a8184e0a9e429b105e890ea168816bca52d03d721180284c10050e328e3746bd81b041af40706036e0209d10bc5d724a2014ea19ae0678034501a440d602445157d226f46b905b2528722d9c4a308cba066b819e00d140691035809109488a05890abd053a468b834d847caa36002d101eb916bc85340a2e908182d921ff81ffea4ed4348a1a491a4c8cba032f032fc1a6c06a606af019b00cf20d16035001ac40cd40b7a45fb0911410fc85ca05cb82b79159c09fb07a3a227c46a60f7a42c4857982d923ffd49b88cba0332819e81a2e0d36035308f9516f4855602af22bf815fe04204284897e82d921ff819ae067803450355c0d60244505e3a15790b940b9702c4827ec1ef4a3531e8f07fe07ffa9291497293e745df01a991a9c8cba032f019a00d220d3706af821f917ec0ade42b282c582af44f810d228d27465d019840cca067a069b034ec0d440d5e035a02c584730062942ba030dc187422fb44bf01604210416c91ffc0fff458b08b4c4900248a0a5521a450d248d27465d019780cc21006434c01a940d6804360557018a50c54a398061b82cec45442dea08008fff435321aa119740cc60348819880ac08aae0815040047ffa4f9d0d508cc646cd1716123b091c91a143ffd473e50da143c114912392470858b14aa8220a2c59169c1001164c23c002f4841510d800e07071301c7848a02456420101579088286684334a32e80cbc0685069b01a980cd806790683834580d628f621ffe84414334232e8200c8aae0abd241411b8243f82d923ff81ffe8b9702e4820bd0ad88aee1677058948850fff42aa815581ef48450030823c987ffa11050cd08669465d019780cf40685069b040190cc8066c034c010d8155c0abe429ca16c91ffea421427322eb816f484c045cb81724143e082f42b622bb8228c18b91ffe879851f2a168816bc8589059b03de90ad8859e05ef9e6185fd06008200216c91ffe84020220a19a10cd2866a465d01978197e0665033d01a141a6c06a60336019e41a0e0d1603588346c47b00abe51f903c6910de04d845cb82de9175c0bab021022bfc56fc14e50b64a3e203cc28f9515fe0589021023de9175c235304bf2287c7a3c16c915be8bab243b05b24273225dc12f40a2e45bd21728172e09fe42c4845082d923ffd0aaa055607bd211400c200b7a51e288f2c4792079844bd04e687ffa21bc26d43c690960235304ff0f4787ffa2f7c0ac8060042fb0ade8200214e50b648fff428908e75088286684334a19a91974065e065f819941a6c06a6033c8341c19f6144511d0a1008157c855605bd2527d2f38886f026d22bfc0ac815ba1ffe900645570abe8a228abf855fa11052564511622928e2e0abc85b24348a349d19740661035301ad027ce062a4314a306890a48e10238c195880ec14e90a380b26470d108145a792208238a17a420a8904b43600381c0b62a37b0b6105b142d8240d109300b4f2103046811b18f7787ffa1a451a4c8cba065f840190cd448b208008fff435321aa119740cc6033401988916c32e819b64a720cc4040a421b087e87ffa15c4162e8ce60b648bae02eb0508859d856c829d214d009820624031621c651af606e40374944d829d214a812cc06161137831690e32871a46bd835f80dc80dcf027c850482d8216c5169c05a624f7053943ff03ff808828cd6433081a400d7806590a8d0539514688cd50a8278ba0a7484f6029d23ffd45ce1fb8118c210d8146e0fff455708ca043fe11b20a72855e4693a5c590cc204f002788337c0f308f1a446d211301e8ea26f4539065e459d066810fd053942d923ffd45eca265465d0335c19b60678034501a440d601715446d213c409e408a65181215580ac08b9702e509fb8308012c04fdc1c1134d2107b43608389cd63c16c90ffc0adf42c122ebc5fb414e508d88cdb466f2337d19740cbf0330834ec0d44066a069383568088284f230092293023628b7c46d42d990dc2070605c7a17f0dd4c8a8509f40400516c82299082c8b2619ae866c465d019780d4c0692295506684335232e8197e06a629570ffe07ffa1a600d4a0b3b0ad3053942d928ae90abc8b6705df01a491a4e9716432f019840a8806b1035a01844315410010a7285b247ff03ffd086c041602af21a450d248d274b8b232e80cbc066102a201a980d3006a5035a02de927ce0b3b0315217302b643d1d08982265465d01a4514d422ec3d7435ec36d41001295486a84663019881174102a0aca15ba19b68cdf465d019840d4c0d2729550539429d287b913be04f00278815040f308f1a451b814e944f285490a5221b510d800e0f09df8639d16b67d2644e007ae513783d1d113608da466fa19841a4e76ba30325662443614ea19b68cdf465d019840d4c0d2709f38560844d8183827f422e8803414e50a748a1e0288028980f5ca21b1e8f0470429ca16200b2022494777811d008ec0f7a4ed7234991a4e8cbf0330819a819be224b42a084418236222e8bdbc11c10a72a235477da1df13b5c86914349234991974065e065f819c419d6066a0220a29f831ec962f045b847c820028889101c0f964ed721a491a4c865e065f833ac0cd407c9429ca110514fc05410c7b258bc116e5ede1ffea1e6110b01f640fac8555110c96df8260814d0be9414e50a82190330350539429d287bd09e004f10279015043218079c43c826041116e08ba045d85db80f6497c74260814d02fa40f4f444b0236919bc8cbf0335087e832e24a64236410050878082746bd21b091af60d8606c381b680e12085f2eb921ea4220a19a9197e0d263b5d16df47ffa2ab80aac5c16146e14ea08028b66454f82a98154e0554073381d481d4e0ef603dc83e6c0f9c07d207d582068103e0b7e02e087e280a748a37029ca3ffd42e60f1e4278821bc0ae404424334219a519ac8cba032f019840ce20cff06b5833ac0cf20d07034c01a400bd21b2210d6a1f29403e0c5a438d235f80df01d3107cba167857b41f2908e08471429ca316d0c5c8fff50bd235ec1b4c0e3a063da32580c6885f2052781369136c89a750c0811f10922053110ca090f82d114e6829ca14e9417021894288028980f6087a643110295828d818b20a728c5b47ffa15190c80056c4e9882c5cf16c3ffd1674056c448ba2ab80aac08960963043c06c3836bc0db40719042f87e3862d417a50b743ffd086c086e0a2b944e87ffa15c8410e209c03e5211c50a72853a421e08425148e0a8e0296014a80f4c8a26109ea85211af606c806d301b580e42090f50a6032b917f40f36443b02c5c09e004994220a1164ac9418880f608b170c8620ce8317210f01b0e06da038881c6410be062c432901801137c134a08e08471429ca18b908780c7b471d238ed1c7e8d7b06bf036181b0e06da038101c641bec0e2f06d58217c16bc862c4487a2cd80c3204911088011f10ce28672465d019780cd0068c0220a13c00a780f364268a130412de07b046272285908b22c3a1ffe886e044b0245d19d6865e0334887e8238a14e90c5c8fff4563082c1419a20e7054f283b91af60dfa038101c6416bc862c42d0a329c18f6927b471da125814d40d7e06fb038bc161c313a08e2853a4317236981c74090f45378c7b829ca18b91ffe8ac60377237791bbe86f146bd835f80d800d86071d037ec1c6c0705063da18b116bc862202d0a1ec10aec0510058b822ecdcec14e9087820bb46bd882e0153c8dde46efa1bc51afc06c006c301c540d880db703828217c40da2d7a0e040b5e459f1f8b829ca14e90c5c8e3a063da29b81e6c84f03c61053a4317210f018b48719471b238dd1af606c0036081b601c740ddf036281b7018f68a9e442f829b814d67b7e0a74862e46350296817d407ca500f8809518b48b3f038ca1c691c6c8d7b06bf01b001b7413b24f11a42050a6c26aa08e2862e421e07fc4403c88fa0244081b0206886c00362036dc0e2c0e36042f831690c588ca61039a807c3e5418b918f68e3a46bd81c080b628b3e405f0470429ca14e90c5c843c02d501f29404a202d062d218b10c1406190653031ed1c748e3b46bd835f81b0e06da0377037bc0e280dff042f82a790b528a5e031201ec10a20202f457ba1858089207a6501e811050cd0866a465d032fc0ce20cde023e222d8235411c10a728a7e0268a134912de04a804ffa1a2919740671068b811f1116c285a0c30896609a5053a431721c651c6c8d7b0360038e81bbe423217d4201f062d219290e348d7e0e410c263f170471429d21f294020090f424c042b1153c8b170c860377d1f2e86c006131371829d218b908780da646d5236ad1af606c106c30361c0d8c06da06df01bb80e2206de071f8217c153c865609e59f928238a7fd4121e8da64862235ec966c11c5093010ac48a892058238a14e90c5c8a8e0296029680a5407ca4fef0243d169e1fcb463da16a81c748d7b038883019137c7f6a1b4c90c446bd816a8fe9411c50f949fc142d507f2c121e8da646bd836581bde0714038c822bc18b48af70c31062e45a7831ed162e190c071d23e5d1af60d9606f79ead8317210f0218811c2063da38e91af60d87036d19428200a14e916cc8549054b015301276093e0fc322a7c154c05540733839a80ea40ea7077b01ee41eec0f9b03e70206829488da646bd836581bde07190fc5017a4355c8c5a45ad01f29162e190c07cba1858f56c71750c0089aa427504d18269225b90c2c1d311f2f058802c803e5d32181f2a08e08b66462da3ffd158c1f2e42ca016540b2c0b2e059781ce80eb00efe07bf01f300fc807e90a52236990da88daa46bd81b000d8206f2038881bd81c1e0de702b103fa93e9a859005ad82d580b580aea07dd23fbd1fdc857203fb215541ff60feb47fd01ff01fee0ff603fd01fe40ff007f442ad22f380ba2301a1ffe9f4903c8a15c8fa147d150bc81aae45ab9c3e85b322e3d179c7c5a0a7285b245b323ffd09e2086f0221219a10cd28cba032f01a980d300ad645ef817c416f48baa05c7a2f38f4d46e710ae00b5b05ab82d680bd27c8e08028fff4563015f127822bda39f41e214f8787c483e2a1f190f8b21cc01d3c07783c950430039201ca0f8247c285b341ce41d5e0eff3e090886072383a3cf8242d990e680ea603dd03e68294886d443600383c171e85f43cdf04014238a2d990c5c843c0f2507b5110ce0434043501218102c081b0d8287b78171e870647072383d1af60d7e03600361c0db40dbe038c81b640dc4071e042f813890c5885fe05f5013b818f6862204c704d18317217d00c0084e246df236fd1af60d7e071d01c68f3342d993d9486da46bd836980e0c1e624f5082e3d0be87a5e0802847145b3218b93d3e0b8f43832383d1af606c006cb01bc81bde0719036a031693cc49ea10f56052910b341e550e9883eed0c2c0af74457a10641074134a115e2bde0802847147ffa2b18111c0448040b82ad815ee1e5e458d9949874f81ef8a52417d03d329e97474f81ef83cde52921f5e1e6f3cc50471431727a050b341e91430a1db485b323ffd158c043c062d21c691afc0d8e06df81be03a620fbb457b22e9c0ab20438138d062e4f37879c018b48719438d238d91af60d7e0360036e81c7407200f11a38980c941e61135506143cbf062e46d3236ad1af60d86038881c641c7e0600462d218b10ca4061218f70faf31d1060045fd0c7b8e9883eec0eac52920802843c06c3836f810be8418259d0419104f040147ffa2b18156c841e041b04d2821e071753c0805fe021d04ee8238a14e516cc862e451d029180e64075007c303e3c0f789e2a05c7a1c191c1c870946bd835f81b0c06da06df01b880d841e304278067103ccc74c4162e16df47ffa2ab80aac5c0a0be81e2346bf01c6818b486140e988f7b86c7036fce2ec14e50c5c8fff4ef0a28e80e600e9e03bc01ee81f0c0f8f031c81ef11e3684f10437811090cd086694335232e80cbc0cbf032e0199419fe0d070693076bcf00c1005098419c009d90400429ca2d99171e9b210383238391af60d7e036d01c440e320e1e03002316917f689c704d3874c41ef6861603d22149009b084a804ad813410814896f026083d7908b810820a728b66431723ffd3b508739075783bfc0f7c0f9a03f303f580c70079247d7a13c410de04424334219a50cd48cba032f032fc19fe0d070693076bc171e9b210383238391af60d7e038881c641c3c0600462d22fed138e09a70ed981ea50c2c1d311f770539429201361095c76b20b9076b21ffe8b1b30230fff458b8729d302676120a728b6647ffa75880c588719438d238dd1af60d7e0360836980e0c0e3a039001b140db80b8f42e40760c29488886072383a3c1d3e0ea6075d01d841d54874a4278821bc08848b170e53a6430155c5c020802853945b32316d0c5c8fff421e01cc40e7c0e86040b0206c1cac9d30042f813c410de04424334219a509a48cba032f012a0174c096a06b58341c0c940e5b463da1490192c4cd20a728b66431723ffd3a9a0b8f4d9081c191c1e8d7b036001c440e3206d4038f0180118b48652063da3098184e74520802847145b3274951af60da6071d074ac18b4871a471b235f80d8006f80390038983a5a85d10e9805291110c088e072383a3c1d3e0ea60755251291636643208028816040d9b2c831721928e7dc18540c281d0a0a52239bd1636658e0a728b66431723ffd0e220719062d217400c2a06140309018010ca40c7b471fa36181b561d0a0a52210c00e480728039881cd01cac8e5b4e800e6f829ca3ffd110c0e47074783a7c1d4c074a474d21d5909e2086f05130149016366856360c180216cc8baa05bd87298396e053942d923ffd39d01cdd421801c900e500731039a01cf81d0c1cac1cad053942d923ffd0e720eaf077f81ef81f3407e607eb072b03c942d990c5c9cc145db01880399814a446d3236ad1af60d86038881c641c7e0600462d2191463dc14e50b648fff44430391c1d1e0e9f075303ae80ec21cac0e9504014238a18b10e328d7b06d305291111c0448040b9bfe829ca16c91ffe8a3a039803a780ef007ba07c303e3c1e3684f104378508816f48556058b95ee8238a14e50c5c89ab0df78715914740a46039801cc81d3c075003bc01ee81f0c0f8f03de27249188e1ba11ebd04004200a14e50b648fff4563010f00c588719438d238dd1af60d7e0360835e80dc20e1706c7036fc1bcc06f8036e071750bfc1991021c0209d156c144c441f06ea009500799427804b08088294220334219a516f48cba032f015580cb806640205220bd0892089a022603ded0f48861615f7040147ffa2b18087804e24270220dc21c4100508e29c3042180219c10d40724039401cc40e6807364e20818b10e32871a46bd835f81c74072106df86fd0271414e5188e1ba11cbd0b6646d32369d1b568d7b06bf036180e2207190391038fc0c589bf405db06008200a11c516cc862e47ffa2b1838288d7b0379037bc0e220719031622ed80c40060045f5031ed1c7e8d8606d585291111c0448040b82ad8162e0af7329304014238a2d990c5c8da6071d01c842948888e02240205c37e81bfe45db018800c008c7b438922c5c1afc1949437c12d387ffa2b180c58871a46bf02c5c1bcc06f80ca4a2ad857bc18b90bfc0bea063da18806574100108028471429ca16c90c5c8fff4563010f00b340c7a039c839d81d5e0759077f81ef81f3407e607eb03ebd3748062c438ca1c691c6e8d7b06bf01b041af406c806dd01b841c2e0d8e06df837980df006dc0dd6826a81e7684f00220a19a10cd28cba032f019700d4c066405bd2155833220827421c02ad8107c09bf420524b080950082f42248226815ee3eee087805fc0dd4010e8130c277a080284c604ef210945ddc14e5188e0f67458b822ec0a20190c0c6e180d8200a11c516cc8fff42b90663834841b5b4435017a436e48baa05bd86af9370a943a438121c111af606c106dd0389c316426aa08028b66421e06ab9358e840e0388a38991af606c00364036e80dc20e36021d026a90c5885fc05dd09de8200a2d991ffe8ac6021e069c5349e9a690a1fa17d028740712471326ab91afc06c0040b836381b7e0e36021c02719174c316a080284714d76a219c090c0816040d817a416cc843c0d8b06cf1368886c00713018090bb80bb60316238dd0d8206c5036e199485b3210f00d880db7071b0217c09a28bba0c590b66421e06cb0180c87114713235ec0d8007060362036dc1c6c0b8f442f83169174c134a16cc843c0d90a17480ba00c5a471ba1b040d8a06dc32851a720a730b66431723ffd158c0b8f4383235ec0e18071905f5a191462d42d990c5c9afb0d82850fc0c048c0645c7a2fa80e0c8e0f46bd81b000e32071e03162194863dc2d990e22871246bd835f80e0c0dbf05c7a26fd0ba4138a0c5c9ac74388a1c491c4c8d7b06bf01b001c740dbf071b013890c588bea35910b664d3a22ea816f605e40d5f26b7d28748e07438221b000d820e36071399b98200a18b91ffe8ac6021e06ab9102e1ac74388a1c491c4c8d7b06bf01b001c740d8e06df838d808700c5a4316213890c8a062018f70b66431721809180c8bf705db02fa80c58991e18f71ab40d5d06abd1c8e6aba0a7284f0027881d281e2e98fc2949062e47ffa2b180c6c10cb28751aa90a52236991af60711038c99018200a11c50b648fff44430223c08900e8f074f83a981d74076103a5221bc088494220334a2de90cbc055602f881a600ad88b360d41018090e228e264713a35ec0d8006c106ff038d80e08062c42d721880188c16a616cc8bf705db82ed80c588719471b235ec0d8006fa06ff0381c161e05a90b5d1a5202f49a71828a19f2829ca693d34d2143a0cae052910e9484f134c50b664703a1c110d8006c1071b0389ccc84100508e28fff4cae05291111c044803a52650510de191c022121d590cd48b1b02aa95ec82f48693d33bc67fa0802847145b322e3d20f607064a1d035ec32b807110a52222380890650608e2862e4487028e80a440a46039801cc81d3c075003bc01ee818dc063902f4814e516cc8fff4cdf068500c04871143892389932380d7b06bf01b001ef6870606df838d816360b8f462d217400c2a0ba603d221380144c0f1b4278821bc0a4817720885040145b3267651af60d7a036401b840e0c070e05c7a2fed33f604ec496d2108409a28db7436e21b000d820e26071b999087ffa2b18087867e612de04c233dd143f42fa01c491afc0d8e06df810e027143ffd10de12bb4a1114458200210050a728fff4413a105033bc0f1b4278821bc08848668465d019700cca12930815143f42fa012d80e24923309c10b6647ffa2b180db40dbe038601c440e320c06462d21740171e8beb470721c251afc0d860371038780d840bfb4200a66fc09d892fe421084d18261199385b3266dd1af60711038c81809176c18b20dc206e9029ca2d99162e19794cd3217f00bb80bb603cca286c09e00f5e4220a14401176564a0a728b664301238990d800e36062d218b10c2c0bba062381e9113b40f5e451301e65117604f02b27085f09a304014413a4ac0bab431690ba0301a0b1005900cc221ce41d5e0eff03df03e681f76990c1f5f0b664cbca2f380bc80b8f4707a1b000da819490cb1865e0a52465c114740730074f01de00f74190f1ef70539427816df85b32652432c614a446d3265711af60711038c8180917ee0bb609cd0c56821801c900e500731039a039bd32181cda16cc862e46d32369d0da898e706bd835f80d800711038c838781c1e0602460322fed171e85d003290c5684430391c1d1e0e9f075303aa932181d5a10be134a16cc862e430123019326e0c5a4316217400c8a065225a50b66431723ffd158c0719438d238d91af60d7e036001c180e1c0e3a037c037ec1c0e0b8f4c6a02f9c0ba005d105fda2be80ca864360d8238de1c748d7b0e330b664388a38991af606c00383038d8171e861418b50602460321740176c2e3e32181ef2272214120b4216ba0a728fff42b88635d14fc05410c7b222dc11745ec20800979b08e1062e4301231690c58865227350b66436a2639d0d800bce02f212948238214e50a780a7e02a0811b119b6866e465d019780ce20cee067586058ba043aa8a52436990da88dab46bd81b001b0c07110707838fc0c0498d4180d0fff42b8814e509e405142b2717530a2c05d54b9a42d990c5c8bfa02fe04afc63dc1ff81ffe8edf476781c980e8a076a076d01da00ae414a446d321b511af606c003888383c317616e744271689829ca2d9909e004f103b2a1d91287e05e905c7a17f0301414e50a7487fe07ffa5ca509e004f1027902a1c0a780a7e02a0861181dbe8ecf03a201c980e8a0eda03b401dc40edc076443b2a15c80b200a370b35215541dac986e4c42815790d228d26465d032fc0cb8066a0c43840dd308e522e1ffe8436302b04704238a14e9109c08570214859f82d121037432e232f919740cbf06750339830e0047c4248822fc121e982c1d9d04714c2c853a8238211c50a74985344270215c0852167e0b44840dd0cb88cbb465f232e80cbc0cbf0675033bc19cc1816023e212202770090f43b3214d80a542a7a08e08fff42af21a451a4c8cba065f819c419dc066a0c0b011f110dc21fa08e085b243ff03ffd305487460777816d80b700590077da15c810b405550b77232fc19cc06760b17811f1116e046c466fa19841a4e0d5a2dd7052c029a0a9e8200211c11ffe981d4443811102e0288d7466fa19840ae4085a02aa96e88bfd8604110b4046c466fa19841a4e604e168e249e1ffe857110fd0fff42b9015542af43ffd0ae4085a02362336d19be8cba0330834ec0d440d2706ad016c90ffc055e455fa2e58178e8b6e02eb015d0583c14e90b6487fe07ffa22dc117608ba0bdf85f002edc085a0be3a16400f20879c43f021ec91f2e07e203f0828dc098205340be903d3d112c08da466da19b91974065e0687833ac1a2c06b104f78245d09fc89fa459d01738308414e90a540966054f21bb91bbe8d7b036001c181b6e13bf09a10470423e219c51974066807ffa15c843f416407bd411c11ffe97b0423a015c810b4055502af21a451a4e8cba03308401919be089a11b50400423825e8c0814842a044d0236919b6866e465d019780ce20ceb2e810470432e232f919740cbf067503398ba0425d8210422dc1174176e0bc7811f10ce28ce6465d032fc19b60cbe0b0008da8200214e50b6487fe07ffa1670112e176749d7823691974066e432e01a540cbc040a4b318199019d60698035001ab8155e162f4417a2b5d0af2852802e70be68334a58490cbc0ceb2c5f0400423823ffd086c086e202d0c7b45f504e2829ca336c19d408da429f162f8268a1349130c04c205c7a25ac413c2d9909a284d244c3012d05c7c209d12ce134a0800973f1fff0470429ca3ffd086c089a0221219a10cd2866a465d01978197e067106758337811ac88da445b814f82c5e11f210dc08970221219a10cd48cba065f8197019bc040a445d08d68238214e508f888b705a3811050cd09612465d029dc19dc249e0a7287fe07ffa15c82e3e0edf424e021680b2017170fc1053947ffa5c411d9e8590024e021681ef485552dbf16ef1a4d07fe07ff0347c1aee06592471053947ffa5b702dce849c0b6fa1554155c05560b80816401df60fbe03f085c00220c1640755c10010b6486684335232e8197e065c069d81a880d4c0d260205215d016f488ba0583a175855fc32fc95f41ff81a4c06ac05e38560866fa19841a4e157a1ffe874402c8059a90aaa16df4b4b25b78338c57b4220c32e80d22157a0a74884e042d010a410ae0744039301d140ed40eda03b401dc4206e8ec603b70197119768cbe451b817a41974065e065f859f80cd00686067301a042d1216960b4a02a7914bc0440431723ffd10de076444d305aa00c048c0642fb0195417d404e8063da1d951c7489d706bd81b68268c100516cc87114713235ec0d800d7a0383036dc09a284d244b7812d012ce04e605c7a209d098c1d9608e094190a7304704238a14e91ffe9682023e212440880890f4437814b03b2436990da88d7b036001b680e220e0f2ce70fff4437044082f8812c426c41bb91bbe86f046bd81b000d82070606db8389c2cd20b2605b321da82416060246032134909a285d202ee0b8f85930ed78200a2d99094c094e133f0c6a059f95b982d924eb062dc2d990c5c8b8702e202f6c0bdc0bde063b818f01cf60e7e03ae03aec0f0807c203e881f940fe405be02e0031ac18de1071483d81c450e248e264713a35ec1afc06c00360835e81b4c06e1037201ba41bfc0e2e06df837ec0da00e360378052902b2285880ad7058ad164c53ee1ffe886e02ce0225c48bc14e50a7495c90affa2a382b2e1605059303b790938059007dfa586108e28fff4563023e8093005a116bf047147ffa243d091016120a7684428200211c10cd0866a465d032fc0cb80671066f011f108d888da422d1600829ca15080b200fbf4af80fff844d040a829ca14e91ffe8a9e4af5a1508164c0ede451303d5d0a54059003ca23efd10de057202aa811090cd48cbf295315e905930ede8238a14e50a748fff424e016401f7e95d90487a29580a580f5743ca2226c10de155811b5047047ffa12440fb485710220a19a10cd48cba065f819c419bc047c444b88da8a2c047c86930abf829ca13c009e20f3f43ca257080b2056e208e2853a4547014d809c4890f448f82d7d163e16a60b522d7e08e2853a47ffa2b18153c84ee42960243d0b42092f16bf0539429d22878151e054a0ac28565c2b4084f0027883cfd0f2889da426704e0829d256050a72853a424e05664145e3dae2ab008bb08d90fff4435821bc09c41e520882918e08d9053a42d8a16c1166c05a20a8203dad2aaa8a1e0547815282b06885a08140ede829d25600146c3b7a08e08471429ca14e91ffe849c0ab321244125e04ee03ed23cfd0ae208bb0278011050cd0866a465d032fc0ce20cde023e211a9112c051a1eaf0471429ca3ffd121e891f059f013881f7e87944278821bc2ab008bb02c5046c866f232fc0cd410fa08e2853947ffa54202a360ede424e014402a72090f4914a1220123e0490052f013880f2884f10437853b408e084424334232e80ce20cee023e222d8493c11c108e2853947ffa2b18092208fa024c024bc169c05a1427701f69189c0f3f42b8822ec09e004414334219a919740cbf03388337808f8846a444b03d5d0c2c315e0802847147ffa2b182a1e88fa04970168508dc88de422b010b8413c100508e2890f42470237d08dc8422207f047144270216822683b7a0a72853a4a5383cfd09e005180a7d22138295e085a1dbd04714a728243d24528488052f053c829683b7a0a728fff424e053b0088285710fb504704334232e80ce20cee023e222dc493c100108e08471429ca14e91ffe8ac60248823e80930092e02d0a2a790fb485760523815c429780ede424e011050cd08669465d019780cb80671069d81a8819d6047c42ba021b8122e8896022503d5d08148616045d04a6c62bc1005295e846e420c822b8104e84f804230a1a8238a243d091c046e423285a98238a237911be88c6202f0d2609f38abf8693055e82b88441829d214d00982276a08e2946d0a75053a4763a24fc8fa4516c2d941168236411c128b00441423e219a108bc4b1208c0108208e2853a4317214b014b4090f463da188817f40cae449712bd8238214e50b6487fe0332819c419dc0d3606af011f1126c0b47045f0249d15be84204533017605fb418505c7c11c50a74852a0a33a1c651c6c8d7b0360036981bbe0a9e449d9440854f238d90d80377e171e85fc13bd062e4316231690c440c4709c513808238214e50cb89453197d062205fd0cae85bd212c812ec1332255619c608e0853943532353d19740cbf03340339824e011f2288a511209f0286e08e2943d0c5d04014238a11200eac861415f511630b6505394a18224d8286c1106127c243e0be80bce180d05200523026fc78dc11c50c5c859802cc85ae87ffa19a925428cbf02ab0349855f411c10b648fff4937011f113348671492ba32e812ec0691245705550ac105b248b194178238214e50d4c8d4f465d032fc0cd00ce60221224d8126e11f20a729413449b024dca05411090cd08669465d019780d2a06a6034c01584a04411c1258c11f20b648442495d819a10cd2866a465d01978197e065c034a819e40d5c0cfb04cda4238247c92a905b384b283601054845f042082f202f385c7c11c10a7286710677033fc0d0a0d5e023e224d80a624f620b648bbe02f08b7a82a324f240a64133315ad0b16157f0c5b47ff03ffd228c856a46438155459dc100118b687fe07ffa21bc258489a60273213a112f4083f02fd23278493c2fa863dc4a6082a411c10a728c5b47ffa2ce8122c063442990546841d8ab684f784fe85b322f3c0bca2e3e0a7292e318b70449122f065e1acf053947ffa21b80a4a059c044f09178238a49fc317449bc66dc14e5149c0897271d05ec0ac3065e0cdd0471429d22a580a98093b049f01411121e906c1b9d0400465f0353c08149381231f117e0cd310b10cdd0471429d218b91534093b049f03019121e864524ed0dcf46bf071a87ff07d8846d2245d0cdc865e19d70b66471d21c791af606c0038c8383c18b48615171f10900b650c2718f70a6a04630499829ca16c91ffe8a77029f01328132c131709d312b216f507fe1f6d0cb60a7506c0071b0c5a8221219a10cd2866a465d01978197e0671034281a541a6c06a606b58341c0d300cfb0238216c918b68fff49a884d250b2a0b2f056b217c416f48bab025c8265d09ac273e0a7285b2462da2f5817ae0bda0274229d826d411c10a7285b2462da3ffd267084b9099922de914760a760527817c4172c063442b524c9c2b0c16c9132e8b9702f00b7a84db217c831a416c91ffe84b9026493298567891782d923ffd097204c805bd217c44db411c10a7285b247ffa17e409d284b9026482de90be209b64527011f10b4a2b7e172c15aa0b442b7e136c85f802f88b7a829ca16c918b68fff4273213a10bb005f905bd218d1172c05c902b621900190e151a080088560214040a831723ffd158c0c8f17d7043c036481b8896b414c4274418b90e0407110966816c10c04865405fda31ed1c3c8d7e1c770470429ca19a10cd28cba032f019c419fe0d07023e2269c149c136a195e49ca08e2853a42a6024ec127c11314487a41b036d414e908780549049d810e8276417c42b542cd856b430982be431ed171e871e43600e0f825a09c6831721c080e2205b146478c068533054688c704428338a32e8929432e80cca108208008fff421b12ad85f38b8f83350441829d214d028743ffd10de04424335232fc19f6099b44ab012a8950c4a74334445ec66dc100508340418137f040a432e232e80cd0110608008c5b43ff03ffd086c082e04ad012a8922c16c90cd0926005bd232e8353422e8236418642c2435ec71d432e866dc1b0038f414e50a28265e1af61c321c1e2e3e1174108217ce31ee1ffe86684334a32e80cbc0695034c126a829ca14c4220049f20a72851202548997867da49b9197e066a24f90b3f0b630da7071d901d86bf0e06893805398238a18b9167c059e0487a31ed1b568d861c7f059e18f706580c690456104f093608830cba1a2f067c490b1267859f8c7b865f922e82b085698413a229c487c11c10a72847c449b924d865d0197020541b00713410010cd0866a465d032fc0cb80cfb0205225d84cd43ffd0ce29027465d010d80cd021fe088485694334a197834c411c11ffe867c467da32e8197e06710335121382b5215a50c842f9a0a748ffe03f6224fc3b7416c91ffe8b7a42b082e68173c15aa08e08539462da28ec0a3c151a1afc36fe21481c1a0a7484f404f58f17833504428205210d822142de90aac2afa08e2853a4388a389d1af606c106d301bc00e0846da08e286d40908890f83ff034d81abc0bf615bf065e06758917823e232e8338c32e869b430dc5bd4110910dc11f208e2853a46ef8381c153c84900b630b6642f282f3c171e885a0ed506c01b6f115648590c068238a18b921880c7b4487a38e91c7c91a346bd81b040e2206de0603226e826a432e832e4100516cc87fe07ff01298129c094f072781ca41d1c074803bc81de80f000781078321e181e1e8f1602060207816fe05c208bd0464c8ed41b00703c14e9233604f623ad11b71fff0471429d218b9232885e908620470818f68e3a471da35ec1afc06ee038883878153c860248690243d23462fee08e2853a431722d3c0ca8090f4301243481c4e8a9e436086f082b891b3854f216c50920243e080085b24220a19a10cd48cba065f819700d4c0cfb04cda2669097004b92107095a16f50bfa13b50471431722d3c125e0c7b4276238ed1afc1b8a0a7485480317246510cac0c7b48c28e3a88c105b08317231a822921182231b04aa133710a219bd05b1459f811c5230405b048b08243d1b4c8d7b06c381b688bec381d0d8006c406db917d832f0d07821e0217c4cfc32e8351418b922908c6a08b722cfc0b628e074360036dc8b7c32e80d1427fe0bd244c608e2862e42f484524220405b042d8a4584191e090f48368c0682f002f185bd411c5125e049808a8845590d820dc703880389c09d80bfb0c03053a431721bc00e0810b3153d053a431721920191e0a9e42d8a1bc51b0c1c1609ec14ea0bd244ea12ee139a1ffe887f4334219a51974065e034a81a600ac22b5a0aac2dea0c420622119f062e4897831ed1c748d7b036d1131846f2237d125c405e0a7484f609a1053a488521220224087044382a1b041b0c0e270378813d80a74862e43012434886b411c50a74862e42d8216c50b440656032a0123809201112054f2180921641bc20a748fff44ef813d013d607744773221bc879411c50a74910202d822d3c21fa890f44f590c4829d213d886ac19a109d28cba0d0b0471431723ffd158c0b4f032a0243d1b4c8d7b038601c4486bc11c10a72862e47ffa19501df48571086f811b911be84590427021fd0cd08cba0338833b808f8893621270fff45630367d0da08d7e0360038681c4c0beb17ff0655153d0e074360036dc268411c50a748fff4563012400a5805b1470321c111afc06c1070d0389c17d6301a0c5c8da646d5a35ec1b0c07020388838fc0b6090290c05053a44f590a38317219240c9005b148040c06832485b183608e27832f0d16865d033fc0d0a09a609cd0471429d218b9169e0498063da2a791c748d7b0ddd0bea09c10cbf0cd50471422c824b884ec1b04368c11c108e28539436a0381c121e85b042440168808f88531124f090f436006d485df817885bd4266d2114266a18f68656153d040042d92255c0958040a44bb0b7a850b84f985bd22568205414e90c5c8ddf038f02a790c9231ee16cc87024382235ec0d8207060713841c45c7c1050205412b05bd42d990c5c8bdb02f706018388a35ec6d3436991af61c0a08e2853a4317214800a422a7a08e2862e424101f7063dc19a9197e349a08e2853a431721b501bbe071e0487a31ed0a580a6e153d040146bf9043820021ff81e1c0fa708150400425083bdc20544121206886c01aff0401429d213d8206886c00368036dc207c842e042f08278200a237d11bc90124268a20e8084c209e08008ec603b4840a8238a18b90da80e07071301c78121e85b042d8a1809167e065418f70a360a7504004338a339919740cbf033e032f81336899a4251040a863da2cfc487c10011ffc078207cf040a8247090f823e2102919cc8cbf197d053a451b04d2823821ff80f880fcf08f9053a465b818090b628e27436087048200211c10cb80671020521ee00f9811f2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20547 24642 == pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20547 24642 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| neg 124)) (b7 : f 7 = false) (b8 : f 8 = true) (b35 : f 35 = false) (b36 : f 36 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b100 : f 100 = false) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [14, 17, 70, 73, 87, 169, 200, 206, 249] := by
    by_contra hno
    have : (pos 7 ||| neg 8 ||| pos 35 ||| neg 36 ||| neg 43 ||| neg 84 ||| pos 100 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 70/2=35 by decide, show 70%2=0 by decide] at ek; simp [b35] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b35 : CertH5.Sinz.extAssign p w 35 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (35 : Nat) = CertH5.slot 34 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (34, true, false) (by decide)).mp ⟨i, (coord (q i) 34 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b35 b36 b43 b84 b100 b103 b124

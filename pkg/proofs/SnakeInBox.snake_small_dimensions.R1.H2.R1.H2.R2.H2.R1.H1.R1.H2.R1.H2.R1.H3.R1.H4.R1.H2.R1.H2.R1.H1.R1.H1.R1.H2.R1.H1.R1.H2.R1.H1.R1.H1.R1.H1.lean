import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866141827) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 97316511015053) (leaf 114908697059469)) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 99517145063557) (leaf 99517413499013)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727112241161)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743847) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573461) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 118211393151111))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 122609976598687)))) (.fork (.fork (leaf 53332690051161) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835670185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 130307497500845) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946257))) (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 136905775308983)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211027)) (.fork (leaf 4276563) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4276599) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424081) (leaf 4456849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4440565) (leaf 4424185)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (leaf 1925259))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (.fork (leaf 11275231272) (leaf 136350717116456)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 15772008494)) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 37716295688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (leaf 41478251061)) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195)))) (.fork (.fork (leaf 5210739) (leaf 5227125)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5390985) (leaf 44297167421)) (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5489301)))) (.fork (.fork (leaf 45639508545) (leaf 5571231)) (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021))))) (.fork (.fork (.fork (leaf 48458424905) (leaf 5997267)) (.fork (leaf 6079197) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (leaf 6406917)) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b051387e0440d3168d0fa8836b25f530801060085cd43ffe0cf50fba87b14178a0c2f07278370c7de20bdf062d8296c1cb60d5b0b39825cc16e608f30f65821ac1256084b05f587dcc56120c2d05c0834fc2f820c39047f87dfc2efe0b7f06bf8b8a43f0208110b4687d441b5a0a270bbd82f1c16ba082c9714c25ec16f61f7b06bd85dec11f60c07061382e1c1a4e1f0704dc838fc2cfe087f0bdf836fc3d7e3dc90bd882ec41b5a1ecd05364f726166a3ec91fa4830542fca09e50bdb82b7462e13ec9840087f2410520b350fe082184108a17b706ea87f5415ba0bc90f3787aa42f120a6906344fd26166a1fdf043c87cfc117e0cbf055f85afc137e0bbf0fdf829fc12fe093f0b7c87be43f6a083f0b42826c4187d3a4986008b10453821f809124c7f2418b60e5b0b3982dcc1496084b158487aa414a21f6897c4c22141aea170493c4c2cd43ffe0b450fa2823141b9e0e4f1ac4c7b643ef1258985e285cd273131673061787f6c7d11218985e28393a7d131fff05718338c11460aa31e444aa262ce60c5b06dd8a82279130a7d0f6987ffc2f461fa31444c23f461130933072d8fc2616e617ba9784c24f418f937098534831a416621fb09584c7f24166a0919068c87aa25a13178b04258312c2ce60b73047987f6c1cb6087b15044d8263ffe17a31d04c5cc4185d2a09853e87b4c3ffe0ae306718228c15463809847e8a026174609329804c5fa42d7920098b3987b2c3cf12ff18be5823cc13d527f18b908d60277e3086b0535859cc16e60c5b06e58fbc418f125f18ba98e7c67ee20c3a94f8c21342f9931f192c8821aa43e30d5106584fbc614fa1fff06618dcc24de30973040d4ebc61b360b9b0b39825cc1bd6081b061682ab249e31ea906e882e0251e333d1062d4c3c62f360b531fb8c2dcc2d752f7186498334a6ee338d1048249dc66ae217349db8c28ec2ee61f9a99b8c5aec46e30b730bcd4f5c618f20c210f3c4d5c63daa1f0492b8c5dd42da539718b9a82f143ef1317185e48b9c42f913e7186bd8371a5ce30c01041485abc41621e6e9538c30042e6a0c0705038341c1af6177b0b7d825ec2d8e17a70fc08234c1a12177504d24eec618022f0104144cec614e60b8091d8c200418ca0aab0b55859cc12e61ecb0f398d4c243633591065d4fac61ab62eb1847987dca6d630801053e82e0414e61f730b39823cc2de61ecb06ad8338411fa0d590f3c482c62f123f318704834244e0137318f61823f24e630b090fc04ecc610520bc90be485e2414120c689698c7e2418d135318b3c8df4418f1393185328b44416a531318b3987f6a42630a490bae82f225c6316ed1b18c2b443ce12631857685cc42ce12a31840082cd416321fb50435829ac2ce60b7305398372c2cf23fd1843083584170137d1872082e024fa31fff0b5189344470133d18b398366a47a3166b057185dcc147535d1862d8296c73a3167304b98366c2d363ed18b5e821f25da30c6105b082e024da30a3b0fda85dcc2cd532d18634834c472213cd1846c8349259a328d10b4d4d3461af617fa9268ccc441c0938d184b9828aa51a30973052d4c3461a8e20d1847d837ea7ea308290b9a85fec3ff60d7b0bbd82c1c128e0c690f6a834126aa30d93047e495461802082906bc85e1c108e0d7b047d825ec17f60b0705a38201c5f221f81071887ec42ce227910468831a417121fad06d04be462ea217310fd849e46105217350fd88351411a20d3506344b646100e1e709ac8c23f44b231673062d4e646100a0c050b51825424323261117484fa462f0608629748c30041052178704238311c1af608fb057d825ec160e0807048387e04179217c90f60894425e2317870bbc4dc461af617869388c7ffc180a0ae31988c28ac46230973041d4f4461a0617529688c2aac2ce60cba9288c28247ac13911841485cd4160e0b470634834d41889361186bd8301a4c23178714c08a8461af60b069908c2f2417120c689e08c340c2ec52c11920887e0268231ea30bb14904615720d789c08c200414fa16cd05668a7843f060b810b86823f277c30b35053e823f42f060b530729820543e2525e18bd1823f273c30ced12404a78614fa1fff053987dcc2ce608f3067587f6c1ab60acd067182b8c3f060b03047e4938661c20ce29c70c59cc51c31fdb06714c38614fa16cd056682c343f0608fc93b0c29f43ffe1f430561823f246c30d3106344f58618d208190fd84d5863f921ed30f6e827743f79316185e485f243f12090906344d98610020b35053e87ffc1c220911170082314778228a105c0829cc3ce60d730fb9859cc12e60b73047985d2c3d960ceb0fed87dac10960d5b17e08a0842eda0bc3067182b8c65421e7d058187e346b0132a1859a829f411fa0843053c859e42fca0ad89450c200414fa1fff0708824445c023bc105c0829cc1ae61f730b3982dcc11e6096b067587f6c10960d5b17e085db417860ce3057188e0411462821047e87e0c6b020acd06ce8323250431fc90f69828cc1c661ea897e0c7f243f3e0aef0f544ef0610020a7d04fa837d42ede0e1f1a008d6047383167306754a70618023cc10be48381c120e08fb057d8201c3f8e1e7104e0820b279830c010f608370449831e711b20820b2518308290f38859c419a20a3106344dd061802294105e48381c120e08fb057d8201c3f8e16710b5087f3252830c01065087a847c8316710fe68d906100e08fb0be34e906180217fb0603859c419420bc89620c25ec3ef60d7b047d85fec180e1f071fc0c2f242f9208290f38859c411d20819063448e063ffe0b6d0b5182b8a6b031fff0bb682f0c199929818600820a4108e0c47047d82bec100e090705e485f2419420b890fd8823a418d124818600820a42ce21e71049882cc45e031f51066889c063f023b01863487dec11f61f069180c20043f920bef054f8237c640139018b3e8274c14460d2305828373a5c0308010fe48263c171e0c4f1900c2e043d520d731600c2dcc10953401840087f2414e6178b05c085c7c3d51) (ReplayFast.packedGroup 6 0x178b06dd8c036612a1ea89006c20042f420e6105c04dfd6144e177b05e34efd654222ae895fac7f243da60a7306b9859cc16e60d9b042585eec492a0c7d043e8bbd6512a1ea89b7ac2a341b5a0c270513835ec2ef6097b058387fec140e0bc7193a85edc55d21e71040085cd45aea0bdf1e2a889542e86217507274b5d6100217350fff896241c9e0dc310bac358410c20b8106e287b1414e6398906e74c9d610521735066e8373450ea24758b8c8226418d12875860082f242f921ea113984bed63f661fb49bdac5cd43eea08f51ada4aed64ec22a0899dac2dcc2f7609329edac28f45b6b17b304994d6d63ce21ffb0bbd8289c613131b58b9a83714178a0dcf1b728393a4d6b2a35184c4ead63d5209f105644cad62ef60a06915ac7ccc13660932965ac20042f3a0ac9066482fc419120b80905ac7f345a6a0a6c979ac366c2ce60c5b1f788ae52566b0b7304c54ccd6109a086d0fe68b4d67ce209269a9ac5cd415ba0a99149acdd047491313586cd87e6c7c6b16730bb98316c1b760a3b15044a8d610520b350b9a8309c144e0d7b0bbd82c1c3ff60a0705e38aba43ce21f750f6283714178a0c2f06e78393c51aa0ae9063489b542ce60c5b1f788e054142a32d505ef49b563ffe1fdb106a8fa2265ab0b35060a85f942f6e16af056e838242f9128d58fff8bd5441ab174306e18e9525eab1fc9041482cd47d121fdb0b3985e2c702a1ea9060a82794142a0a690bdb879bc17be0c69056e85e2417913a559e2a82f7a54ab0cc904f4821f244ab1fc31e2ac2a3411ba082c9a2ac30043ef2177904ec85ae43f01205584e8898127f2b2f890b9a4be5618020c1106f087e02772b170904e44ae5614fa1fff0bcd87e6c16e6177306e5828ec55292995853e87ffc1c160d0b05b9823cc1b960e3b154ac59e43cf20ae306718210c692b1703047e492562f3a0e3d063e4a256147a3095855e824ca412b0d0b128a4fc5610021fc9062d8396c1ab6167305b9823cc1816084b0fb989456156216b106c885e4449e1211586008278410221f8104bd82dec3ef60d7b0bbd823ec184e0d270f8389b92702b0801053e829cc18b60dbb1504830ec16e60dcb0f3c859e412b20d5905c08d7961a7208fc92f2c366c3f3616730bb98316c1b760a3b1b72cfbc4541126e59e32820a275cb179d063e4ab962e6a0ad106e285c143e0a0ad50bec49396180208290b9a87ffc1ada0b6d0bb687db416be0c5f19828aba464ca0dcf05688371445d209e10408889a43f020a7104bd82cc41af60c69072389dc264cb0af911cc8a19278cb3b99059887ac418d21f3d05d64a19610020b350b9a829f43ffe22e9053a87dd43d8a0bc506178393c514a09b505da8ac242f16084b0b3982dcc3d960c2b072d8fbc4740a0959063c879e414720c41047e8228c120928a586008f11444d237d910928a7e410821f8104bd82dec1af6177b06138349c573208710b3687af477612125860087f2410520b350fff8258c16c620991f7885cfc167e084104ac8316c14b60e5b0bff87e042ce6097305b982ffc12f60c2b0435824ac10960beb06ff835ec185a09ff04c3834fc3dfe0bd90b7f828fc15fe0cff047f87dfc2efe0b7f06bf879fc18fe17bf06df87afc5c8a087104e882cc473d20c690fdc829a43fbe1ea90f9f87f54197e1fb50fc2827e4107d2e458fe482cd43d223bb1048282ba42eaa1ea89e22c20a42f8209310626829b4124e0b2706bd82bec2ff60dc70f43821c419a20c6905748df64730a1743054682f32730b1fc9059a8c2e412b23b050bdb835843cf21ecb06e582f2c2ce60b730bb98222c2f160a6b06c587aa42eaa16f10fda85d241baa0d889d82c2e24560b1ebd050c4cc1618020b070b8387c1c1af6177b047d8309c1a4e1f7b10348b8163f0209311302c313414d93a05840082cd414fa1fff048c83464156a0bb5158488c042f161f8b0425830e42ce6097305b987b2c12560e5b0b3c831e43f820d5912f08211253f30801041482cd43da61fff1bec8cb64617222691d5c8274413620b310634829a47cf20b811180829cc3ce60d730fea859cc12e60b73043587f6c125617bb0fda87d5412661fa30fb1837e43f093e798fe482cd43da61fff061c821842f6e2bb9063c8efc43d9616730bc5838ac1b761ea91cf487f543f461fb50faa824ca57730c01052c839642d5e0e091b5c835ec12f61f810b46836b4178220d107134dae6180e0cdd0be44eae6180208710fa88eec43f020b7b0bbd8349c3d7a166c945cc2cf4126530b9840087f2410520b350f6987ffc2f820931062682e0414da0a7306b98249c2ce60b7306bd830ac10d61fdb042585eec2ff608710f488334418d20ae90f5485d543f6a0835049982a8c3ec61e8507024df66166a0c150bf282794142a17b70f3782f7c15ba36d904988313410920a6d05e48d844124d36d986008c5c4180e346905034cb6610020c01041482cd414fa1ed30fff8ce64170217c1061c889a42cf21ecb04e5859cc12e6178b07158316c1b7617f305158a1643f021f51043882cc473d20c6907318d8243f460a69047e824cc12a20d590faa8241250b3097b05bd835ec2ef60c2706938ae647733084d05364ae661362309899cccba6414f9239986008278410221f8104bd82dec1af6177b06138349c49312e99853987dcc2ce608f30f658356c3cf2167906ac828e411f924998426829b43d6230998546836b241330801060087ffc2e86096305b185cfc167e17ff05ff837fc13fe1eff0b7f82bfc19fe2fa911748344413c20811072787e047de20b7b0fbd8296c1cb60d5b0bbd823ec12e60b7304798349c3e0e092b042587dcc1702084d053685cc4185e0c391cf4c7f2410520b3504e882cc4108a0c690fea829a43d512ae984148eda42e6922e9841485cd466d209310626829b4124e0d2706bd85dec2ff6170712408eda63e320c9906344cda6180208290b9a889a449021f19064c8eec418d20b070f83835ec11f60c270fbd836b42d1a1f809134c30042ff61ffb1a34c35ec2ef6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x306385ea87ed240c7200d05584fe8e656a16c697d1c23ec100d37a3841385bec148d3ba38f7683872574726f1041d4ce8e3da61fdb041d859cc12e60dbb053d87acc126531a385b28245243470801053e827d417ea1f2c9351c7f24166a1ed306ca82e543f693ca3840087cb42e820aac9251c20043f921f11044882ab241470939051c828d25e470c9304694dc8e166a0b5506924ec8e2e6a16c513114cc8e3f920a510b348f3425a4708010f3c831e4184229238bb082e026247328d0f3c89cb42eb20cd49b11cca343cf12623865c85de274470c5105024a88e14fa08fd0be18316c2ce61f5a9a11c34442fed2423869a831a455d208d10fd84808e1bda088c9fe1c5dec2d0e0a189be1c366c5b860c7c9de1c9d847de20d4e99e1cfd344787328d179a4f70e1af608a696e1c29f43da61fff066d87f6c11c60a0313614fb0e2d8608c3047e4db0e2ef60a269361c32cc3d453ac39f788fac4401932c395c185e1a45870ad11d9e4f30e160e268306bd82ae45e2138c386bd823ec2ff61f0710c14fd0e1af608fb05838201c43053b43865e87ef256871735053e85b943d2a16950b8a83254136e1f8f043787cbc651a16790f3c824e42eb208fc9521ccdc410f932438b90829e24487171b06cd8810a5887083b051d825cc2ee61f1b0fcd8810e2e7a1fbc9fc1c214c12a52f839e8887a8a6f071fdb1701859cc71b92b8386bd87b1a670717350f4a824242f920ce905038e60e2ef60c8694c1c257412bd318395748b8c24307179f042f85bbc6d072ae91cf049a0e18020b070f83835ec11f617870fbd8dcf2690708ef0f8f8e7841a3d28838f6987f6c5c061673049e836ec126527039584821f276071fff0f9188df266070b350f6987ffc2e8a17b5043e85ecc5207086304998376c7c07097305dd4b80e3fb60a3b0b3985dcc2f161f9b1584831f278072803043e831f41a7a093d15fe4a00e14fa0d9b0fcd859cc2ee60c5b051d8bbf411f92bfd8fe4829f43da6340d0b3987f6c5dfa08fd072d82dcc109617bb18064bbf63ffe16c30f9185d8a75fb0d3d1a064abf63ffe093d0651831f476e217629a7ec2cd43ffe1745187e4a3f62e62082e987ec2cd41b36353d0b39820d43f960e2b047c87e1266fb273d058348df62d860ae29ebec2cd43ffe17b515848c5f419c5297d87248239262fb31310bc5485f667a2087c9f3ec234418d12e7d8400829f43ffe1fdb061d859cc16e60a73062d85bac170208fd06308230c2f1a0acc9fdec30042ff6080706bd823ec12f608471b9e48ef63da61fff0fe5838ac1b7608f9049987e8c2f0921bd8f6987ffc185a0e2d06f585fac2ce617730fed87eec597b08e30fd1824ca497b0c2d0b39837aa517b0d11048f4c2f64ec20c5d1f9ec316c67a20c7c9b9ecd6243f01273d86bd8369a767b2ae90fd84acf61a220e1104db48cf62e6a0a95068a822da6a7b1ed30fff8366c3f3616730bb9836ec147636dc9b1ec7f243da6093d069e8da32647b0ab90fc0488f62ef609469e1ec31f4196609329a1ec317c487b16ed17ae4e0f61b060c72941ec5cd419720e350bbc88b74148937dd8400829f43ffe08c30b61823f418b60d5b0b39823cc18161f73065882ac418822edd8fd082e026dbb08e3136ec328c12653add8faa8301255bb0c13052e4cb76167a1fbc916ecdc44168d3cdd8fe4831f412d20ac8926ec2514185d38dd8fe487b4c2f160dbb145c87aa25ebb1735108a88a343d22235d0fba88ba246bb246d0bdb8e1745612178b04258312c15a2167305b9823cc1b9e1fdb072d821ec541231b50ba189d846a6a0bde922ecf1b42d61385d8600820a42e6a175d124e8373c2da21ed118ce85c6418d20b070f83835ec11f60dc70fbd8fa743f01319d93b68ba747d3b0a4d1bb64ba76180208290fc0825ec3ef60d7b047d8301c3e0e349d969882f22493b0c01041485cd415321f51066889db4623a2c410fc08e9041af60b0706348a3041712080705e4823ec1c0d311d8b9a82f143d8a0e4f0617888742e862a1d8546820b2643b17c504b248876166a3e890fed820ec18760a3b0b39825cc16e61773069582aac14560dcb0b358bdb41af60c070be482f24111226ed072c825542fca0c79040282a143f6926ed859a85f1469da2e7106ea820e413ca0c649a76c2cd42f8208490f3783754107209e511d84bdb652da376d8546837324edb0c0104148371c3f8e0d7b057d825ec160e0907190887e0252db3f8d06004c5b6401a216d8539835cc3ee6167305b9823cc3fb617bb06ad8a82278db1fc106584b1b63f8e346d857d8241a48db0b35058c8b2b4615a3dad12f28de341c9e0bdf157482c1c1af60dc7112a4f6b6151a1735157487c64160e3bb106bd8371c184e1ead041e831f4133a0a4d06e64cab67e120d729156c5e74492a34ac9656cbd34515934ad863e828f4715b340d043e4a2b6415a30ad85688373a415b1f51161689cb47c9a0e4e9396c2cd414fa1ed30fff83054702a16730f65821ac3fb61e790b3c82b8c19c61703042182a8c2ff208fd0fda8396c3f6633b49616c7f2410520b350b9a87ffc2e860cd11f268393c182a3ef106e18316c1cb60bdf0b3982dcc78aa08dd0f958212c1b8e1fc716c6835ec15f60af5058382e9c2da60c6904098324c15d216af0f54839641aaa1ef106524fd362f3a2bf497a6c2b443ea20dcf1f268393c651a0a7306b987dcc2ce60b73047987f6c2f760d5b1b724f9361802173505e282a345b1a225505ef831746f1a0c7d041e87ab4184e0e5d06bd837347f1b097b052687e026f1b0d9b0fcd859cc2ee60c5b06dd828ec57692d8d86008371c2f8e0d7b047d825ec160e0807146087e026d1b1ea904998312c11e6087a9946cff441001228d935a8ded46de92c8d8f548d23658020e5a9246c20042f820b8106208815419613f0d862082e025e1b1735053e87b4c3ffe0a7306b987dcc2ce60b73047987f6c2f760d5b1f788a82415c60ce306e782b14185e2a0d8bd187e8c11fa172304994b0362f4a1fc49a06c7f243da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea905ac838f43e2637aa9dbdc20043f920b35053e87b4c44760b950f9a89cec59761fdb061d828ec5c36167305b985dcc1afa0a730bc585eac2e760dcb0b7582c6c2d761f9b0f3c859e46ac217030fac8320c11060b81061c838e42e4235811d5d82ecc10e60c3504a987ef410fa36bb8f54838f414b93abb95858ce8c146a0a3d12c58aaca59771fc90f6987ffc15c60ce30fd98a0cc54662fb31ab08d8ea4e7708010fe4829f43da61fff04fa837d42e3e33cb05718338c3f66283315198becc6c77097305dd824cc196630090fde488ee10020b35053e87b4c3ffe2ccb0419830cc1ba62aeb196d88e042d461fdb041d830ec1476167304b982dcc2ee6081b06e5859ac3cf21fb50f4c82fe4702a09f505fa832b265b70801053e8b96c3dea09f506fa87b9c11de1f1f04678cf2c3da61fff067185ecc45961fc9059a85cd410960a6b0bcd87ed43f7a0e55041e834f47d352e5b8fe482cd42e6a0a7d0f6987ffc48362e1b067185ecc4d361e790f658372c2ce60b730bc58316c14d6179b047e87ed43f7a1e67057b827dc181e1e77072a85da4107a3e9b8f5482ba4153222d2934dc20043f920b35053e87a645e6a08fd0fde8316c14b60e5b06ad834f42ce6097305b9823cc3d960dab043582d2c10961f730b3c87ed43d523a6305c0824841a421fe8970dc200414fa1fdb061d859cc16e60c5b06e5823f43d321e78920dc7f24166a0a7d0fff87c8c15c61fdb041d830ec1476167304b982dcc2ee60deb05d58206c1b96166b0616879e43f6a0c830bac832b41ad20cd49575c20043f920b35053e87b4c7f9622ab06be8bcd44f561fdb041d830ec1476167304b982dcc2ee60a73060d8e0541756091b06e585bac163616bb0b35879e42cf21fb50fac8320c2eb2088305c0833542e4217690f348d60418fa1fbd1dd1836cc6f570953052e49eae3f920b35053e87b4c3ffe0ae3067185c0c2f661e790fde8272c1b96097305b987c6c14d61fb50bb4827b42e7922ab840087f24166a0a7d0f6987ffc7c1628b30f4c82664173208810b39879e43fe6088b0bc58352c155609cb06e5825cc16e60adb0705829ac18761fb505718338c3d4609b30bd987e8c3ff21755053285ac43d52083104c487fa27f970801053e827d41bea097d11e58cf2e45960c3a91e5c7ffc15c631cb0f3c85f2c11e609eb1ef94c72e166a32cb0fda85fe43d460adb04b982bac7be532cb853588b2e16e616eb1ef94b32e10020a7d0f698d02c4d160bd30be98e62c16e60d730f858372c2dd60a1b068d82c6c1cb608bb0b5d879e42cf216991b25827d41bea3df29b25c2004166a0a7d0f6987ffc11fa17230fac8320c2eb20883057182e0414760e390b9085dcc6b02166b0fda85acc11aa2e030bf88ee8c4b173f83052e4e62e166a1ed30fff829ac18761fb5055982b8a4d170a7d0f698d82c69160cf70407835f44415348b853e87ffc5e6a35611f058ac2c2ce61ecb0fed879e42e060ae29585c29f43da60c5b06dd824cc4d4623e3053585c0c62170b7306e5879e27c170a7d1ac88a2ca6c170a7d0f6985dbc2e3e097d1105c24cc51662c0b8b39836ea68170801053e87b4c43e628f304fa837d42ede171f1af9824cc1b76167306758f7ce6b020911070f4d7ce3ffe0ca3049e82b8c574621a290f9c200414fa1ed30fff87a6419ee080f0f3c87b2c1b96167305b9836ec18763fb29479c29f43da61fff179a8d58464e608fd0f9182b8c47c61fdb041d830ec2ce6097305b9837ac1b76081b06e5830b412661e79049e8320c3e5932738f6987ffc18b60e5b0b3982dcc10d61fdb0bdd89a8c7f6726dd05714bece1bb61fff04e5820ec47a52bb3840085c2c115635d29ed9c5cd42dea1675173182c1c2e0e1f0706bd85dec11f60da704e38231c79652ab38fe48a0cc716522b3854c85cd279670c5304728234c192608249c59c5fa410f928b3859a87ffc3d96086b066d87f6c3cf21fb5057185fe43d4523338600820a42f920bc90584824243f120c491380484ce10720a649f19c30047e6208289b19c5e2c73a21f8a9d19c248417012a338fff82a6c133616730bb987b2c3fb617db11e94a0ce3ffe0d9b0bcd87e6c2ce60b730bb98276c1b960a3b11e9c59e419c60d8504314d74e164a17250fa087fc253a708010fe48998c15620be906e887ef417022ad386cd859cc14e522d38b7083004105217e10fc0825ec3ef60d7b047d8221c3e0e0c6904848a14a76a717550fda4ad4e14c2292299a9cc24c2d99235384008330415b12d5384b9879ca6aa7167312a9c2a6c2d79395384b985a6c2d79315384008390411b13e5384008366c3f3616730bb98352c12161fe90658820847e193453859285c943e8208d89429c234419d13053852c8814e2e120c9305d282b1c2d8e0d7b0bbd825ec140e2f950be44b64e100216790720831e273270a650732838e43d1121939a71831a27d271fff0635859ac4d2709730bb982b6c14761ea305714f24e2ed21fb49649c317454860d529249c33ac1b361f4d1849c24b418f92093869082e027e270d890ba44bc4e2d8e32b504e449c4e7ae208009d89c59cc2f152b13868682e026627091b060e48c4e14fa3ec30fff4b44e2fc216e10fc04944e46e2098a9c89c7d2415920de506c44844e3fc21ee10fc04b84e2e6a16e5064a82ddc3de20d249909c3004102209e10fc04b04e166a0de51c094904e2dd61f4c9c09c20043f920b35053e8266417320cf7040787aa417aa0a89063248f8e3ffe26a31f7888f426bc70801059a834f41aaa1ef10b9287cac1956167305b9829cc1556094b17b187da410a20b809a71c5cd418a60935072482b9261c7098d0fc04838e7b860dc69fb1c2c1c18d12f63871c85a2412c92763861e8eb9276c71f470f63820943ec9236386008284417c21f809ab1c25ec3ef60d7b047d8301c3e0e21311731c20a448ea17349331c2e442d613a6384ac82d6419a932638f72825543f693c638bbd85c1a58c70c65062b4d18e1c720c39051a4e18e57460aac9431ceb741669) (ReplayFast.packedGroup 6 0x23ef063e8b80c1b36179b042d8bcd415c60ce30b3982dcc11e60ba1055987ccc2e460da305398316c1b9616bb0f35823f42ea61fb50f418210c2f4609d516c982e042f8233ef0bfb82b5c5a2e095f147e82a6419da1e951ffd8a65a67df0a8d1d7748fbe3f920b350f6987ffc196616b30571828ec6f0617730b3587e6c71661fb49d77c2004166a1735053e87b4c3ffe0c7d17018366c2f36085b179a82b8c19c6167305b9823cc17420ab30f9985c8c1b460a73062d8372c2d761e6b0fda85d4c11fa09d50f418210c2f462d9305c085f04535e1e950600820a42e6a167d06e282a6415a216ed17188f11c2ff61f7106bd8bc5c168e1f99042c829141aed29af8b9a8223c1c6e0e2f06e282a645c6224cf0b9885fec162a0d7b16f34b2be60121fc89a57c2cd43da61fff048c8c2be561237830bc587e2c15c6167304b9832cc1b36169b1e97c5af417792d2f859a87b4c17de342f068c8f5f45612178b0625859cc11e6171b06cd821ec2e7a09331617c5ecc1779342f8fe482cd414fa1ed30fff8bd3c2ce61ecb043585c6c1b360cdb0fed831f410fa0ae3067185cf43d4617b30bb4879f42e0609330fda831e417760d8504b98376c10c53ccf8bd68db0c3ff534cf86bd85c9a499f173506e282a642dda2f1705268825a5e9f1fc9059a87b4c3ffe1ff3044585e2c1a960ccb069582aac18b60dbb04998c13c516e087d05cd87e6c10b609730bb9823cc3e360a3b0f3585cf419c6176917da4c13e10021fc9059a829f43da61fff063e8b80c1736179b042d8bcd4462e0ae30671825cc16e608f30bd9826cc3f661fa305d1822ac175609f306e5879ac11fa1fb50b818340c4e260c790670820c411720a411e87830a41aaa17c51cc94f43e3f921ea9066a87fa43f4a1f249487c268c2d060c849087c7f24166a1735053e87b4c3ffe2c3710eb8eedc1c3209b5116b85e541aae16f70be98371475ee16730f6587cac19b61fdb176b82b8c183e1ea30f4a85c0c1a061e79059282e841a5e2ef78b8485f244def38471cf04ebde10020a73062d885dc4eee0c3b05b98372c2dd62d230b3c85b34159a17211bbbc330417012777853e87ffc15c60ce31f3b82dcc2db61ea30b8182c0c5a462ff10b66485de56a608009f3bc29f41b960b6b0b7588d5c5a452a77853e87ffc2e361f1b064d859cc12e6177305398272c10761edb169182b8c2e061ea29ddbc7f243da60c7d043e886dc125217d3135185cf418d609730f8d486de3f920b350f6987ffc466e167306dd8a2dc1ba60cb30b598e37415c617e913684a2de3f920b350f6987ffc1266340d0bd9821cc2ed226d1067148cde14fa1ed318ab87ffa6a6f1ed30fff8b8dc2ce61fdb176b832cc15c52e3786dd8d8de3f921ed3063e821f450ae0933162b8e372586f0801053e87b4c3ffe09f506fa85dbc12fa1f4d067582bac2dd6167304b982dcc2f160adb0bcd830ec56120ae31361831f243af2f350bb08ce5a5daf0a7d0fff8336c3fb60cbb17c182b8a45af0a7d0fff8ac247afa178b0425859cc16e61ecb04b5833ac3fb60d73072d8b48c15c623578b81823f410861f8316c9832343e992957866085b3262af1ecb066d87f6c15c60ce3065987a8c2f66170304998cab45a452c578bf4822cc73163f710ba94a15e3da61fff0bd9836cc19c639f105a949e5e3ffe0bc306e18257a672f080106cd8bcd42ce633169acbc2cd413ca0a1505b74a65e2e6a0c2f124b87b14180223e716f385dec1af60b7b060387e04161217e10be44925e2e6a0cf517318f18c47cd209791998b1b41b992f17860082b4412223c47162089cc2662f0a6119d848c5e1b362fe7179a4b45e2e6a082f056282b3a722f17b304314a45e2e7a16730b8d4845e1816259114ca4b85e19b61ea29b0bc33b415a20a709d0bc5f845f212a1786cd831f2642f16730f65859e2782f167d04e987ffc18c60de305f182bf4402f0c2306694ff9e109a0dcc97f3c59cc14e6200c93f3c3004179216c104e44cf9e3f1209c891f3c2e1c2e8e25e696f3c361c168e25e786dc8351273cf0a7d0fff85c0c2e461e7915858db9e2ce61eca9373c200414fa1ed306598a39c3d320b0f0f3c824cc58161eca9473c7b4c76ce16790f65859cc1b760ddf04994ed9e14fa084306c28d59c3cf22e670f654d59e14fa170306ef8a59e14fa28890f694859e19922513043e4b99e2ce609db04314999e10020a7d0fed820ec18760a3b0b39825cc16e6177305398222c2f160ccb0fe5834ac2f560c5b0b9d836ec2e160e4b0fa5822ac1ad60d3b04c58372c2dd60b1b0b5d87e6c3cf216791ab087a6414b22047050b8849c750e21c706ef820043f920a7d0f69824cc71ba0b3d051e85fa43dd2087d1d1385d243e823927860482e042eb235e49093c2524718e0ddf0beb8989e438e3a27840082cd414fa1ed304998e05471ba0b3d0459828f419661fd505ea87f1457662dc70f3e8320c1172172106668eaea5b8f0a7d047e88d4c1c860a4306668deaa438f08010fe487ef42fd21ea91a3182e043e820b410fb44f31e100216b1055882d04746538c78fe4821f418fa17e910518377c2e6a0a7d1c6e825c410ce0c970bab8b86c1ab20c830bac8220c132e16cd0fcb85d4c19ae0ad5044a828dc19ba0a9910294f11e2dda09110be4879c4708f2fa307034a11e2e92086506c44811e166a1ed30fe98374c17660873061a820d42faa1fbd043e8a41c750e0a1714c3c29f419f22887047e8390c1a7221fb16434ea1e10021fc906b882dc42e921f169643c7f243d5228fb04b48fc4a510f08010fe4829f43cfa0c830441822e412a61f010b90834843d523581071e825a42e920a5c9483c20043f920a7d04a48901c11fa08b906418220c2e021f010b908d60412a636ba9203c29f43cfa0e43069c8285c73f53ffb86008b1042ce217fb0403835ec11f60b0707038b7ee17923b31042487e0273f70cf910fd85f5c51f521fb840087f241b3a1f9d066682c4c19820b810646835c42ee20d2d13e885c9415b128fb840087f241702)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3b0b39823cc14e6178b104a5ea463e3a16ad0b8e5aa4673820acca548c29f43da61fff05718338c17461f83049982b34196616eb11b8831f289230cb30b9e5e24616e66060ac48c25845db968919a9b831f291230a7d0f6987ffc15c60ce31d818328c8e220ba30fc1824cc58162492a388c29f43da608fd14b38316c2f66217ca988c20043f921fdb071d859cc11e60a730bc58342cc021651185dc9ef828a231ed30fff88c5cf02221170b399dd842d62430105718338c3e460ca30b968a59ccc2317b30fde51846189a09311f20568466c821670b508c5cd418be0bdf0f4a8371412227c1185768d4d2b8231f2306518e02298231fff1c3182b8aa8231fff05718ae8c19597811840087f2414e6178b10068845cc02316b133f082ac2ffc30b310b3857f8610021fc91d618818c2d6267e1933187e4449e17be18fff828b41aba61e105e194f862cfa09d30bfe8288c1c4609230feb82fbc153e08df1a1e517863d5216b30bf487ed2d3c30a7d070f8bf04691a08fcb0f0cae7c11be67a1054693d82ddc317350f6a82424dec156e18f69824cc3d460dbb0b398336ad5c30b350f6987ffc15c61fdb051d859cc2ee60dbb0b359a3841ba617d50fda991841aaa340cb470c2cd43da6093305aa8384c3f6a33a305ea8e372dec31f3d067453d863fae7d60bbb0c7f6c1876167305b9829cc1b961e791e63859e2e6c32a11173154d865c621705111e87feafac30d0f048893582dac3398b3030535862e6a167d0fff8318c1b8a0a99056885bb45c6217fb0ffd8201c1af6177b047d825ec160e0947070385f1c2d4e327506e6820b412ea1e9506a18a43c1045426184269f18611da0dccae30c59f413a60a2307118248c687964618fe482cd414762c430bb9859ac3f367aa10fda581863f920b3505358226c2f361fb50fde85da42e7967a18fff95104fb824fc1395082b8c19c60c5f0bb08ce5c42ee0a730f39835cc2ce6097305b9821ac2d36084b0bdd82fbce3431ed315849ab0483431ed3049997a863f920b350f6987ecc2f661fb511219ea862ed21fbcad50c59cc18b60dbb1c045ca8610020c010b9a87f6c10760c3b0b39825cc16e60a7306958316c1b7608ab05ad8372c163616bb10bb82bbc2fee0ad706e282a6415a260213c90829641c820b810be0994843f020b0906c682f043df609fb06bd85dec160e1ffb10c15948612f638c30fbd5e48610021735053e831e44e260b81052082504d4427fc1047e824e43f8a086f1b9182c543e5e17090be45a8862e6a0a7d0f69824cc98425821047e88ccc12727820a610c5cd414ba095311998264cf0430b150437560862e6a0a5d068988ccc112a1f2eb010c301c7e860e06bfe0c7ffc2e462add054153f062e6a1f5706fb8387c3f3a0d9f0f4a83714153223330703823ec100e3482bee0c200414fa1ed30fff94104a58209f506fa85dbc12fa0e1f1ac0833ac15d616eb0b39825cc16e6178b054d82b6c2f360c3b158482b8c3d466ac186e9832cc48fe398aa960c29f43da61fff179a90d0415c60ce337a0879f4860208430b39859e42f160a9b04e5825cc15b61ea30be98ac2487016f41853e9a40478be17030f3c87b2c1396167304b985e2c3e367a8105f78ac2286830b350fed830ec1476167305b985dcc14e6178b06e5859ac3cf216793720824641a322fc11d6f97a045c356e41840085cd44d46387f2ac08b86c2fee17590fac8371415321f2f05c08225418720e3904378a3f419da3ffaaa20c200414fa0ba12820962042dee0df737c085fdaa0830801053e8355c3eae0ad737c0cbcd4ab021e7d2a8090c042ce60a73054d90e0418760b7306e585bac41bd4381853e87b4c3ffe0ae3067191c04707d5581853e87ffcd2023c5f153b97a0415c67a810b818ac243cf236e70bc557a063fb60c3b0b3982dcc14e60dcb0b758857af5031fc9059a829f43da61fff05718338c2e0639e70f3c85ecc3f660dcb0fde82dcc2e7a0a6b1e495620610020a7d3380827d41bea176f05be8387c6b020ceb0b3985e2c56123b7ab380cbcd482014701865982e8c10861fbd0b3c8372c16e62caf1cc550c0614fa1fff0f6587f6c9a03167904218338aaa030a7d15848f5f42f160843190b5a406166a1ed30fff8374c2fa64200a080c3004166a1ed30fff85b842fc21f8104bd835ec130e0e4705638e6fc1ba617d311bf9080653fe0ae30fed820ec1876167304b982dcc14e6178b0665834ac2f560c1b062d85cec1b76170b072587d2c12360dcb0b7582c6c2d762b090f3c859e46c961f3513134a7fe166a0a7d0f6987ffc2e460ab30659823f418b60a5b072d8356c2ce6097305b9823cc14961ecb043587eac10961f730f3c859e45612337f90e387ed246ff0b35053e87b4c3ffe387f05718338c15660cb30421859e43d960dcb0b3982dcc2f160a9b05358ac243f6a247f965787ef270ff0801053e87f6c1876167305b9829cc1b9616eb0f3c859e41c860d3905c0833046b020c5e9cdfc20042e6a0a7d15ef8d8fc3fb6083b061d859cc12e60b730539834ec1b9616eb0b5d879e42cf20a591f1f8f17c1c860a43069c82e0416b20cc10f898d60412a61f2f04af85c2415aa0895064982e927c7f0a7d0f3e8edea6c7f0a7d0f6987ffc15c60ce31c1f879f473ce0c330fd98abaa707f1ed30fff8fa4c78be1ea3135182e8c19b63bdf9605824ca57bf0b35053e87ffc12320d191daf8f17c75be0ae3067187a8c10860adb0b3c825cc13953adf8400829f43fb60c3b0b3982dcc14e6178b06e585bac5f8220df9691859e41c860d391bbb8d60276bf0c03172f87f6c1876167305b9829cc2f160dcb0b758bf0442bf2d23102f859e25cbf167d04e987ffc15c60b2306918ab9244bf1ed506344f17e14fa1fff047e8b86c18b60ae30b398b85a40bf0801053e87d64190627f105c04ee7e4dee233295cfc237c421e0a9f1b4f4f67e3ffe0b9b134987e6a4b3f1fff063e8b80c17360ae31f4fc25cc15b61ea29b4fc2004166a1735053e87b4c3ffe2d2f06e985f4c695e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb31a0658ea6e05243293a548366c1736179b0fcd859cc12e60b730bb9829cc2ed60c5b0b858262c2dd6090b055885ac4855256a9067b88c4aad5308010fe482cd43d525b890b748859c3e921fe506a083022855308010fe4824a48252088125185d2a610021fc9043e831f4e15209292094822049d1170a98fe487b4cee520cf70f94830cc46263953052d5dca63f921ea905f482ac418160a0b0705859cc12e60b730445988a286531fff0bc587e2c2ce60973060585c6c1b361fdb0b4d82ac42d62087d063e95944b86208e2a094c7f2418524229043e831f416d216b106058282c1c16167304b982dcc1116178b3114c5daca69142298fe482cd41b36179b0fcd859cc16e6177304458262c121616b10b348e44ae05308010fe482cd414fa47490f4c826641b320cf7068082204a9920d9b05cd85e6c3f36167304b982dcc2ee6088b0bc582aac2ed6173b06dd859ec2fe60a2b04c585bac12160ab10b5897b24185209f11c8957b263f920b350f6987ffc3d522c1305f4837a42dd21f9310b387e342d6a08cd0706835448ee20c0504998298c18e554c98fe487b4c10fa24951156859cc18160ab105f487aa43f16363304b985ecc10e6080b049585e14186147498fe487b4c9d121f2906198d744462553498b85835ac131616eb2424575261bbe0a1704879052418bd55498bde87ed42d66173cbca4c7f24166a1ed317e09c52612d21e692f4485ef282931fff0bb685b0c1186085d28c485f5c17de0a9f3d24c8c4c18b60a5b072d94bc42ce6097305b982c2c2d16096b06758366c19161f6b042585eec18fa55892424c20043f920b352dc4830a41a7a09691e6e87d241bca0d89050082c84191a08ccadc4c20043f920b350f54827a419921f490ff283024140208c10fc682332ab131fc90f69892545de979898727966261c2217b6b4c4c7f242cd20d690452546262e3e1f9f1ab08a3c446255e898fda821cc2d794e89840087f243da61fff1bee88c4c18b60a5b072d8356c7e2a167304b982dcc11e60c0b0b8d8366c19b61fdb0b4d8376c10961f730b589ac2418520be906e882f4410fa1fbd05c083674aca226630b9e8238c1ba60862b584c7f243da61fff0f5482da43f221fbd2e1885af411c60dd30f5155426166a0919068c82c6490127c09308487edc1c22094eb084c7f24ac12098f06278359c2d2e2c8d2c0455826f4125a09070887c5af4130e11063356826d8120e5b05b98212c1c220cb706db8ac22f8130a770708824dad81308012c048acf446260b0106408d9842d6d58098fc782e3c462548098fff87b0c19860bc3052f8379c17ee0cd734f053fc642260c00bbf8c23b4fbe157f1851e9a2c2cfe317311b0b51fc61af6097b2af856fc619923cdd04f487aa2e7e30b350fff823144e5a4750bef8c2134bbe30a8d04e65b7c6171617530479826eaabe32d130600597c613a61733050b8385ce3e169f18476927c6109a1fccb8f8c5f5ca7c20b5eb0f8c7a54152a0d4ebf78c59f413a60a2307118248c2e6666f19a1e82d7a8de30bc90be487e2418923e32a578cacf412221f8ea978c316c1cb6167305b98366c10962702a678c29f41306383caa78c29f41406090306025e3c6b8c20b5eac78c200414fa1fff0f4c836641a023990a078c2c241212276cafb8c2a8c3d656f719cc1833a29ee30d7b057d825ec188e3454a3b8c7ffc15462862adb8d2dc43f916b718bdd91e4296e316e90f748f94c1561637184008803465420a7936b8c2d042d614d71840082cd440c6200d326888c5af2e30cdd059b565c619ba0a66b4b8c29f43da61fff05718338c196617230f99831f411fa179b0bc182dcc99614671b038909c4b4e31fdb051d8b80c2ce61773069e9764284e31ed30fff82b8c19c61f23238882e8c12660dbb0bdd859cc16e6093b065d8396c77c160718f6987ffc1ba60ca3144182b8a9f631fc9053e87b4c3ffe0c3b051d8b80c6f060b730bb9822cc2d761f9b0729821f410a60be90bd18290c108965b18fe487b4c3ffe171b06cd87f6c18fa087d05718338c196617b30b9e824cc1852395305dd59ac61aba09b6a358c29f43da60c5b06dd91e44541209330bcd8f67c13660b730681932c62d760e52ba58caba43ce154b18fed828ec2ce617730fcd88ab2d1630a7d0f6987ffca0a2087d1156859cc19d61fdb0b6682b3419c60b0d0fc185ecc52cd5b318fae82d74136d4b318fff831f45c060d9b05cd85e6c15c60ce30b39825cc16e60c1b062d836ec1ad6091b0b7587bb4a2630801053e87b4c3ffe30e12818823f417460933065187ccc3fda0c1d046087c32946308010fe4826442cd20b81071087d22b8631fc90f6985ecc17d216bcaa18c59cc19d61fdb056685b3419c61f83058691c42a0630a7d05818340c3fd97fd1840087f243da61fff2ae88374c19660b3d0571820ec1876378304b982dcc13d2170b04c585bac3e9216cd046083022aba308010fe495b443fb60c3b0b3982dcc1116340d04c585bac18520969056687d2416420d88ab68c7f243da61fff0671922442f66093306dd82eec2ce609730b8d85a6c2e7a0c290b5e5d3462d9a0b0305715934614f209e50490822e2b1a30dbb145b5a34614fa1fff171b859cc3fb60cbb05718338c2ea60b53068185e0c8e2167518fc182b328ea32f35043e8b8dcd12228570b3990c0451e56351bea88f22471c17d51859a87b4c1b7623bd041a824caaaa316d90b525954614fa1ed30fff94c44127a0ae3067187c8c2e5a16b12d508302abca320e3064e5b9463f921f9114e987aa2aca31fc90f6982da42e5a4490ad28c7b4c1ba623eea528c7f24596a3ab4a928c7f243da61fff063e821f4147a0e3d1a06859cc18161fdb05588338c17d217b31b1987aa2a0a31fff06cd85e6c3f36167305b985dcc18b616eb051d893828f231ed3063e8f6d410f96b918fed828ec5c0616730bb9828f4fb230e3d2ec8c7e6c71596d91840087f247e2a7e911504836ec2f76087b0b3982dcc11e60c0b06b98312c4a297e91840087f243fb6) (ReplayFast.packedGroup 6 0x7544b6a2c34f4810a1fbcbaa2d0e1419be167d04e99f91417fa17fd05118388c12460e170feb99bc2fc8b0b350b3e87b4c13a60d3d0fde902147de20c5b052d8256c2ce609730bb99f8142d56169b0b9587cd41aaa16bd0be2836cc42660e230491830bc908b0aed042685cc4416960458600820a42cfa17f504068279c11ae0b1f0be685bb41b8e0d7b35c2c2c1c124e0c69059887af418d94385866f87f24166a1ed30fff9ede41a7a1fbd20428fbc43d860c5b052d8256c2ce609730bb9833cc2d16174b0f659f814191616ab0b9587cd41ad21e6906aa85d5411aa17490be29ee64f5d20db33974828342cfa0bfd0bfe8385c3fae321305768213412f63e7104e6502163da61fff338282b8c19c60ca30bd99ee62ce0b0801061d82dcc1b9616791b11824e41c722e1b0fac82e02fa0b0b35053e87b4c1a7a1fbd3f02859cc18b625531f788374c2faa272d15188906c127208fcbf02c2cd43da61fff043587ed410e67b99065196812f40b5c052102568163ffe1fdb05718238c7de26205966891da2840b17ef066f94012b80b0b3504ce9c0141c2a0e5d0f698297c17ee7d39309c920161ba644b8b802c397453055005859a87b4cea721fd306e9932e4121e69f9060a87f9418be4bf92dfcc34441c9d6bf98b3d933c297f317350b3e82ff42ffa0e170feb82f7c3cde0e4f0b578314c178a7758a2fcc366c3dda1673060d5a7e6d1f20d9b0fcd8216c2ce617730479829cc18b60dbb051d879ac47860b350b3e8274c18be0e2306918385c3fae0bdf0f378393c636a0d11141e9f564185e1fd9041a8ed4cfaa168f9924a94de4f6f20d3d0fde832f418be5f798b3e8274c1c46092307278344415da3334bdbcc59f417fa17fd070b87f5cf1e153798fe482cd43ffe6e9919469dee43f7a09690bb4834f494f216730f95821ac3fb6093b2f5087ed419c63ef10f618396c12b60b730bb985eec2e566ce905ef9ffa4cbe14a7986658316c7de2272d3c3c87b4c3ffe0ce32c3c87e8c3f660ba3045c8a8c2f0f326673230561e614fa1ed30fff8338c15c61fb31c1f981842e060b7306e589c4aef7308010fe482cd43da61fff043985ecc837216730b4585d2c3d96086b0fed87ed419c61e6906aa85d547de21ec30ba48296cf5d2097305008322c1b1141b9840087f24166a1fff04458316c7de20ce3061d828ec16e6177304c58372c2cd616790fda879a42e920d2106c4532e6166a0c5d070a8243c89731fc9059a87b4cde72087d063e9a34410e6176913b08c7c43f696f398f6987ffc1b36179b0fcd859cc16e61773062d85aec1476276105a9826cc19c57d398fff8370cab325e9939f85d4e6f9b2090f06ef82f7c18ba61391bc182ee4efb171398576927c2a27316ed150e584e6166a1ed3062e838546f066a3926ec8366c2ce60c5b06dd89d8497b16a3984008340411027439063e8e3742ce616f30b45930e615c23cdcba1cc366c2f36167305b98222c13e6098b06c482b841991503986e1831e480731ecb06e597f662ce60b730bcd8b8daefb31ed326ec8366c2ce60c5b06dd8ef0c97b3697104995cf6615364768a9ecc5bb4151a0ad1041689304dbb33bf506e353766166a1ed3062e838546f060c7d37b482cf4611149d9859a829f43da61f7d0b7187b8c2fbe094f062e838541aa60cbb0b5d826ec2ce60b730479829cc2f360b8b19468f372f9b30a533cac8377c166a167d05fe85ff41c2e1fd704878317c3cde0c5332ac85cd41a220bc53eac85ae4f6b2775986498334cceb30da727b882e9af6b30c01041485cd4ea321f8104c68a7c4c1320dc6beacc20a42ef2178706bd82c1c3d8e2192b2acdb964182a0e4ebcacc20a42e6a167d04e98378c17c61fe3068b830dcb0320d6eb72cd96641a1e09ed3ff487f5c1802082907279ba64651a2f353dcc82cf43f7a0cbd070b8317c2d5e1e6f06498314c19a60da705d3835ec15f6097b058387b1c3f8e321306348a7c41c9234e304c69a1a413421f80bdccc7b4c3ffe093306dd85eec2ce60b730fed8396c7de2430105718e79c52cd559999e189252cb330b35051287bc41aaa0d0f062f827b41c9e6619059e9b264bd33328d374cc29cc3ce60d730fb9859cc12e60b730479821ac1b361fdb0b4d8212c2f760d5b1f789e3a2d933169f0feb8385c105217350b3e833f43cde0c533a8c8c84cee32609986bd82c1c3e8e1ec7063482094803177198b9a8261c1c8e0dc706d382b4c2eea0af514f882a34131a0b5f0bec8e4044e5a22491f785d4661052173504bd82dec3ef60cfb06bd85dec11f60afb06d38271c3e0e0cc70569831a4104a1e7514be59866166a1ed30499836ec2f76167305b987b2c3e56086b049d835cc16561fb5194687f148cd217250bac82c4ab0330cd306d3835ec160e1ec7063490066126a297cbff4c30041052167d0ffa8303413ce08d70b9787ebc19260c5306698369c1af60b070453831a41c92169cb6f4cb4d418d94de98b3e82ff42ffa0e173774517a62dd616ccbcf4c20a4160e0a87050c831a2e3d308290b9a82c1c3d8e0c69049a82b92ddd31fd73f7853ba614fa1fff04718260c15c546e99aa987f6af5d3080105c082b641a420878b974c200414020ac106c485ee414c95ce98616822b2d9d30b350f69824cc162617d50fe285c92f1d31fff05718338ce3424769069e87ef2c1d31ed3063e821f4167a2db4b7b4c31744ec26971346855da62ed22fb51c6e51da63da617b30b5e56da6100216b12b34826441c420b80b1b4c7f24166a1ed338a482b22dad30a030471535a612227569959e82cdaaad308010fe482cd43da61f350b59824cc2e7a0abd283485ba4e4d21748af34c7ffcaa1273a905e18317aacd31fff0fb682ac28cd30879160683492b4d3284705c082d6410f17269be34838941be23a33043c5f1a610021fff06048335414021f410b518e88c1062098504715a1a619a61e9d1ee18369aa0d30801059a87b4c3f6a1fe90b59832241512093305c087e4c74c60c73043c8f224117173a9aea49e622a753))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed30fff8338c15c66cf5062d8396ca5e2167305b985ecc1b3617bb1e1e5b3d613da0c5f3a7ad13d4a9eb0c7d28ba821f289eb0d9b1605925d2b1eb2e633e2a5a3d614fa1fff1351821ac14d6166b0b3982dcc2ee60c5b15858372c14764d01047e5edd6c40a30e0adbac246c14396b75859a999d4aaea0cb7060a89a8c10d60a6b0b3982dcc14e66554aabac2cd4f2ea0c150bdb5e5d65e6a0c7d2f3a821f292eb0a7d336a97cd2a2eb1ed30fff82b8c196656d0af3ac7b4c3ffe5a513dcc9ad5468196675859a836dc6ac20c15179a5a9d63f920b350614824a41a520a6937aa85b94182a17e504f287f5c12ba62350bdb820a413a67bb506ee82f742fba166f05578314c14920a9d064985c24114e34cf0b8e5eed62cfa09d3235a87ff410060de305f185f8c3fc60d33068b826bc1ade5eb5335a95ad414920e5f34dac5c2413920c071538835ec149a08a70b4e57ad62e6a16f517318cdf411a556b5bc5a829f2cd6b0e3d259851ad6105209d3221a9acd410aa0c55052a85ebc856b0b2f3e5ac324c2e1209a50563835ec3d8e64b586298292411c978b5b79a8366c3f3666d50b3985dcc18b60dbb051d97cd6952208fcb79ac29f418fa087d059e95b446f065bd50f3e9bb52d66b167d05fe8385c19fa1efd0f3785abc19261709269ac20a42e6a1fff06318314c14923db304e48301c120e0d0706bd82bec2df60b070fa387b1ce3d21ea70bd3831a43fb20cd325ca829e4184617751829588d63ffe1ecb06e5859cc16e60dbb0bcd830ecc86b60e90671510d6180208290b3e85e6418b209670f7b823dc2eee0c930b8483694158e16c72beac35ec2ef60b07050393552b7ab1fff386a82e8c19c6083b061d8b80c12e60b73069e838f41ad60dcb0b7592754f3ab09d3059985cccf6f149d58400829f42d9a0acd06468390c19820a78b76ad9b5418fa087d071e98b52cdab0a7d0fff85e6c3f360b730bb985bac147674d0b16ac200414fa56d10fed830ec2ce60b730bb58372c2dd616cd05668320c64861f8cb86ac29f43ffe4711047e8338c62620c5ab7aac7b4c3ffe2f35063e821f4167a58d13dcc9ad562ce617b314705cd56166a1fff0f9a8999c19c626e705715b55614d24794a6aacb98c18d2178904e4595561002098b06e582b2419921e790b3c87d04412561558fe485a2c1b362a54af2ac22c414d24894a72ac2bb45269765585f4821f2acab3bb1332ace78419da3ccebd2ac2004b4ab0a210fc65a9561002094106465c95618d20bc90be482e244e617c5596fd83002b8ab589104005b1562f0e084706bd823ec160e08071b415e1561b36179b0b3982dcc14e6178b04c59294280ab1fc90bf487ba442cd6f959768820029f2b0801066485b3416422b12a3cad22542e860ddf29ca8317a972b17350b8a98a52a72b090f3c4a82cd4eb2a0c1505ef936563f860e4ebacac2f7c3f864195072751656497a4c10bccac30042e6a0dc50f38859c42ea20a310fc050656ab326e9919468bcd42fde0cdf3e4a55a56d70a0828b34ac5bb41b9a0dc70be3835ec11f60b0704038c60ac52b093507248f2caf92b7b79069e9b5143f7a77b90b5e8a3ccd68a0a9abc4ac2cd41c2a46c4b44ad5314105148958b9a99f142dca1f75047a831d4c3ca0ba13ef282f7c2d2a0c950b8a9c0141c9e0801059a829f43da676150fbe85b8c3dc609e30f57825bc3de20d550b9287cac1156167304b9829cc11160aab0f458272c18d62f632d3487ed2ec2b0b35053e87ffca8ca2f352acc9ba64902a5e69043789cb4da8a6705067182b8cee8a1fbd059e9ee64707e17d50b818c42cc0c14815860082cd413c2081121f282b9c16ae1ef7067782cbc954a1f8106aa825ecfa0a0d7b0f778213415da0dc72ef850f96ce4a7aa4bef2c200414fa1fff052983174e3ca46c50f4c82664e2ca087906e1900e2e3cb0a5f068892762c3cb7ee5072e9cd92fdcb0829059a85cd414be17f7048f8217c17ce0ad70b7782fdc8d8a095f0b4a832542e2a1f8f0f97821bcab326e990f7883554651a2f353e8285e7c73c217fb06bd82c1c18d21ebd05989e7a4111217490b458362c2ce61773062d82f2c7de22b42b9b2c200414fa1fff213283174caca1e9904cc82c3ca0727164b2b2c29f43da646c50b7187b8c3fa67dc4b8b2c2004166a1735053e87a6417320d010440829dc3e2a0b770f78835541a4a08ab04b987bcc3d160b9b261c50996944a74650b9a8393c2d2a0bdeba32dd694a8cb0801059a85cd414fa1e9904cc82e642efa1f0f064a85c5416ee1f7706aa8b84c3e5608ab0b39825cc1556173b04e5831ac173608790fda85f5471ba1793063e82d2412c975a5aacc9ba64651a2f35235283004166a17350b3e87fd419de0c9f05cf832542e2a172f0fd783554fa0a6044a352d8a94f54b173505ef85c543cdd4aa58b9a8287c2e2a17aeb152c3004166a1735219299c9415ce1ef7050f9c4e4192a0aed23088371c2f8e0b2f06bd823ec1aaa097b04039f4143f021e710fa887bbace4b0b350b9a8274c16660bdf3dbc83254fa0a0d550b5750c9618020829059a85cd43ee208f10578838dc192a0aed389c8213410ae0dc705e385f1c1aaa0d7b0bbd823ecfa0a08a70f938201c2dae169d0f3887d4cf5214a258b9a829f43da61f7d0b7187b8c13c60917041b85c3c103e1e9f0b6f85f7c2d2a0c950b8a8253c3d5e096f1af185d7ca2720a8d0b768b6343ea224c0b3e2c2cd4f40a0de506ef9d712d78b098d0f84837642ea20bc1186883212fb8b0c5d06a98b24c6aa60cbabae2de714e00a46c5072e82fdaf38b167d04e9943141c460b330b998385c3fae0c5f2dfc9bb1615da713904268371c1af64b44a362c7b4c18ba6cc506cd9bce42ce638dd1bc18316c1b7630bd25ec5b3163da60c5d240293762a98b0dc70be3835ec11f60b070403831a455d27fe0a862c243cab326e9919468bcd4ba8a0c5ea7a2caba46c2d77458f6991da42f660a9b3dcc8a7fcd68b1673218052d1610520b070493831a43d7a0b310f36575162fde) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae2b31ec90f416bd463d8b9a837149bd217ef070b82bb42cfa09d338ae97f74109a0e23049187f5c185e173105368249c1a4e0d7b0bbd85fec16f632130b38500f61af617fb053857f762e6a1675064c820a4109a55dd0feb831a4d12a170706e685dec131a17473cee824c4bbbb167d04e98388c1a4624dcaaeec278410221fd73ceec30044e020828b4eec2c1cc9ba0d7b0ba885fec3ce141dd857682134ceba7add06e685f1cd12a08fb04688b642f5bb08290b3e87ffc18c61e8d04c69937418d208d10f388201c11f617c73bae87f32c9bb0c01058387c1c1af608fb0bfd87decb0ba1670b06ec30d4157a241b2faec23f44d362009062d5dd763dfa0822abaec251c4ee1675d841482a9c2d4e0d7b047d82c1c100e0c690468879c286bb1ed30fff99074702a1e790b39835643fb64301067182b8c47020aa33a2e5c576166a1fff0fea9e974f732241b0fd18338c3fb62e1b0b39828e4faa17a5d8f698374c731628f305b9828e41b961678a12ec7b2c1b96167305b990334dac1745d94b387ecc7c15645d86c682f0288bb0931187183732b0bb09310fc05a17615da0dcca42ec2cd43ffe168b0f458262c1b16167304b982dcc2ee60a73062d87d2c17560a6b061d8e62c17961fb50671879e474c6312319505b6763ffe178b0625859cc11e61fdb043d8338ca59a0ae2a4cec5cd41b8a08d10682586763f920b350614829a4915a16e5045a82854182a17e504f2820a42e6a09d3280e99074c13a0ddd0bee8305c17ae0e0f064f8277c176e0aaf064985c241532171d0b93964743e4d609dbf8e82a5cf9d97f1d8feb96c74ce3a611d050f9ec74165d671d863b87cdcf63b0c93258e56c7619de611d0f5b52c761052173504e99447410aa0a55057382adc165e1709054c82694158e16c72c8ec35ec2ef6097b05039dbd2a23b17b7308ec20a42e6a167d04e982f7cd66a1ffd06f182f8c3fc60d17057e827f4135e0d6f2f5a85c24b4da0d7b058387b1c18d209350bc482392c83b1ecb06e5859cc16e60c5b06dd830ec5411501d866f9efb4f9da59ed1acb822dc2f5e0d6f0bb3824bc192667acbdf6c3004105217350fb8823c419e20e37042b8225c1b2e0ad50649826942d8e177b050382a64139159ed84148274cf9da6eed042a8315414aa0a1f215a82adadddb0c010414859f4b9da17f504f382e7c2e5e1eb7064985c24835a17272bea87c9af9db68ad069b573b62f6e54ed05ef8324c2d5d54ed870b9e3b418a60bdebc76c5abc180208290b9a859f413a60e230691833f43dfa0bdf06e797ad42e120ad52d36835ec12f60b072136831a4140e0d07049a85e242ef616fb38f485b1c2f4e1fd905d28234c14b20dd9057a829e43f025fad0f658372c15420c2f0b3982dccf3d223bd0bcd832f465b95a6d8fff8318c180e0aa706d3921b4402d426d8600820a42e6a097b058387b1cf8aa0c69049a85e2415ca27e73fd6521b6105209c90be485e2476022f94bfd6c22843f015fad8600825ec168e1f810f5c82912cf5b08290b9a85d3c125e0ad50b84916b41af60c07056382694184a08c7047d87c1c18d22e6319f3516b610520b070fa3831a45cc60c250fc48bc4c134941ad8600859f4181a172f0b8487c72ed5b0e4704a3835ec2ef60b070ffd93d12d55b0a7d0f51823f44b220cdab156c5cd42f3e0acf168b820bc123e0ced0b9882a646c2e3ffb23f885fead15b44350447522b65e6a211704f682cd43da61fff276682dcc1ae60a8b04c58232c2d960dcb065582dac2dd60b1b072d82cec2d761e790b3c8f31cff9a0ae30fed820ec1476167304b985dcc2f1617ab06dd8e0541c96166b241687ef4cc5a0dd3046a8cdfacc5b0b35053e87b4c12660db3043987ed41aaa5c2d04a98220c3e255c2dba1697a048f2a0a5cba16c29f411fa23530721824e4199a77b9052e520b63f9209bd0bb482cf41a7a7878bfe6c20043f920a7d0f6987ffc2e0608fd052190c0410860a39069c824e42ce60ce305c085e2c3f960deb1c0a820ec16820cc10fa0825cc1c96081b056d907341966176914c350736166a1f69046a973a43d454ecd8fff829ac3d360c3b0bdd8338c15c66f4d2966859ccd19952cd853e87b4c3d9643010f3c85c0cf19a0dd30fd985ecc4d36383ebc66c7b4c53fe0932b466dc3348ed21fbcb866c7f24166a57690f69503363f92340d0bf48e62ade9b0b350f6987ffc1546175517da824caf69b0801053e975343d320999067b8203c14f2623527fa57536166a1ed3362694934d29a17d306198307c142a68f4b4a6c2cd4b89a0a1505ef545363da26ee0b0a6c2c1c3e0e0d7b047d8301c3ef62f9506e4559361b361fdb2a7a519362f16084b0b3982dcc3fb60e5b3a7a54936166a35610f6f828545e695c4db7aa9e5d2d89b1735353a961342dca1e95333a92134f2e9584d8feb82574bf19484d859a87b4c2fa60c33065b83054d1e95f8daa469ee342dba0a0f06f78227c15be410cbdc6c2fbc166a79750bf28279419be0d0f041485cd413a65e8d30868315414aa0b2f0bd7992d418a60a490f63835ec180e0da71dca85bd45e455e8d8b3e8274c3ffa0de305f1834cc1a2e09fd04d7835bc8e1a5eb505248ee54120e0d07057d85bec3d4e17a71e0b55236166a667527869fc34a11a610d0ff799c3410ed508d859a85bdcce1a0d36bf86c2cd4132a670d055b53c36166a09ef05db99c36182a7974a386c337c166a167d04e99c43410060de305f185f8c3fc60d33068b87fbc15be5eb53cba85f9413ca09af06b782924d369710d868785fbc8219610d8b4f90436d6ea08df059a82fbcf2ea17e504f298fd49fea17350b3e8385c19fa1efd0f3785abc192617090629829249a6a5eb50b6a8272440a60c070683829641af616fb053c87b1c2f4e1fd90469879d415c94ff58f6987ffc3d960dcb0b3982dcc2f360c3b063e821f4a7520ae2b1fad5bd418762e0305b9820f42dd60c5f0b66828341c2e16af064985c24113a17270f93835ec2ef6097b05838281c5cc676f5aaf885f22adeb) (ReplayFast.packedGroup 6 0x1f8cb249c59f417fa17fd070b87f5c121e0a9f072782f7c3cde16af25898317c18a60b5d12c48bdc41b4e675906bd825ec46c54b13a88998c4cd7867fd0b189c7ffca96222ad13b18925419c6167305f9830ac19d637c33311963c4d78549138fe4830a4bca951138400829f48c26525121949ff4411020d7d0bbe904a4ee5146138fff8230c2d866922b509c29f43ffe0d9b0bcd87e6c2ce60b730bb98316c1b7616eb046d828ec19c608e30ba18280cc0260b7d331185f0ac027090f053e9af0c11fa0b83062f859f413a61fff07118348c16660e4f18da879bc9bd20d110b518328c507a7d5106175378ebcaa1ea8baf1de30c8d467463062f82a7c121e0c010b9a859f4c2c672e3257185e643f3216771a118223c2d2a1fc305ae82f14e27237a306bc52b8e2fde42e2b971c29f43da65d630fff50b8eb9c621890b9a5738e2d3e0cdf0feb8393cf1c664e38fe182f7a89c72ae913185e38e1a220e17059a859f413a61fff05118388c12460bdf057682d74109a22e9105a97de416be09d10b98832f4185e087d0ba28d3f42d4608e2aeb1df98c1b361673062d836ec4ec26ba30bb185d4c1a061f3338b1c23f43d260932b0b1d2e8c80c652f0bf31c7f2418fa087d065e9998c18527da2b331c7b4cc4c66d830b45859cc18b638dd06d99ae8ac4c71ed304258d8cc16e60db3072d9ae8ae8c70cbb1d8996b0ac8c71ed306cd85e6c2ce60b7306dd85aec12660db305a95018e166a1fff046292e8c5e6a0c5b072d859cc16e6168b04259b60ad747276105a952e8e166a1fff05dc823147de27582bed1c7f24166a1ed30fff90154c2aa09e90b3983324681a098b05b9829ac2f360c7d0b59832cc3f6a1763046285d0cad470c5f3351c3974bef146a384009d48c2f161f8b0425859cc12e60b730b45825ac19d60d9b30aa8322c2d561f6b06b982b2419926623063e821f49e466bc30b6682b3411820b2105c053c8e10020a7d0f698266417320d010440835f42efa1f8d046685fb4191a363d0439836cc14ca0d88ba91d3b0ccc46090f28915148e166a1fff04629130ad2470b350fff83314c7515123853e87ffcd4466bc3043e85b34159a176305819208acc470801053e827d41bea08ccb511c2cd414fa1ed30fff9af0c2d9a0acd067185d8c3e8a0b032411831f4db06092d06598fa7c3d15482384008366c1736179b3c2a859cc12e60b730539835ac13160ac927ca8230419195bc3a9e19af0e3ffe16c304619e922a7870a7d0f6985b34159a1f832ce185ecc10c609db0b3985a2c1b366d82ace1c200414fa087d29788859c1b3608fd0590859cc2e1a33b0a761c5bac3dd60b730bb985e6c1b165f42ad61c5aec13760b73047985e6c17165f42a161c20041882094106565b30e2ce66154a661c85dca98574c38be283192a9871fff0bb69130e17864d82bc61c7f6c18760a3b0b3982dcc2ee6178b04c587e6cbe876d83043e5bd0edf2a6d82a7a1c5cf42f7977438bc58212c2ce60b730b45835cc651a0ac8a5a1c7aa43faa1fb4a9a1c30a4daa9634384008236462a62956aea1c31041aa16d438fe287c929a870a7d0f69823f418b60e5b0b3982dcc1b3617bb063e82cf489720932a0a1c384c12657e4384b4831f2bc871fff06cf8270c1c3d7643854c93952ac87345304005990e3f92093d069e8a59cd4870abd0f545290e2f0608fcb921c59cc16e60a732121cca34caa97c438f6994e0c1ba6697111f78b80aa8870b3536c1837943fca7fd0ac21d7e0c3ffd68438f6987ffcd2e246b1049987c8c174670d4afc1c366c3f3616730bb9828ec19c646b105715ee0e14fa1fff2828821f4a862340ca9c1c7b4cd1a2378d176b9bce477bd6d83adf887f229b070bb93ac1ded34133a0bef04878237cc33a0cdf059a8343ccbfa16e5050a830542fca09e50bdb9400c17be1e6f070b9740c3fae16af0b9a97c0c2dea1675173182c1c2e0e0d7b0bbd82a9c1b4e09c70b3e87ffc18c60a49062982b94bd6a0ad305a18224c18455f0385248314c2cfa1fff0631833f43dfa1709064982724120e0d07057d85bec3d4e17a7100b5740e3fae16af330185a7c2cfa09d307118248c109a0c01048882bb46ac646f106038241c1af60afb049387f1c88ba0a6cb301c5cd42dea1675173182c1c2e0e0d7b0bbd8369c138e0ca70600859f4f0061ff506068292418a6169cbc01c292418a664b530a682a9411a5500384148274c10aa0c55052a82cbcd7fa17aebbfecb10c55122242b3fec29f43da62a0d0fff56ff61246663cb5fedf2d4143d4bfd854693582e7fb0c010b3e85fd43fea0ccf383e82c7adbfb167d04e98288c1a462770b2fec20043f921735053e87b4c5e6a435d36ce87aa415d20dcf273e92df480fa477d06e9984f43f7a17e91cc582dcc1ae61f0b06e585bac14360d1b058d8396c117616bb0f3c859e46c960e43069c828e412720b81066082d646b021f2f04db82f9c15ae16ef043782254c559477dbdcc82af43f7a09ed3ade52df6166a0a7d0f69975f451e60dd3306e575f610020a7d0fff879f4860216730539837ac185a5ebd059a87ffc137a613d3dcc830d4f17a6e7d85d18338a9cfb0c010b9a859f4129a463d0bfa87fd413ce08d70677961f48a2272bd38ae8371415da1eb70fe782a64122217312d0883732b0fb0b1f203e87adce0fb173506e282444cd29407d840087f2414fa179d3ade87ef4157a09e90bf49ee6484ba485d1cc5879e42cf2174905b987d041ae61f0b072d8e49aeb7b0b35053e87ffc137a613d3dcc8b10c186a0ce3057190974707e17030f3c57af63f7a340d20668328c16e64c1106e5879e42cf20b41069c82e02e57b0b35053e87ffcee7a09bd309e9ee64186a241b3c5e8338c17465f5cbc5ec29f43ffe1fdb061d8b86c2ce60b7305d1859ec1b960c730521859e2ee7b08010fe487ffc3f7a0abd04f485fa4f73228f3242e8328c731643010ba482b8c16e61673041d8372c1bd609730f3c830b42fe61f41072893042c27b0b350f6987ffc1ba60cb30b599cd544da2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0b75944c43fda0a410f86516ae3da61fff2655859cc1b7676ab051e831f45c060b9b0571825cc3e663312bb55deaac14762e030bb99f642f5570a7d0fff82b8c19c6479105cd8f67c12e60b03068196dd2d95717b30671532ae3da61fff070d87f6c91560ae3051e87ccc183948ab853e87ffc1c360cdb0fed82b8c3d460d03058182872ee570c3d2295831f2ce57562b061e9ed2af6570b35070a9ed2ad6570d9d26959ff2c55a65c54b195cafd4df2a4d2abe95c29f43da65c110fff534ae1b3a502b28289ff2aca5746cb0571514ae14fa1ed30fff8366c3f3616730bb98316c1b760a3b05719704419c54e2b8ba8839343f01562b8fff831f45c060d9b05718338c2ce60c5b06dd9a10ac45717350b3e8274c1a460b5f061782b4473c217310bfd9dab41af61f0505a3821d4bbb9502b861e8b80c9121402b85dc9872aff970a7d0fff821f418fa0a3d071e9ee0c681a167306758336c3fb60ae3067187a8c8f221e7d058182eec3e9a09730fb59e952cb970c010414879c4588217fb0fc0835ec14123f62b0e5dd60c1b3a4cc30539835ccd2a6167305b98366cd6e146cbb3fe8338af5971fc71a3699d2ad5970ba104888393cbcd27582b165c2cd4176a2b090bc58212c2ce60b730f6587f6c1ae60e5b24655632e10860d64b465dc32c3da548cbb0658393ae1972ed70f9985d4ac1971fff1f7882b8c9e9621773cea53d2e14fa1e792a808d252ce9740f10be451d2e3f1279dcbda5d4e0cf8865a511f9e52d2e1ae60e5b2aa554d2e3eaa5f70b1a5c2a54ec85434b8f699ed4cbea60932b6a5c344c6aa14d4b85398316caa973ef13df95952e6fea09aca2a5c2cd4182a61632d288ca347d623ef0a8a5c5cd42cfa09d33ef99502cae16770b2a458317ca096544b05118348c16661733070b87f5c17be0dcf0727837141a2208dd05769a42aa8971fff1f7887b0c8f160c5b1e44834f42ce62dc2a825c7ffc18ba27610fa182b0c10fa0e5b14b382dcc109650d2a3c5c2cd43ffe3ef10f618330c18b63c8914b3859cc5b860835061e9362e3f920b350fff830547de21ec306618316c14b60e5b06ad859cc12e60b73047982c2c2d161ecb0615836ac10d6171b0fed8202c16960acb0f9d879ec109617bb0fb987ed43d52328d2ab45522e14fa1ed30fff8366c3f3616730bb98316c1b767d51051d824cc17061fa336b4823f2ee17085d2b6955c2e166a51d332e996fccc0160c5f0b9a859f413a66e0b04ce8288c1a460b330b998385c3fae0dcf0576837148216690bb89c82f1cd12a177b046895d7282170ba106889d60c1c9d6e0b8f6987ffc10fa50d30499836ec2ce61fdb067182b8c79121f233cea5882e105209d3042a829543e9e555105975d02ed0160b34aa05c2cd42e8651d32df99c02cd0170c5d070a9a342e0170b352bf99802e10ba6f95043e9a2c4a2ea55d106f29e30aafe70c5f327191fce1c9e7bf399469d60ab7e71ed30539835cc2ce60b730fed85eeceda57df38fe482cd43da61fff3d79993cc2e863e890fed952c42ce60dbb049987e8c106a46f3062e826f4ede6534316215dbce3ffe0d3d0b51942ca8de744533ac95ebce10ba56d328e98b4247d12087d0fed830eca962167305b9829cc13166f952a21593ce166a1fff35599e5ccd7a649133cea830f48ee60e1523388370c15866dd31e4487cd4cce67592a3b9c7ffcbae60cbd1a06859cc3fb608e31f448f2243d8656a2aeb9ddf4ca1656d73a2b985cf410fa1f1b04b982e6a8ae729171a065e5ce3f920b350f6987ffc11463c893ac9999cc3faa08350499821ec11e60c4b26f1599ce14fa63b33e39821f4a5e20d9b189a823f42ce66bf937d95f1ce3ffe547316848338ca1a63782aa39c200414fa6fb3286987e2c1096097305b98202c12560e5b047e82e0ce7656fb38400829f43da6093314b382eec170609730405824ace767084529d9c7f043fa163b38fe4829f43da60c293f59859cc1b361fdb043e8fa2417d20abd04998a59c17760b8304b9824ac10897eb3853e87b4c18b60dbb0b3d8d03411fa0933043e933c462696ab3853e87b4c3ffe0c5d0bce826f4922677d328598228c2d4622433bfe859cc18b60dbb0b3d823f499e20932a859c20043f920b350f6987ffcd4661673053985e2c1a960e2b06f585cec1b76167b0f54824cc3f4608e30639820ec18762c4304b982dcc1456081b04c5830b4ac6616e90be882e0418a242c3065683304118209050b5a85d22ac670a7d0ff48211415120a430fc95a8ce10020a7d0f6987ffc3fd61fdb11218238c15c621bd0fd18f2246c7a0933070182eec2f760cad04b982dcc18a20b4b06b982e04191217d10ff45df4e166a1fd5041a8d8f471ba167311215af4e3da61fff0435859ac2ce6177306dd828ec59796dd38fe482cd4968672d316845974e3da6178b0625859cc11e61fdb043d9db4aa3a71ed306cd87e6c2ce6177306dd828eceda76353049955b4e81a66bc2b369cc2f44ec20c5b2978859cc10d67b52b969c2cd43ffe178b0425859cc16e60c2b04358366c3fb60e5b0fda9bda411c64ee90f42953c4544550d38fe482af49bc540d391898fac4df295f538fe487ffc4ec21f4305619350cd48652f0bda9c7f24166a1ed3059e91782e6a70b35041a85e12c6a70b350fff85d143f460ce2b6a9c2cd43da61fff06e9826cc19c617630fa287a8ad2a71fc9053e87b4c3ffe0a730f39835cc2ce6097305b9833ac1b360cdb0fed87dac109617bb063e821f42ec60cb3049982af43d520d3d0f51879f416066453bd2a87d3288a70b350fff8338c3fb60c3b051d8b80c2ce60b730bb9829cc2dd61f9b043e9b64c182a0e153ec99ca4ce726090f37ca5ce4e10020a7d04fa837d43e997d93853b82e3c9b256d93ad28963429b27328d07275d64e166a1fff3af185b941b6a16b5060a838543fca0de53509831f410fa64930ba18338c3fb60c3b0b3982dcc2ed616eb21498393ce527629305ef54a4e127a3afcb149c7f0c18bd42938400829f4159a66232589822042efa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30fed85eec1ab6614785719f4ac19c57e47859a87ffc9a960c1525a59efcc2ce60b730fb9821ac1b361fdb042587a6c2f7608f305718338c1ab67d2b38d05d11e10d63e350b355911e3da61fff25c3914acc0e20c7d043e9d02c1a7a0cbd3cb58338c912217b3049985eec16e60d7323f982ee4e52656a2a5c3d561c626a0c7d043e885b4f3aa6f952bf8945d4c7f67efaaac3dbc1cf3a96587b0bd85cda8b0f0c010b3e9b21c2fea1ff504068279c13ee0cef064f82c7ced0e617b0f5b5da1e2e6a7b2b378382e7c123e0dc5056885bb4b90e28bd0fe182f34dbb25ebaae43d781c2f1d6c878600820a42e6a4107064882a443cce17e730839ecac2e2e0dc5378382f9cf20e5e0705b35bc1e3ffe632b26839be5414e60d7334a9859cc16e60d9b0fed9c7ec2f760c7d307482b8c2e466d72a683d8fece3f67efb0b398316ce9e97907868885bb418e20807047d85f1c44a96107b0bd8299a820f173506e29381abc0f7bf31fa69281a9c0f0a7d22bd8243c8bf61e7d0bdb827b4b00e79d4a503c2cd43ffe4d4b060a92d2c2ce60b7304358366c3fb617bb063e8338c8a9641a0ac03c7b4c3ffe63fb37ca829cc3ce60d730fb99a54c2ce6097305b9823cc1b361fdb06ed85eec1ab6087d057199ff4722d63fbb36a9193418fa087d28ba9510c566a0c3aaafdc7ffcef765fbaa2fdd87ece3f61673053991fcc2f6d71fb86cd87f6c83f561fb8bf792bea83f762fb063e5fbee10021fdb061d8b9f42ce60b73050082d8418b616eb1c089d64a95f7777b063e820f499f562fb8f6987ffc15c60ce30659965ea99f7167d04e98288c12460b3305af82b4419da0bad06138289c1af6177b04bd82c1c3ff64ff13a585ddee14fa1fff06cd85e6c3f36167305b985dcc14e60c5b0b75828ec11fa0ce30fc185edcf3aa557bb7ca82b32caf70d11062f515ee1292090f30bd565eeadc2697b8f698374c2f663d9f043e585ee1aba407aa0bdc30042e6a167d0bcc8216412ce1ef7070787fdc12ee167706bb82b44138a17313b568fe5284f708010fe0820c2b8f71735054c988aa98f70c01041485cd43ee208f10b6b8365c2f2e0a9906e299fc4708e16c8a03dc7f5c1c2e6fbaafddd1eec3f916fbb8bf78337cdb7577bbb5c88338cd6566aeaa3dddf66cacb60c2905b482cf4f736445b272d58eee165e17090be48fe8cc4156dbb860085cd42cfa7cbb0bfa82034163e0ccf255d827141c221735054c82b4419da5ebb8fff879c43ff6177b0513836b4135a0b23041e8b80c15c54abb8bc79ed34857673fd048f50aee80567ddabe5dc30042e6a167d3d1d85e643f3208590ffb825dcac7660bb0b7287a54f696088eb05dc20a42e6a0a9906e282b44aa760d790bc387e1c108e0c4706bd85dec11f60afb05838251c100e090711618341417920819112f554ee166a16773da6904ecfbb665110bfb85f94788e17090bbb504ee3ffe6b91201582b8c2fee0b2329b0558ee17424d830708859daf47709ed376d92b6c2e6a73db054a896242e6a0a993a1d85b3c5dee0b4eba1dc2d7c15a2783b0b8485abaf0770c01041485f24180e0a070703835ec2ef608fb04bd82c1c13f60c870403945343f620c69051887e043db2645cb9edd8f6cc2b6475ab1edded34f3aa7ddb8f6987ffc99860a7306b99a54c2ce60b7306cd87f6c2f760c7d307482b8c19666d72a0edc5cd43d2a089506d75bb6e2e6a595b256d9cb6c2dca1e9530ad85f3cca221f5ea56dc3844d59572db859a9736c2fca79d510eb8eedab9b717350b3e8274c8eb6258905118248c1b9e0b5f054c82b4419da39e10ffd8201c2ef608fb05138381c1b5a0bad048e85f228eb70c01041485cd4191e084f067682a641b8a248134ee8b1043ff608070bbd823ec190e0e0728a69c952b2b70b35040a9ed2a92b7167d04e98388cb7f9615b8b9a85b943d2a0a953da58353a9cb7200d2df99246aacb71fc90f6987ffcdae60dd3065982b8c10760a3b071d8de0c12e61773047985fcc3f360d0b3b2a96faa88b71fff06058242c1a1616730bb9823cc1b761f9b071d990d2bf3717870623835ec15f6097b05838241cb1e97b9b8fff87fcc1016167304b98366c3fb60bbb321a5f66e14fa1ed30fff831f45c060d9b05cd85e6c3f36085b05718338c2ce6097305b985dcc11e60a730ff985e2c19960d2b055585eac18b609db06dd85fcc2e160e4b0fa5822ac17560dcb04d585aec12161e6b33fe9fbacc136697112cf824cc1a0609b307295826e10021fc9059a829f43da6621b12cf824cc3cfa1703068185ecc13661fb326b89046c1852491b06b4826443f6a0b8128f58245493d617c505b28248418420ab0a48dc2004196216b10fe0830c282371fc9059a87aa4b7d65b7106e887ce4d4361fb506b29b50c19a96a1b859a85ad4d3d641eb04525886e10021fc9059a829f43da61fff06e985c8c3e660ab304318210c2f06637135f587aa4b7d60dd106f485ba417021fb534f587b943f8a08a507209b5c2b7d7446b04005afae10021fc9059a830a43ed2099105c08236493d645eb0fda83294643a0a34a2f5c2cd4116a51eb34f5c5f14634549eb840082084b6d151eb859a9a62483d71ee50fe25fbae10021fc9337582e043fe21669122e59bae10020a0106a0921ac19616aebaab587f243da60a3d071e9ddac8f22093306cd87e6ca3a617b30fd9859cc2ee645f9053987fcc2f160d4b0485916ac3d525b710ff48374490d5776b840087f241b76087b0b39823cc17e60c0b06cd8312c10fa5251353587aa48b560be90520887c2aad7456b3d35916aa8ad77a6b38b55e5ae3fb60a3b0b3985dccbb21716b8fff831f45c060d9b05cd82b8c2ce6097306dd8246cff56503112cf5e9aea8d645f93535c7ffc18fa087d071e8d0343dda1673050d87f6c16e66b710671551ae147a45f9063e511ae19625d430558561ae17424d833ab4521ae10020b810418829041a8216b0bfd5c20043da61fff051e831f45c060d9b05cd85e6c15c60ce30b39825cc16e617230f998316c1ad6) (ReplayFast.packedGroup 6 0x52f106cd82e6c2f36167304b982dcc1b760adb0b5d9fedaf4ef092b0b4d8376cb8620b850431549de3e9a0bed0729509de98ee0c7d0bcd95e5cc8c54c77853e87b4c147a0e3d1a06859cc19d60cbb0ba982d4c12260bed06d999edaff6f1ed335d185d4c1426091336a9824cacf6f296723dbc310c3e997bb7853e821f4a5e2179b047e82dcc18862412a1dbc7fa43d520d3d0fb45b6de10020c3d0706831f41b360b9b0bcd859cc12e60b7305398306c123616eb0f76820743e9a16cd052082884170166b78fde832f410d97ab78b98833b4be2e4e96a55bc5ac4caa26e50a95bcc584105162b7aaa387ffa856f5cb704a4952dab96f47370beb9931a996f0829325b85cd2a96f44b7245b592de2fae40b6a25bc20a410ce0ba93c939c99a916f17d7041485cd4f24e40b7b933836a42f521fa9044c9b89c1a1e4be7062f51cde136e0a670f8b8225c1a6e1eb73c9392f9ac66f1fdb051d859cc2ee60a9b0b358b2bc3f695537861491da2ca6f1fff0f519aab4adc20adb05d196e9ae26f1fff06e18393ac26f42c31331504de166a534b0fff578de166a1fff04f69b75c2e860dc31de182b0c3e8609c3052787a5c1b1e178f0b3b82d9c1ace0c4f0b4b8316c1cb652f10fc7859cc16e6086b06cd8212c2f760c7d29cb90d2c109e16e5070a82f94102a0b373cb887a3c2d1e0a493bf885c243f8e614d057d8b98c120e09c8b6ebc2004166a0a7d0f699495ce6ae08b50b5a8385417ca0a15040a8359c2d2e0b3728cb985ec6f1a0c7d043e996c48daf16730fe5838ac18b6173b06dd8a82410760c3b04b982dcc3e960a2b069d85aecdeae0dd30459832cc9f620e53067c8214c1c0a27110f3e82d0419b16f578fe4829f43da61fff04999b5cc1b660b6907299105c3e257357853e87b4c3ffe7657063e821f450ae61570b3987f6c19760ae3067182d4c2ea61f330bc18340ce1a961578f698316c1b7609330459897c4d2e176578f698366c3f366f390b3985dcc18b60dbb051d92f62a4af0b35053e87b4c3ffe0bd31ab08313c1b360b9b0bcd87e6c142a167304b982dcc2ee60c5b069d85aec1476175337cbc2b8c19c60d031df055e5e16e60a130b5d85d4af72f086b0f35859cc11e6085b171b54e5e18fa6643043e50e5eeb2e2b08becbc2cd43ffe1f4504628323aeb2f178b04258312c2ce60b73047987f6c1cb6087b3b4b5465e3ffe0b6d2c335065eb66275e6bf4bc2db4fa2d5e9785ea9805add2f09e92b8b53a5e19da3630bb4bc7ffc16da68971ebe51a5e69a22630bd4bc20a4160e32d0b54bc34ac155674c2b94bc7ffc2eda216d266150a5e10520ad133f885fec7ea20d7b04d48e442c92f0a99067685cd4178a4ac6b44bdf4ac15c54897859a8fbc4182a616306ad8bac465195f17b233829b2de2f1fff0bb687d848a4557178fe498c5c3dd21ea904259dd0c16e60d4906b999552c62f5a1739219f85afa2f167d04e982ff42ffa0a2307118248c1a460a17070b87f5c121e0bef067e87bf449ca4de8bf0bd385c1136179b27a15385e166a1ed3053585e6c3f6a16b30bde5685e166a1ed3043585c6c1b365548b10bc20a43d22370907285705e10520ced1cf096a9c13520cd131735105e1146088304825605e14fa1f0306465205e13a617331dcf5405ed4aa1f4cb00bcc98c1669401786298292417920a9d1ee18301aefcf1fc9059a87b4c2fd20c350fde824f412654be7841482534bbce75e70fd49499c176d5de7841485ea4a4ce0ab6baf3d979c2f6d55e7a9d982002cbcf08290b9a82a64c4ce09a905349eb9c9dce173506e782bb41b8a08d1317353b9e2e6a1f75054a87a5483ba0dcebd73c7f245a121ea93a238343cb6ce54e6b173c79c4100e08fb070385f2417920c4932e55539e18be09090be48301c120e0d7b057d87f1caece167d04e98388c12460aed35d3826347fcd57678600859f42fea1ff5342e56d9e166a17350b7287dd412ea0a950f4a82254162a796722b39c59c10de49670f975159e173a672abcb3c2cd41b5e0b6f24b3c255460c57167a73385bb419a21e710ffd824243e7a6f70a733d199c3cde0e4f253385aba8ccf084f0637822bcd64e6866a533dff1c9b05726786879499e1c2e62678feb8337ca74d7c678b9a837145c620ad10ffd8db0c135964679a688249a88cf08490bc49e772b0cf452723385a19e166a1fff20ed8353c16de0955072c9071c964e0839057189c443fb60cf90b3987f2ab74f231106715ae9e1802097b04938b812a74f17ef0600820a42e6a167d054c91a9c2fea1ff506068247c15da0dcd06e385f1cf94e0d7b047d87dd4160e08a70403859c418d20c190fc4832728d4f672722538317ab54f08290bfd8201c1af608fb05838381c69397ca784148371c3f8e0d7b057d82c1c120e349ca253c59f413a60e23067e87bf4109a0aed25a2835ec180e0aa7119985cd43ffe0c633f1359c9e2cfa09d307119bb1418bd6b27b57092c9e166a0a7d0fff9071c154608a3049c8a59c11fa59270bea9e2441cb5452785ce9dcaaf24f7dc72c355649e14fa1ed30fff823f452ce6b55062d5049e16a22d90bf13c2a543d2a0822b713c30042e6a167d0bfa87fd4101a0c0d046b8267c2dfa091f0576837341b8e0bc70fe3835ec2ef60afb2b4a87c9c134e0907048482c742f921f1d045e87a54112a0a92bfe3d071c127271c6b7e3c20a416f61f7b0bbd823ec2d0e1f071582831a2d78f0c010fc09e77416f60b310f5e8ff0afb8f0ba126c192bc2db8f0c4923a55371e3f921fff168488e042d461ea90fed834f414a24594b8e3d90741cb227132f635071ec83a0e59063c57b1e10020b350fff88e042d460e5904aa8dac410760c411bb852b1e72e2178704238311c1af608fb057d82c1c100e09071fc05531e178a634ab263d911c133a085d062e85e74ea8e0bb904589e7548a56167d04e98388c12460bdf062f8213415da0d110fe195a8c416a0cbd0b9887ef4185e093d28a55751e10521e713cca8f9f2ea8f7e4707275551e14e60d730fb9859cc16e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176306218924afbbf08010fe485cd414fa455f06b882dc42ee20ca904eb824043e020cd705cb9333c11920a95054c91d7cbebe1753366f836ec2f76167305b985bcc19d60e5b047082b342d9a0c430f81823f2d9bf1ed32c6f859cc1b3664df863e821f41166795eac6fc2aac18b66def0fcb85b644aa21fd9065c8b18abebf0cbb0b5d859cc16e609db06dd93fba8ebf0b53065d82aec2ce609730555822ac1cca0c57065c8954414b216d9069287e5aaabf0a9906ae8ee7a8abf679f062f5e57e1b660932acafc32ec2d76167305b98276c9fdd615f853e87b4c16a60cbb055d85aec2ce6097305b9834ac155609db06dd87d2c11561f1b056d85e6c18760c7d043e94a4c2f3e6c55282f9edbc1ba608b323e7879f4fd9e49cea82fc5cd42f8a1f2f0f8a85b641af21fd9065c8299410dd679f8f698237cc53e1673053985e2c1a560aab0bb58316c13b60dbb2b4f82d4c157616bb0f5d825cc16e61773056d85e6c18761eeb30cfc31f410fa7e9fa9499bd0ce43e4b1f23b7824caad3f4fef05b982dac2dd616bb0ba9997bcdbde17c5320f58a7e14fa1ed30fff8366c3fb6093b065d831f410fa0b530ba9836cc116609330bdd82dcc1cb6671f0689823f477c20c430bb18924cadc1671f853e87ffcd09e1f130681907da963f0a7d0f6987ffc1a56176b062d8276c1b761fc5320f82d4c157616bb0f5d825cc16e6177306b582b6c2f360c3b0f75831f410fa5293390f824cc196647cf0bb1879f43f06501705665c87e14fa1ed30fff9c73c2f661e7d0bb19307e16061f4d3d2a85b32c83f0801053e91fbc9fde0b730b7585aec2ea6684f047e87c0c3e9a5a550b6653fbe2f360c3b063e9d0bc10f947ef8fe49b7bc2ea60abb0b5d825cc16e608ab15d985e6cfc861724b6f7c29f43da60e1306899c58acbdf080137ca955ec15924f950b6682304b02d51ef840085cd4152a1f15068a9b5bc2ce60a730bc582aac13b60dbb26779be5415920cc92e77829bc195e16893d37573be9d865bc33ac9533be3da60db7119e87cdcc6de0abb0b5d825cc16e608ab0f8d82b6c2f360c3b063e821f4a526742f3db78374c8edf7ecf23e75edbe14fa1ed304999c73c3cfa0d1339e758dbe3da60b530ba98264c82856d6f8f698366c19763561063e821f416a6175306d9822cc126617bb043d82dcc11e60d7306259bd0c467a1f3706c98344c52cd7a6f86f882e02b4df1ed304a6921bc18b60e5b0b3982dcc1b360cbb0bdd8d58418fa087d05a985d4c1b6608b305f7824ca90df08df32a7832ec157616bb04dd859cc12e60b730479829cc19960d2b055582a6c13b60dbb0fa5822ac3e360adb0bcd830ec17160c7d043e820f4197a4eaf35578599c12ce0c97054b85bdc3dee0e0f04bb94a4ca95e1ff6a757c2e849ad209111d4383444131e0d673a315aabe895e098f06b385a5c16ce0a4f0f4b8363c191e52930427952be109a0a8d3d97512bef05e17ef05f7830042cfa472f0bfa87fd42dce09e70bab8235c193e0ccf29499ecbc163d472fad978373af65f0e5d334a56cbe2fae792f070b9b33c2cfa09d325179b4bcba5f0a2331155b4be105209d30fee8357c15da0a8d3e335e4be2e6a167505ba8285c180208292949928bcb45e0a910b4885f9c1cba0aed042682a34dbd27c60ad17c274c166663f6a517c3004105208f1057885b5c1cba084d054697944f8c1742f853e87b4c3ffe0db326a75e0be2e6a0a950f8a83454999e4b4f3c67829f4b59e75cf0f3e8285ca52647cf39e785aba8f9f1ed30fff8374c196608630bb15cf3e3f920a7d0fff85cf4660609690bb185c0c194975cf853e823f4d39e0a1729499c73cfd9d69cf84979273e3f8a5642b8e7c7b4c3ffe0dd30bd98d042fd9f1fc9053e87b4c3ffe09331c6e832cc13d258cb0bb156b3e14fa1ed30fff822cc126617b30bb18340c3d466ccf850b94a4a999f08010fe4835c416e208c90f8b5e33e10021fc9053e87b4c2f2a1f67072b834bc175e0cb70532839942d120b810f9c837c43cfa0d2518a982b22969f1fc90f69836ccfa9e1f290b5e5f53e14fa1ed30fff9353e12660cb31f4885d8aca9f0b530ba985a4c102617ef060085cd42cfa784f0bcc87e6410b20967054b8383c12ee167706bb83444d89e6a4f86bc9293e2f0e1f8706bd85decf52e09470f6a92672d89f1735053e87c541a2a177736a5823daf09f1fd720278393ad09f0a7d0f3e87a4c2f067ef73b075013e19be17350b3e8274cad1e1fe3068b82f3c145e0d112ac7826bc3e2a16d9056a87a94158e16c706bd85dec160e1ffb22715563e2e6a0a7d0689823f41b260d6f068a838d419721f650f638271c1af6177b0bfd85c1c89c5568f860085cd414fa167d0f699783c2fea0c0d04f387dbc199e1fcf145e91c3c2e5e0e130689823f43d260d93049987ebc1b760d15071a832e41cba16731db18366c1af60c7d0b93820f41a39470f8b9a87c542db20ad52a87898c455d20b070f83835ec11f6178705638231cc21d550f8bfd87fec100e0d7b0bbd823ec3e8e16c704239843e3d4a0d79065c83092bc1f5bf7070b93fdcf41d760f8f6987c4c12662c0b049d5e83e180217350b3e8274c14460d2306e7830bc1a22700f0b6c82b54d78a0b0507238251c1af6177b04bd87e1c5821700f8b9a829f42d5e0d13047e8364cadee1e6ea7fbc5cd414fa1f15068a85abcda961e6eadfbc5cd42cea0b75047a8385cc7ef167d04e98388c1a460dcf06178344455d20b070b838f30c1af6177b072385d1c720209790522507de66061762bf7bc7b4c3ffe08b30f998b80c2ec556f7871a832e48d2e3b62bd7bc38343e995af7afcd8ec8ad5ef0801072083104100952f784938349c1af6177b060385c1c5cc60bc8ba7bc7ffc3fb60ce323c882eec12e6169b23b4523de3f1a1f4cb87bc30042e6a167d0bcc87e6418b208f706bb829242d8a0e350bb28cb0c1af15b77859a829f43ffe6db738bb836d419c60ae32c21958ac8d627fcb0b398228c19d60cbb238885e0c3f065276b8bbd09dc10fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf92126679bd0c2f6df921840085cd4129241db054c82385c9821f01041085f141ccaa121070bb0483424370f70b3b704862cfa09d3066faf886144692c0ef10c5cd412e20e370f4b9bd0c2d2a4c7b044b6d8878c42167306cd8336ce39e087ce310c5cd414fa1fff05398222c2f160ccb069582aac18b6175b0b3d823f417460c730bb19c73c157a0b23056d85b6c12e60b730f4582bac173608cb065582dac16760c7d31a18285de042c82104b8838dc3d2e6f430b4aa00039043417b070bbdf03e0431fc90b9a8255c143e0d8f0f549bd0c2d2a0e3d04b482adc1626095d054c83844194a63bafbe0c5a7c19be173543e085f5cde860a990bdb61f062fae08010fe4859f413a61ea937a1829a41c7a09690589832942f8ad9c10500821043d120e650b9c8250c171a0e23049185edc16be0dcf06179eadc2e6a0e110b7087a3c151e0e3522339af1bb383080105c0832342f1a1f4ce4e0c7b4c3ffea6c15f6085d8c3d4656e1056d836cc12e60b9b043e6fb063da61fdb051d859cc2ee60dbb0fcd824cc1b66087ceb60c7ffc3e46090d2a0869b0614fae0810f6961b0614fa1fff05718338c9122178354608c4d411460aa32c93821f3a58309ed57a064b06b8f60dcef160c337c1c2e565505af60b06166a1735058c8ac24112e084b062587a5416e608f3072d821eccffa4c7af260c30042e6a167d0ffa82034163e0ccf0fe782b14f56da8c1b263bfe0391831f5d2e0b62306c98e458732c36c30614fa1ed30fff833ac2dd6167305b98316c1b760c3b047e9b9f41265af418f69aa5041ba617d7059a87b4c3ffe8741048c8285c615d8741dda0914ac5e11bb41e5a09931cb4a2ff81189a831f3968308010fe487ffc1c02172972a0821f41b360b9b0bcd87e6c2ce6097305b985dcc18b60d6b0b75828ec15c60ce30b919b4fbca83c5411aa98366b8a830b350f6987ffc18fa0cb30b5998cdc15c5a941df2087f6c147616730bb985e2c3f360a170beb8ac245c0658d1043e6f906166a1fff05718338c142e9241068cb59042fae4396eb20c29f43da617d7158485e2c3f162d0932e9859cc12e665370b8d8366c1bb61e7d0b9e8b0bc10c59241a448bb10418b60e5b0b3982dcc10d60d9b0bdd90683d8830a7d0f6987ffd50820933150487ecc2f660ba334bd9818410fa0b0305b9913d411d616eb32296a1063f920dbb05dd859cc12e6171b06cd85a6c10fa0c7d2a9b85cf3ff03617b32c387adc1a6e089736436be0610021fc9053e87ffc13dab201414087c4411220aa90b54838042e020e2942c082d4c19760abb0b5d87aec2ce6097305b985dcc18b609db06dd835ac3e36179b061d87bac15c60ce333fe9f4acda7e1e7d0b918218c2e7a285705de6160614fa1ed3734087f6c10760c3b0b39825cc16e6176b062d836ec1ad6081b069d85bac2d76175336f7bba05b6020932f740c29f43da61f3304598304c155a08fd064691edbcd030a7d0f6987ffc15c60ce304d985e0d15021f330b91886c42ea58a818f6987ffc1266296706dd8ec0c11461673176b60a0614fa1ed30fffaa40416a617537680a9204e6ae17d31351821ac18d685010b356920610021fc9059a829f43da61fff048cbcc0411521f01604082b8c19c61f330681b82061366178314b37020614fa1ed30fed820ec18760a3b0b39825cc16e617730bb582a6c18b60dbb069d85bac3f366def55808374db6031e930f8987c0c91edab018f69824cc11663d2ef980c2fbc3da61fff158490e5c7afa178b1684826cc2ce63783346582b8bda031fc9053e87b4c3ffe1edd04ee82f4c177a0d9b05cd87e6d0a03167304b985dcc18b60d3b051d9be5b52031fc90f6987ffc19760abb0b5d87aec2ce6097305b985dcc2f16176b062d836ec1ad60a6b0bcd830ec3dd60ae30671a28050c021edd04ee82ef30c030bef0400829f4fa562b0904809b4fc3cfa4c1ec500c9a8c6ac27356d900c2cd43ffe0b450ba287d14118a0cc50bda832d43d6a0db52d3799afcbffe47ff04b887e9c1aae0dd7056b87a5cc53e6f7f0b3982d4c14e6178b0b5d826ec16e608f30bcd82e2c18fa087d37a1947bca5268001844b8384498f55fff8f6985c4410ce0ce7040b9cafc17cd47ffbbbf917fc3fce1ed705078227c3d9e0c4f1ab087e7c9e7e0d9b0708859cc1b6e0a733cff517fe17de5efebcffc2e6c2f36097305b9835ac131616eb0b5d997bc2ea55effa67f87e3c1bce17f7048f8335c159e453f279f836ec10f60ba1159e859cc11e6168b06cd8312cbe854cff8fe4913fcdefe0e29329f513fe3f920c970bab828a42d2e0997279f9b0fc1c22593f36f89333adeff453f160598a7aeeff0c010b9a859f416a60cbb055d85aec3d7609bb0b39825cc16e617730479829cc2f160aab0bb58276c1b760adb0bcd830ec1be61eeb05c58d58418fa087d0b4f931fc2f321f99042c8599c192e16f7070785fdc12ee0d7729499bd0c3fee0d370b9882a64852d4c7f85f79bafcc0fe0de7042f8335c105e0acf30af82e84e8c62b3cb03fc285c10021fc90f6987ffcfb7e09330bd99c87c2ec652930496835c416e209010f8085b34119208e0bedfc29f43da61fff049e832cc2ec669bf05d082b343f0647ceb4dfc5cd49e7e099704e785b3ca3de6f432aaf85cdadd7f1ed306b385a5cfd3e1f8eb35fc7b4c132a08e704ab837bc2dde72bfb14f859cc14e6178b055585dac13b60dbb229f82d4c157616bb0f5d826ec12e60b730bb9823cc15b6179b061d87bac1716619ea79fc2fbc142e7ddf0b458262c1716167305b9823cc1b76179b04dd8d58416a6593f0ba95b4fe14fa08fd064687e0c3e99653fb61f914feb27e595f0ba9564fe14fa1ed30fff970fc1b360b9b0fcd859cc12e61773062d834ec14766def251f87ccc18264a430bb1528fe14fa1ed30fff824cc3e2609b31e08570fec9be1ed2b61fc29f43da60dbb05dd85eec2ce6097305b985c6c1b361fdb049d832ec1bb60e5b063e821f42ea608b306d985cf4d7be1e7d04318bbf2d7bf0a7d0fff8ef8411fa) (ReplayFast.packedGroup 6 0x1734e8e8c5e2c10960c4b0b3982dcc11e61fdb072d821ed3da361470fff7bb463ffe1f9d04e1a0d431da31fc9059ab9b4412320d1951a879b4618fa087d5568838f4147a2967055e8285d86a21fc8d568fcd44142e1fc9041482cd42e6a1ed36c68828a42ed20b3d3b858a59d96a208730fda85b9541a20869057382d5c3dee0cef06c787bbc156e598905e282a64902dd8d18f6985cf41ba61fc90b5e82ca4ee167b530b72b2d442fdea0d18b4f87f5c180217350b3eb5d442f3209670707859dc1a6e1ff72cc49925baea3173504e982ccc1c2e1fd705ef82d7c1c9e17b72cc482a64178ac8c0e5a8c25741aba0c76f9a8c7f241a7a093d14b382af546a30a1761a8c5f5c3d518351859ab88442dca0db505da822d42d6a0a1746a8c5f5dde2208df61c882e8417de0801059a829f43da61fff3263a2e44e52e216d189a9715418fa087d041e832f5c0a20ae30671922450d823e890591832cc2f6647110fc18210d618209330fa6836ec177617bb0506825042ce6097305b982e043d56096b0b5582cac2f820821352a9d3dcb6ee0ae934f587b9558a29c510b4fbb14338a3a121069b7b1462fdec450d628c3004105217350578838dc112e1f5d052b82a64802dc451870b8337d50a217350bdb896241532e2c0d428c5cd4109e0b3705478eec415321ec5332a781463f920a7d0fed820ec18766b910b39825cc16e61ff30fe5838ac18b652930515835ac2dd608fd352ab67043e9a0e43357b87e0c19f2084505f49579b1723a8c12448914ac3fb62e03043e859cde421c391d4c8bb6455182452b063ea544410f9ed918fe4829f43da61fff049487ca42fa60c3350c882b8c19c6f6917d489cf642ce60ceb06cd8cd4b53231fc90f69a2a4412521f290be9830cd3d22a1918fed828ec2ce61773054d87e6c7da19e91853e87ffc19c623817d48bda4610fa0d9b0bcd859cc16e60c5b0b7599d4411f9fa9192a9859cc19d6171b06cd831f4f6ea173cc548c7b4c3ffe216d36c88c4d418fa087d4e4882b8ca2ea0cb3335a9ee0b39230801053e87b4c3fb6083b061d9ae442ce6097305b987fcc3f960e2b062d94a4c14560d6b0b75823f5b3820acd0b6687e0c1c86178d066085d04120a08050659833e4c7661fd104227bc463f920a7d0f6987ffc3cfac511336a8d58418fa087d41888228d04220ae30fca87f6c10760c3b3f48859cc12e60b73294985fcc145616eb6b0885b3306231fc9053e87b4c3ffe95110f94830cc8dd20ae3058185b346aa60ceaca88d34ade42216732b26714463ffec611045182b8c3fb6083b061d828ec2ce6097305b985dcc14e6176b0bf9828ac2dd61f9b2e2a8d58418fa087d05f787f2414fa52933d2a87d35ac230c830b868241416d20950e308ec8443fb60a3b0b3985dcc3f363561063e821f417def211a949aa30364233b03046f82fbd5181e211d7c08237c17de8c10c108c29f43ffe08a3057189c4418760c8305b9917a318230b35053e87ffda5820b450ba287d14118a0cc50bda832d43d6adde10f3e85fbc1c9efbe147d0b8045efc1d0118b3eaf88413a5e011860085cd42cfa17990fcc8216412ce0a970707825dc1aee0e1135277df862e6a0e11054c87f5c2d3e0bdf04ae8385dd0c1fbe18bdb8285c2faef8e10b398366c3fb60c7d71f08cc0ceb26695337ca78f863da60dd323e7bfb841bb62d5337ca777863da6916106e9ac384142eb1e0c6f0c257419be0dcf0600859f413a60d2305af830bc15a223333c1d8301c12120b0906bd825ec647a7a96d8f0e9b841742c1e10b4bb5b85dac1c1e1870896625fdc308010fe4b5b8416e20b2926678859c2d7a168b0b3982a6badc35cef7c709b30c6c65a6e1870b87f5c2fde0c010b9a859f42d3efce10bcc821641c1e09770ffb835dd91c20ad10b9882dd4ed5a0d04fe70c20a42e6a84e10f8c8326419be0c690583835ec2ff60b5f06768373c15a23a0906386138619be98e0fc70c29cc2f166f952e77663861b9e167d2e978274b91c30c014cb0859f3e1c3c8c105af6c38610021fc9053e87ffc127a2afd0651831f41b360b9b0bcd859cc12e60b730539834ac15560c5b0bf987d2c1156081b069d829ec2dd608fd125187acc3f061783042182b343e9a7af71d78834342e260e5105148cc8c17021fc5041083593dac317350bc782d9c3d2e1677042782cdcfb2e0a8f2af882b44153217310676900f412f599618bcc87e6410b20e0f04bb87fdc1aee1731214b64587b5421fd74f308285c2fae17b70f69aba843ffd9e618600859f412928fa1593085e643f3209670f7b8383c111e16771159838441af2095d0bc38311c1af60afb05838241ca56db2618bf785cd41532169f050b820a42e6af8610708bde842d2e0b6705279f65c13520a690f6a9b6dd5742340d1169859cc107a2a16fc30c385c17be095d0727ba1861802167d04e98388c1a460b3306e7830bc4666173106038381c1af608fb04bd82d1c100e3a17191e839131f4361f10b9a7de8618021735070885b842fc20b67052782a3cf3ba1f8136e385cc41a6a6fc6d5d0c20043f920a7d0f6987ffc10fa52f106cd82e6c2f361f9b047e859cc12e60b730bb987fcc2f160d4b0695836ec2cf6170b072587d2c11560d3b04f985bac1476093331a182c4c17460c730bb182e4c18867bb7059687f14159a0d0d05928238484f60809041090edb5d43e6a137ca835ccd2a60b73238885eec5011e6a1853e9d64cb9de47110fc19aa442f15daa1853e87b4c3ffec9c15f9087f6c10760c3b051d859cc12e60b730bb9829cc1116178b0665834ac15560c5b0bad836ec3e9608ab06b5834ec131616eb0fcd823f412666343063e821f417460abd050bbc085814209710f4bb7884de860e11044b702862cfa09d30511b20837e430801053e87b4c3ffeb62114b3824ccadc20dbb05dd85eec10f617630b39825cc16e608f306d187e0c2de6168b0ba587cac12d60ceb06cd85aac1ae60b2b06258285c3e9a0acd31a1831f410fa0ba1352a825042fda0bed0652b78842fde)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e973ca462e263ffe094d4c449fa5cbc6d9389f4c482dcc3d360c3b0bdda56254b12328ceec4c5a2c13160b8b0b3982dcc11e60c5b06dd830ed331195898fe4830a4c6d1a589853987dcc2ce608f3065d8356d0a61998984dda14c3d3130d7321216a6270d12f18904f6bec23e3139189072ea6cc4cd619189859a87ffd6d125e3705a282314fb2e1e970427827b56402174304e194f643f1db6898fff85db41c9e0b350fff82314fa2d86898600820a42e6a099d0fcea72243ee208f10f4b8225c15aebc890b6b82a3484c20a990fe38d1b43d91bc898fff82db569119c898fff85a7d91120b6d5a44be2243f1db489859a87ffc118a0dc326c198adc401a42b6fc44c22c5311271373af366226166a1fff04628393b91130b350fff9f45c118a7d970fc782cdc97fa084ee044c2cd42f6a2b09658485e2c10960c4b06de859cc16e608f30fed8396c10f6bdf1316569c2617721fd7698461c276402a8c0fd84c7ffc16daf4f159009619bd61358676eb8ab74396130b3505da85ed556e22b08e984c2cd43ffeb7f105a285d143e8a17b506dab14241ada0b6d0bb685a7c18be167d04e98288c1c460923117482d7b8a130ddf0b4fa1025c412099d4904830bc1b9e17354884859d416ea08f531fb64426105217350bdb82a555e62233306038281c1c0e0d7b0bbd823ec160e0b4704a38201cba8efa090698836c4dbfa0c68fd04c20a42e6a24232eee6682618021735054a886455e621f790bbc87b6464799209862e82f7bc4130bdf054fab024101e356106cd859cc18b6276150046b026142e17d705f78243c13dab20113b085d0ca5e20cbd3351610276762e80905ef87e741c3ec808f404fc02417bec809862f8243d3661f0098bb78367c1c3e5e4340049ce4b401309ed590070026ee168350c004c33ac2dd61eeb0b3982dcc2ee609db06dd87aec9fde0b52dbf8f95c4129a0ddf05ef8237c142e17d70fff82fbdbbe22b090bc58212c1896167305b9823cc3fb60e5b043da6dc5d6e20a9f0487af7c64ec29ed0eef8f6dc415da09ed0487b47c4153e169f0b3e8274c1446495af2f8c2004166a0a7d0f69a2304b2b673571bc6996c4116a16b505f2831f48dae087ce8f8f53c4153eccf104ce85a7d9de217430bdb85cd4152a084d72e887f339de362b7215bbbcc42f6e0c010b9a859f413a60a9507118248c109aaf3172e883734131aa2f10fc087cc419420c2f297baacc44919a2f18600859f413a609230426abcc414da1f81062494bdb99e35867054fbd3c64ec228f156e8753c6166a0c5d070aae3c4c0e2093d054f8c2f371e3a8f10ba182a7dbae2504ad478c7f24166a0a7d28cb9ee5c12fa0b7d73b8831f410fa2e37142b859cc6c7a168b049d832ec2fd209e90ba987ed4119209250f8979dc63ffe1f9b28e985dcd1b620a3b067176dc63ffe9b7185b6badc6153e7d16d5b8c5e2c10960c4b0b3982dcc11e61fdb065d8396c10f68530c1b8c21ac14d6ad710b35775c61b36179b0fcdab5c62ce60b730bb98316c1b7616bb051da14c3cae30ddf04f6a0ec54762b3b105f7af6c50f62c9710f87b2ec392e30b350f6987ffd8ce20bb5158485e2c10960c4b0b3982dcc11e61fdb065d8396c10f6175305a9b99c42eda0ae3115a8338bcce30bf7070fa14c38ce30c5f059a87b4c3ffe176d7238a6cc5e9622c3739c9833ac15d616eb0f75859cc12e60b730bb9836ec14560d3b0bcd830ec3d763637063e821f415c616b5040aa32c3c8e30801059a85cd414fa0d810f4c826641b320b9904fb85df53b6216e50f8a83454f72e0b770fbbbfcc57f620b554bd86fec6166a1fff6bd8a7cc4c02e95d106ea8de0d1b620ce2ebd8fb6c43ffd97b18fff981c53e620aa3138861ec63ffe5e4375d882fdc13861f0ef5d8f2ec536620c5ee5d8c7ffc12be176d44586cec6101e171f0fcfa6cc43dbda3b1840087a05836183b1840082a052361bdb185ef87e7418bd9db18487bc6c3db63f5b146d8969c419c58db1c85887b4beb631fc9059a87b4c3ffe65d328e9831f410fa0d3d142b9e5ac3d520933067187f547c067a76f8d8c20058362deb148d8c5a041bce9b31058b706c610020981066ba6cc4146ddeb18fffabac42eda0c5ed758e22c5e96296b139ab8387d61627392cb58c2cd4116a16b5040aaeac51aa20c5edd58c7b4c3ffe0e1f161b9ce4c19d60aeb0b7587bac2ce6097305b985dcc1b760a2b069d85e6c18761ebb063e821f415c68cb186599bd5be9631ed30fff981c48ce20e1f39c9833ac2dd6167305b9836ec2f360c3b04999b2ac10f988b186cfb0cc412bdb0b1867597f642dd590b1c05885ecc136630f1043e602c652061ed2ff98c2cd42faa09931c9867cc6d90e1e76f798f9cc43ffdaf3184bd87dec1af608fb060387c1c5cc62332f398d14aca62262b768e8919c5bc620ca3441866cc63ffe176d77686acc618160d0b0b39823cc18b60dbb071db8cc6ca561ffed198c217586631fff41a885d0c118616c311898316c14b60e5b0b39825cc16e6086b0b8d8366c2d36084b4768614c614fa1ed30fff9ae8c4ec217534898824cc3d2609b3047e8340c3ec59131853e87b4c3ffe0c130f99823f42f061f62ef18c20043f921ed30fffa48c411c60ae313b082b0c18b60e5b06ada90c42ce60b73047985ecc18160d9b042587dcc3f7a56691331834f449e192318fff87c8df862a43113b0bd0c3f8630c5b072d859cc16e60c0b042585ac42e5a6e50fa18c7b4c3ffe452b32a89984419c5a4318f6987ffc1266296706dd87d0c2ce6d1d1060592adb9063093d209b620c63ffe0ae30fed820ec18760e3b0b39825cc16e608f306a5837ac2e760dbb06b58206c14f616bb0685830b4c26e08010fe482cd414fa531105c08208418421fc1065887e443d5277e70ff4826f4681a0abd0f96822343cfa0c130f5985ad416aa6a971fc16b7463ffe2761056187d0c1cb62c0129cb65746bd2e0b34f2e8c371ce6c27acae2e8c7ffc4ec20ac30fa18c2f41cb652f126a182dcc8ae6084b33696c746a98e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1fc90fff9f45db6520d1119098393c96960b7b244ba092419860b730bbd85e7415da084b05ed85eec1a4e49130f5482135e452086d26c58ed0bb6538bc90fe487ffc1c9eb5c925a5a09241986099d0bce82dcc9226084b05ed85eec109a71390f5482bb41b8ef22906bd9362c124e66b6ea94c5cd42f6e1e95056e822c4fa2e0a9904889065c2e86b1d10b9a87ffc1c9eb5c91f7887b0cd4220c5b072d8373c2ce60b730b519395412d61feb0fed831ec17d608e30f62830b4185e3c896418824f43e5a3ca310116e8a63d521fe94d14c2cd417aa1fd50f3796bdc185df229859a830d4efce1fd504318d4f344530b35058c82a7d68520bb90beb8ac2410960b73072d8fbc4872e62cada14c5f5c5612178b04258312c2ce60b73047987f6c1cb6087b0bf78337d3f9217b72578a40a41c2eec48c814c7f5c1c2e79d521cb85d0c18be0add58e88393b3f931fff4d9888c4c872e0ce30571b8cc45a1217b705efb6f24c596258907088385da021dbc98f4b838450581ebc98fff82f0cc56e4cc2c5e4c317c2e6a167d04e9839741c460923059982f1415da713906e385f1cd12a0d7b047d83264824e6ba6dae4c7ffd13920e4f73648fbc419861ec3062d8396c2ce60b7306cd8212ca72e79d4c4e4e0d44c98e0e4f04149ed35b492dec905d482f9c14ce0add393377b27dd9286490f5b7bb2610520c5f6b64836a4112e0add313375b270c920bb720cb79b278c921ffed364eab24177292494d6482f9d9592b2c8cd64fb12595920c5ed564d78dc17bdcac9858885edd94920bded964c30041052ec490bc0832442d2217176524978dc1772ea490ba1bd3c44ec217e7062d965c42ce60a8d06cd831f4107a69f104769952b71930c01059a859f43ffe0b450ba287d14118afb490bcc87e6410b20967054b87bdc1c1e0d770b3b825dd0e92b7491a118384580120d36dba4c5cd416f20d790ba185a55c492088ec3a4d293c2e69fb49c6a4bf5241c2e17ef76248393c2f6ec009062f87f0c2cfa09d307118248c185e0b5d24227f52617420e4f0fff85edceb260d6341a8995eb1a931fff04a4a452506a208c34d988358d1f423c03070b85a7dd2920e1107277a52792920a1f7624725262fde0e4f0b9a82a643fae8de0c8a4d2bc41c2eae495f24bb125c4920a1edf24c5fbc18be0cdf26cabd9235c9317430bf78337dec931735762487a542d3e1fd73e088317b8c930bc341a861926f69ada492d98932dbb493bc4918b6957ebd49309ed2338b97c394930b35070a9931c13daeb0962e8649273662c330f124c27b5f6128708e124c27443fd1824986cda71248a55bc49ec24ad1247de19c4992c88fbc3d8930cdf53848237c17dee84905ef6d12618b60e5b06ad859cc16e608f306058212c3ee65fe0ec24dd60cc56e200cf424c377c153e090f050b85f5c166ac08954c4831741c2a8b890fe482cd43ffe9b310fc789e5c118ae98928cbb75c506e2ab716ec482dcc3d360c3b0bdda9624651a0cc90564929452712) (ReplayFast.packedGroup 4 0x9bd0fe0820843d5277e70ff46cda610020a7d46b482ab43e5a3ca3403487a44121a0b810fd8823f42e620b390617635a610020c010fe4820a414fa1ed30fff820f4127a0d3d04de824cc3d520ae93bf3831a41212a669047e82e8c18e6169305c98310c3cde0ccd0524828341a1a089d05c08324c2f8208250fc08339416a2097905e0699a610020a7d0f3eb5b04121a1e91066687ec43f1a0b216124629a63f9208290b9a829f43ffe1f790bbc829643fb295a9057187f6c1076167304b982bcc1a960deb062d836ec2cf617f3040d82d6c185abda94034820f41a7aa7a90f54823f415d2d6c1048682a0c18d21e910409895c467058069840087f243f7a0aad0f968f28c3d22621706a682e043f624dc704e8827a43e41a7a98fe485cd43da61fff049e834f4137a09330f5482e8d34520c730b4982e4c15a60cd30f37879d419260825325a6f6a610021fc90ba690b0c3e5a0b81069e826f43f8208215d14656a63ffe16a3065187c8c1b9e9a0931a8830bbb3530b5f44d48393c99862f0d6460626a62e6a0bc5240b6c6a62e6a1fff0ba182f0c462616c30727a492418b60a5b072d82f14133a0b4d0b39825cc16e621910ff587f6c1256082b05f585eec2ef223330fec8381c11f60807787087b4c3ffe0c2d76548298c2d460ca306e7823e412669a0939a9830bbd9531fff047187cb4195a093d0f488f22474121fb0f254c317d3152ec4905efa9b2418ba09110bdb662a614a6d529326385d0c1162))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd9e8d6f4c3004105227890bbc82ae47f7a1f8104bd82dec1af6177b072385d1db3d3f0e911b0be823d3d31735042e85edc15329108f8f4c38441a2217b7042e8317bc3d3a2297254a6cc417be08b1477485eddedd20ba107089530c1c9d8ee9b78ba8cc3edd30c01041485cd43ffe1e95054cac6a506a2099d1199abcc4180e0a0707038241c1a0e0d7b0bbd823ec15f616fb058387d1c3d8e092704fd8251c3e4e0807062385e9db35262b775e4b47448a560e4f05e2a29a561d216a306e7bc3a418d21ebd0598825b49c561fb0f874c2344dbf9b0e9840087f243ffe0ae30fed820ec1876167304b982dcc15e60d4b0bb5837ac18b60dbb0b3d85fcc103616eb0616acda42e9a42c30f9682e041a7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdfd05fe85ff414460e2304918348c16661733050b8385c2fae1fd7048782fbc153e08df06ef833f43dfaafe906b682db42eda24e505af8317c168a08c52dfc88ba35fd30829059a85cd43ffee1e905a285d143e8a08c50bdaae324185e0dcf072782675e3d2ec490b4aba7a418be1fc31e61ab7a42f0e1f870423835ec2ef608fb05a38251c100e) (ReplayFast.packedGroup 0 0xb350b3e8274c3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 128, 145, 207, 213, 215, 235] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| neg 72 ||| neg 103 ||| neg 106 ||| neg 107 ||| neg 117).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 235).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h235 : (2 ^ 235 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h128, h145, h207, h213, h215, h235]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 235/2=117 by decide, show 235%2=1 by decide] at ek; simp [b117] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (52, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 52 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b72 b103 b106 b107 b117

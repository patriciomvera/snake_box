import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011296305306026116) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 100615582834823) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241189))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884133) (leaf 130303739076749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 35737953443865) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137220976660575446774595718))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729796874311)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 57729796874309))) (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 51132727140421) (leaf 59928820162629))) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491847) (leaf 131405532684431)))) (.fork (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 47834326425623)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 149311194236051052899713198))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905775325369))) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4571565) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4522431))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4522457))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4588013) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4555247) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff32b5a2a2c0a8c11d457c738e49099049b40fe221ff8cad68a8b02a3047515f1ce3924264126d0c16a7df6ca105b7c6dc117b70ca88851202a202a28c7248b3f32af9945ad8143ff8ca0c04c8051b195481fe40730075d83c381f160faa03f7158183b8c1ff84034654d705a98d80773c3ffcca0c0e72073b039fc0e820e92071d1581839d414d10ffc0ffe07ff98e5cca0c65083285194541ce40e76073f81d000e820e8a074581d190e908e92071d18e54404ce39842c502df8167e0e86728ba13200b50073a6b03229dc14d605380515814500bf805a4039f239f90e88d611442987e1e9de59420a80b8e76ca10650f2d8138e54c16a639ec731650632841942809906395ca090ffe305d075e87ff18e70787c3ff8c6283fce0a688c7a47ff18e5caaf26392459f9931510a6087204378521d1adc8d73435e235bc0d740d7a037081ba01c4e0e33038c01c08278664d9705a880d81fe40730075d83c381f160faa03f703f780ee2d6064515814500f608f734527e49d829a21ff81ffc0ffa073501d881e2c0f9307d903f980ff08ee743f135819404c85a4053b829ac0a7056110fd9646e31c922cfc0a688c7a47ff18e5c122c0917024719255c16a0ff2039803aec1e1c0f8b07d501fb83a9807716b03228ac0a2807b047b9a293c3f0e54770fc5a36a91b5686d646b7835c80d740dfe037101c681ba60a8f42980325d0c540c725a1322858124c4fb60a6887fe07ff18e5c1ff40e6a03b103c581f260fb207f301fe80ff08ee76b032809939e285a42a45029dc14d605380515814500fd88f6647bbb58453f1694f9442b021680dac8ccb4810a1ae80ccc0dd3033e54a983ff03ff8c8d207f842d4639887ff18e5cc16a0b1702c481f181fbc1d4c2abc982c5c8908d6e435c21af11ade0d7206bd01b301b5406e8070b8361c1b2c070a038101351134ee3bd0244840d411ce047e49dc914b824481005170ee3973208390e90d9886ce46b7835dc1b0c0dfe06d71830c4d3c1005c72e643302082232808fce3d4c84163d804d3a36a91b5686d646d7235bc1ae406ba06bb836181b7c06e406e5837f81c5c071a06e9838af1f6c1005170ee39702082239d12d406ca46cb2365d1ade0d72035d036a81bfe06c4306009a78200a31e9c72e04d44cdd836a91b568dae46b7835c81aee0d860365036f80dc80dcb06ff038b80e3406ce071598fb4082088ca023f2239d114ce3af02610297813dc050e4547a18c40a54325e0802884b063d38e5c08fc8926046581248229689ee022718f798c6c86311a168c97863d38e5c14ce8c8e065b832e8d92c1005c72e63840427847e85c3b8e5c12d404b231e5a262809840baa4ce89d9385c3b8e5c134e8daa46b7836180db00dbb06ff0229909ac0baa452f018484ed42e1d18f48ffe31cb87e2c131404c203d822ea917760c36430b232380a606af6c72e1f870fc5a404c1b5686d646b901ae80da006e206e98293c2eb608cb0547a24ad95ca11fa9c7a05a89c8907fe07ff83c5dc16a39de198d8e4a1ffc635f1f5704a007ff03ffe4d6c1ff81ffc638207f781fe11fe6075e078781f181f560fde17c716c09146f82c6080288ca23b307fe3059982e8c628635f31ada1448150e5b7c6dc108068c6e8e0b507f3e37087ff983780e748a37a80b07fe305a873c51ff40e6a03b103c581e2e0f9303e503ec80ff463600773a28d8c47a3cce146f38f60ffc0fff07d9b82d43a141ff81ffe6354073b81d001d160e8fc61b07fe305a83fe81cd40762078b03c5c1f2607ca07d903f981fce07fa07fb18c55c6720ee7671ea132013ce1487443901af10fc48d7a0381138fb173414d10ffc04740437810e021428f3343f1235b91ae6e25a4513828a81ade06ba053b03ddd1ecc86cc037081ba01bee071830db1882d0fd88586054f18c6811960a4f9bad07fe0279013c01e8edf551ea762dac62107fe07ff83fedc16a3a4e0ffc0fff3186182c43a441ff8c16a0ffa073501d881e2c0f9307d903f980ff40ee7671ea132013ce5b7c4e78b8be90b45522a0802853443ff18b9d1ade0daa07138269d09a88c77463b27d290e048d7a035e040d40820896730070f6686ff180350a688b8743ff028ac0a280f6647bbb51dc18ee8c76462bb422829a21ff808e860de705a83fe81ff60e6a03b103c581e2e0f9307d903ecc1fcc07fa024481238c4e48b0b101322c580b101cf1715198ad0403ce295712d2bc45132c0a2a06a7a3d99199461b60695938ac3f64279c3e8e0481424022328092462aa46b7835b81be7834e08028daa03740269d151e884b04eb1b3a82f718a5513ce4e3e46ff237fd1ade0d72036601ba01bee06fa0240b74f08a5412090a6887fe100f38969144e0a2a07bba3d9938008a4f30db0366d0fd886ba054f0374c155e05a002b4373401a5686964244233280ccc0b6f034e01ac80ce406a206ab92d881ea684f05a07053443ff16d4d45d889db08ea2279c09e404f006b7989691e8e8f537128035b81b0c0a2a03f1383241ecc848070db01fb1153d838a0ffc04c8311e81f8997e29cf1021c01518150e04f0063d2122445d88d6f06b7036181be60dfe3064916500900c54a06cf3327c0b8285bc46bd032d80e2c31da0ffc05623104217b85e228cc606a7a1aa90a380cca0335034ac19a6197a310c042840912622603f6338ac404c07e8664fde7d85c3a2d9c08cc5d750240a17090d989f3742c4035bc0b940df30717063530b3c1ff81adc8d7346b781ae81bee0e27038c031ddc416ce2b03f62314f03ec1ff8404c3a320fd107fe30cb03d9914660cc603ff186d80fd88a9e30f22214c10bc10a146b721ae11ae68d6f06b901ae80d9806e10374037dc1b2c071802d00122411960a4f047fa239d36a80a8f4279022b874648a3e38008d9a46cda35c80d7406d006e981ff80b40048e04658293cc37e5b7c4547a2c2c404c8aaf093f373401a568696609c042a119940666111522dbc0d3806b2033901a881aae088a25b1024ad38f03d4e0ffc09db0279013c01e8e8f53609c1838924fc809a170e88ce031618690214204814366236690d9c8d9e46b7835c81aee0d7a037a01bd81c160716c3370b8746b7235d91ade0d7706f5838281c4e0dea1b63b1a51179e0bfb45db1492866301470c298840145c3a31e9c2b861642dbe216200912046605b381205baea06cc46cd2367916fe8d6f06b9035e81b0c06d806dd81bd01be60e2e036801bb00dec0716058d9859dc2a4cd5d465d81970196c040817730155018ec84d623462229917a4276a18f48c9742de60b685430119816ce04816eba817091b348456234308670850a35b91aec8d6f06bb8375c1bd60dea058d815c408cc0b670597a2cb918ac2aae0ffc07ec454f18438b6f88b0b1013384a41eee85a0093f234ad0d30c1380665019a84454866406a78341c32f41f0707a9a2978115404014d0a984b0090084814239023282084366d0d740dd334250482429a21680155e127e6e68034ad0d2c86984665019980cd4066406a38346c1a0e197a02470f39509108957023117161133c899b4539028284f9414d10ffc09db0279013c01e8e8f5344a982918827060e4020038388c1e005a03072849f846c623781201a203d10a6066443342120519940cd2045d034680d18593e08008973026621a010d028cca03330199019ae49cb0407a168096942c2cbeaa809a0ffc4c9f03f42161afaac1ff81ffe0e7703a001d081d160e8f03a423a4c198e051cc1630492305fa1b591b5c86ba06bb8374c1bf406ce2e9e0a8f8200b8315993e084b114d040165e18481881a8104112d41ece114d040144d3a1351109e0836082107fe07ff83b19c16a39ce16cc2dfe13d4058cb6f92f8514c25b7cafff38030c052af1207ff98165150c11d444f5013c413cc04f40739039d80e820e3a073da39e9a8ac073a7048a314c16cc0c77438a238a91ae406ba038d037e88df48c320b850c7a703e981c8192e8b670233181cd0b145d7505bfa32d831968c76435d01c590d8406d106bd132841b3c120618f48d6e46b9a35bc0d740e27038c031dd192e8c5632c35f374141053445c3a3ffc1c5c871846b781ae80d980e2703800632d6d8e0c77462d844290e7c8c5609ce828a812a60baa4319039f914ae0466bebb0fff2dbe2163040340b0f02c5039c81cec0e7f03a083a481c740e8665da980c81ffe048905b3980e9c06e5ec3452781cf9c07e54052ed04e44829a23ffc09905fc93007073a863d2325d43291a4218f48cb7065d8632d21ee2dfe18f48c8e0629831dd1c4e8d6f06f9976d9091216f21ffc0fff07f901cc00e620ebb078703e2c1f5407ee03a32be386ff68589058b96c09976a0fbf42640521ca7021f4703d8214d11ffc110a03b8a28ac0b45581a0bf8117245fb837f91ade0df730020be3ad8144291a80a0c3302c602c3cbb7339121ffe5ea72f73a11d0bf8c5b7c458594de4bdb85fe442fe02fdcb604a01e42c608068404c8b0f2601239c81cec0e7f03a083a481c745e630e890ffe07ff97f700e8cdb0242c4821bcbf917b0e1ffe058c100d080990b140b0f0739039d81cfe07410749038e80e888e866f61b2ed40b405fc92eaea01e903307d1c092412061ffe09db0543047515f0a2f8e44f5013c413cc04f40739039d81cfe0741074503a381d240e3a03a2239ed1cf4df0e2fb222c3c993e20a06f9b82dd8bf2edfa5063ba389d993a38aa170e8c7a464f831480ca005c246fba37ed1ade0d7706ff0386c175486110c350401429a22e1d18f48fff064ba38b91c5e871846b7835c80d740df703830385c1c4e0d9606b98632d0b848c774912a2498188e2084042984e7411fecc99430d23a19108e041105e982a780b4008e763968281c0e7c89530515029183f72af1146a7a354d19940cd2068d01a3101a43ffc1d0edf404585816281d0c8a9ebeab0481447fb326510a608d30208970c92338d25e0a688aaf02d00bc0c24fc8d2b434b21a6182708cca0333019a814d60538033201a100d100d4f06870341c32f52e724140df370244816f143288df342da035bc1bee170a08028b87463d215c4191c0b77065b0197031968c76435d0389d0e28871646fd0383c1c340d6f06b9035e80b84861a43650369c1b7c06e406d301b881b3c1225449308210182ebd39047fa17286d3c084704f70239d098d5bb20a688fff02f7030cc22e48bf71050237f90e008e8642db035bc0d740a9e0366037dc0e3005a00912ae8c810a60e87512e2161882d28aaf0535814e014540d2b434b2820519940666034e01ac80ce406a206abcb6287ff97b8913d404f42a2b073aadbe37b70bdb485fc2d813501672243ff853081cc60a688fff2f61280680b18058a0587839c81cec0e7f03a083a481c740e8643a221ce9a8ac8b460264157a91456073e45279738ae8cc14d11ffc0fff07f901cc01d760f0e07c583ea80fdc07466d81355d91fac8771426402d18abd48a2b028a01ec11ee6d477063b231dd0c6206328e5b0534463d23ff81ffe0a56053f81504b6f88b0b29bc979e81fe40730039883aec1e1c0f8b07d501fb80e8cdb026abb275301fac8589026412ed4290e1f740fa3979f40ee28b462af5228ac0a2807b047b9a14c0a8ee0c9743150c778200a1205978612021ffe201a14c2080990b18058a0587839c81cec0e7f03a083a481c740e8643a2378a1bc7e8474024482498bcc485fc100f21682eaec2e1d18f4de5046b7837dc1c2e0e2705bfa31d918ee8cbb10ca23148193e0c3645e982ea926c237fe18f48df306ff01c241c5c5e4005bfa37e91bf686ba06bb838a831968e1b063ba32de5db4476863d414d118f48fff039d35159168c04c802fe157a914ee05380515814500e7c8e7e452f814c0bc0a0c9743151781118ee92cf1c4f0534463d23ffc0ae25e02039d35159168c04c802fe157a914ee05380515814500e7c8e7e429817814192e85b40315031dd1c4e871446b7835c81b7c06c1036801b886d3c892b44b3812c422355888fba416d00c5576be08028c7a6ee481224bbb68c8e0298032dcbbdc8d6f0365037f822e40c76438b235e81b3c0481447fa211c473c10050d9806e1070f0389c090288ff4639a31d9108e05fc08b922fbcbac08701462d220bc1aee493e13fd04016eb10120511fe88472ee9242790d740d977b27040145bfb76fd0df88d6f06b9035b80da030fe08210401463d22dec12740cbb2eb10120511fe88470967810051b3e30fe264ca10410bf92ed6bb40ddac02335dae863d237f81c5c1172064ba2d9818a647a316ff0b672eba8b7f863d224e81976219442de2314c1be686fa46b7835c81c4e0dff974d048905b381198baea0b7f6ecb086510b78852a0fc00df38200a31e9196c065c0c65a65250d740a52070783868bafe8d6f0366037ac1c4e0481463b3326522e484180380a2cb91aef758e0de80dfe058d845c818ec8c36438a282101ae406f6165f040145c3a15c41bee86fc46fd235bc1ae406ba037a01bb00dec0d9b058d82cb9165e8481420c13a486f50b1b836626566e56c10059932930c082105a8028e174e122e4861805f3837f91bfe870046b7835c80d7406cc0374037dc1c4e0e33037d01c60ba3c0a8f429a23ffc09121b950639b74f1b94e8a270515039f90e7c85308e5b0c7a4240a249823b42dfe976a5d0b2e5681224091c5d1e2e8cb74bcb94f73220802853447ff8289c14540e7e439f27001119608ff44238142814360410463b220bc5efe1c520a688fff0527973cd14541cfa18f48a8f4ca4a1ba11ba686ea46b781ae81aee0dfe0384838b81c540e1b973d053447ff974041cfc8631029806525b9ee8a2a0527873e829a231e9144e5cf02e71373dd196c092a2e79a47cc5bfc31d90e2c8d7a06cf0122409245ca709030c7a4533032ec196e5ca70c65a31d90d74071646fd035e816fe8d9e049304818547a1ba11ba48dd34375235bc1ae406ba06bb837f80e120e2e0707038a81c365c2f063ba8210c61419d919de8cca0667834ac199c0d521788a1e88200a3ffcb9588c5b2e56812050900846604650234c0e888410454f011c81cfc8aaf2e57842190cec8cef46650333c1a560cce0cbd3ec2829a22dbc8dad2eec63d4632d0d740df606fd04278e61412091ffe08532e02a17b85e228bde06a7a1aa11aa48d534355233280ccc0ccf0669019a80d000d1a066d01a9019de0d6603460334cb8dc073e452781238119604886e2ca281cb8e65c6f063d2632d32928c76435d0389d0d8406d106e701c60213c0d6f0533a325d99428dfe0304dc3b87ff971bc32928532b8230c5bb8b104f82e2aa35bc1c4e0c76463ba316c188e5c5e429117185b8b0048e210d04f61db102949115412091ffe048e024437160b82439fa155e0b6f046f8b3e8241218f118f48fff06df01b901bfc07090717027b8091c04886e10039f994864a4e111522948b85edc32073da14c8192e864c032322dcae1ac2e1d1c340e36061b219510c247daa155e08df062f0b3e829a2277812e6265e170e8c7a4547a65251ba686ea435d035dc1c540e1b063bb2c08192e8630093d18c2829a231e9b8268a7f0529014a844548c9744ef8254c0c62099744b9469287ff970301cf6844a05578edf509745a9e14bc1949455782dbc18b63b7d446f0b3e824122e1d18f48fff111825db043d08d2b434b21a61199406660335019b00cec0d16068f034f81a8e0d4f0359019c81a3606a206ab8341c3e0e0e7b6dd081cf9091c0a52024436ed51ade0d6e06ff0381c1c5c11722de6039f914bc0a8f4ca4a37491ba686320318835c80d740baa464ba1c681c540c5202da34268200a14d1170c8b87650ba14b09486041102a80266d08208972025e0212817268bab05d52184817b68c5b055782dbc11be46b60a688b8647ff81ba0151e8a5e073f3285d9486041104cf2266d99328a72025e022e808cc0b9344fba18983a2413e0149c09eb0241231e91ffe048e046581221155e0b6f2dc6039f943cc0a5e26f102a3d32928b7f4374218c59a3414d10c78ca1742960237c0aa00b3a450722c6918bf2a860ffc0ffe07ff83fd91fde858c1d1f0b87463d21ff81ffc0fff2da9a17400ba205d20325032581ccc0734075f81d840f100f8f07d701fc01fec8b9607f7a3a3d198e094608592385d1ade0d6e06ff16d681e64c9b42b278ee695660d5181dcc87e169f8214483a613fae1ffc0fff24d716270b5da5b026d7816bd9b5fe0cc72d9c96d111df60f7f272c079287ff96cfcb6788eae2d9b074287ff83a6cb66c39de9cb04e47474f5b3683c301f509cb03cba0802db08423a16c75103e08172bfe16bc9169e0438024496bf9145e139f46fba37e91bf68d6f035d035dc0d940d9b06c7822bd0922462608028b876d84a1520152e054c054d02a6c0e540eab03bf01ef81f4e0faf07db810300b980b9e0793a16a271353962b2bd6c049c88c9b4079395ff0b0056bcaa7e36bd60eecc9b41d9d5af9080304742d7ab6bc0b5ec8cc7ad2b081a040d9396039241ffad79c3ff81e1f61121e2f60da0f004e580f290b8745d302e9e72cc1005170e87fe07ff03ffc099059b142a401530153405d403950395c1d560eae03bf01ef81efe0fa703ea03ead1f5e0fb347db81f700814040c02e601d09198e59b42d66221beb4ac14d11db4d5ea453b029dc0a780a6b029c028ac0a280f5b43db217f0b4845ab046d5236ad0dac8d6f06b901ae81be60e0e06c70374c1bf40e1a2b4608af863d2269d09a88972026102548096207a643cf36949169c05a403e721f45b4bc8d7706e38373c0dd40dfb0715838c8b50c0c3a470ba1c310e1c8d6f06b9035e81b0c0da60364022bd09280927024481701151e88a642dd1481864bc1810b4fa870c46b9038383bf820840547a2868639412090c38da134306053e510ac047603322332d199c8cca03330333c19e60686033e01a2419de04de44e7ab55910fe093222cc03e7d149e4c880547a468d143404fe18e50d8f070d822bd1874861c6d09a21fc111c060403060216810acb5b668d48d6f071716920115e907e46fd28af50d74062a40670d8f4364235dc1af40dfb0387482e8429821c80f9cda13470ba1c311c348e1b46b7835c80d740d7706f3037cc1c5c06e2038d01b581c5406ea06fd9398518f485a403e8b58441f3e906842db02de80b74048e05278325d151e862a032a231c90c08060903cf3670d111c0cca26ca219d811ae424a1874861c430201830b4048daa436b235bc0d740de60717037e8905c85a403e8b5844a3943e7eb3f450f803e8b58441f3ed181461304c72cedc16900fa2d61107cfa30980c2859db46b781b840dd007060713831e90ae2048e052782a3db3c80c97460ba12c41114b8c218f4864c064f8182418e4879e462d9670d199566f618f48de607170325d0c980c9f029501824091c079e6ce721ae81bf5472a1b8c0e2a06392316cb37a8cca2ce182a3d1bac8d7a037f51ca850d0285809a4850044a9022eacdcc18f10cec06b229224e29867381a1808f084de446d302e8289028d8ac0c3b6a5e2407fe07ff962b4b166d8c10739039cc1cec0e77073f81d000e820e8a074583a380e908e920749838e86a8c0e866c62964d1b2a6206602fe01005696e596b2cc42385d1c348d6f035d0366c0dac09a7426a26735106c48ce1874861c6868a35bc1b160daa0374037dc0e0c09a75a37a37fd0e008d72035d01b980e30482e68492bb18aed206140efe15bc8151e85c0449d0299d0a184b42b2b08d6f06ff038b825468401470d21c390d740d7a06cd81b580d9009a7426a225a80820884f0978048085c3a36a81c2e04d445dd8c3a85c3a31e91adc86b846b9a1af11ade0d72035d035e80dd00df703830385c0df4070a038c01c0822f8344c1d90030e90c3894f61a66217280c2c865c065d0170112542a3e0a688fff039d357a914ec0a77029e029ac0a700a2b028a017f03e501924101901cf91cfcd8ce4429964781d0ed611a1a504016c822315c0968590f46b78bb210e188e1a46b901ae80dc406c0036b038aac85410051afe0daa03708389c09a48c7242120285c10e6882e0a03040147ff815c4b1b88d6f06cf81b840e0c0e170713830e90c38aec6030201830ade42084060ba39e93bf805c0463921930151e85b6062d828589c5289ff42802c3f819940952045d0104119ce0686023c220e8605c137a170e8dfe07038bb2117548e1a44c5018440c6406ba18ed81b000dac295110e734b70fc5a7e1c1b5486d646b781ae81bfc0e1a25470fff0289028d8a6641cea170e8c7a43ff162d1174e0621031103b2c172e0c8f07fda28dc0bf941d6b0ab3f9e1ffc0ff3078781f181fbc1d4c6ff70ffe07ff82a282026d350071721c611ade06ba06c5836a81ae60700066301d781e1e53420e8d040143ff03ffc167e58486c2a3623d103e0e46078ba3c6c1cee8cc7b0ab07fe2c4503fec1f660cc69fcf040145c3a3ffc198e5879454b815301efe07d403ee01d09b0fa55880f9d587b02d10eda851b021be7114bc481ffe586d073981d001d160e931aa303a190b44073a42fe3e0485c3a31e9b0aa86210311039b80ec80ecb03c603e5c1f6c0fea07fb82e5c191e585a0775311310ac56162146c086f97cb047429992144a72b55ff2c00c3ff81ffe0ff3039881d781e1e0fab03a32ab300ee2d57902d1557687ff16068b08653f125ed0f2f87ff960d9198e583a472b83ab81efe07d42c19874287ff939600e788724b03b07fe07fd83ece72141005170ed81d42a402a5c0a980a9a054d81ca81d56077e03df03e9c1f5e0fb703ee010300b980b9e0793b26d09c4c3b6a9cb00f362bfe58078200a1ff81ffc0fff040f839181df607860787a3c5d1e360e7743bb2331caff849b403c023b390871388e9cb00f2e03c901e511d3c0bf7763535462ac0956100eb00780aaf705622bfa228e81d4e0efa03e20a7709cb01e46afda8756077f03df81f4c29dc272c0f26abf3211600e980ea6075b8a7709cb01d3a08028b876b352251c094c094e04a7812a00e420e9b077d83c2c0f0c0789078d01024102e0b9a05cf95d4d167e57972bd415e2c09120c7a6bdf235bc0dd00df72467a17090b82865c02da024a8192e8a8f4717b1a46668c37ccaf7405c245b3d75d829a215c40df88dfb46b9035dc0dd80e0e070d82aacaf540ece6bc622d180a2c4e3b1e0f12e80881d75dabc58122411140a520270236d91b6e8dba46b7835c81af60df306e901bf00e1807082b2a85c1abc6a222814a404e046db236dd1ade0d72071701bf1d1955e2ebc554fc07674168a72dc31e90ae2575546b7837680de20de6037a038b80ae03a32437e237e91bf68d72035d035dc0dd806f6070701c680dac0e2a070d82aacaed20c9742da1390c0eecc9b4076735d72bb3431e9191c0c26438d0c7a464ba14a8aebea084063ba30b8fda4195118a605a01e0f0c7a42dd02c6c192e85a002da13574783c37dca303233e0a68d69403bb326d01d9cd6964429814700b5004892b81b5cb00b8485c142dd042790d740dc60388038a8ae640eef44ef82d9c124c05b40495027f80ef48c5a0515031dd0bdc963a18f4849402da024a8192e968009c10df7437e237e91bf68d6f06b901ae81aee0e2e06db81b881c1c071a07150386cae36888a3a6505344777a277cae209dfc1042031dd13fe05ee03bd228a92c7414d118f48c37461d230980bdc0c9752c7216d00a540a2a032a218a83bd414d10f0485862b74a289c14540ef643bd35bd50df88d7203710293c119627fa0b8485c16b6456ef863d215c40ca4305e0dc80df302de231e919760cb60a1d56b502e121705adc48e1b46bb81ba9eb9431e9ad7a85ee1147b017043d08d2b434c233280cd40d4f068387c1c1de4d6cc061ba19700b680c974717235bc1b6d038e185c56c62438a36ed1ade06e87ae50e2e4717a35bc1ae40db6036f0276920fc0a7f09c1482e4717238bd1ade0d72037401c180df5595a18f48df7437e237e91bf68d6f06b901ae81aee0dbb0717036dc1c540e1b26ba031e9451ec05c10f4234ad0d308cca03350353c1a0e1f070779321c590ee0c27167a8c3a828e016a271155a29146c086f0268a1b590d740d8e06fd10a3861d3562830e414d10ae20ece6999214481456077a42fe1390d1b548dab436b235bc1ae406ba06ed01bc41bcc0df30717036dc1c1c0dd306fd038680ae00c3a430e21580a39434cc45271475ab3221c780e500e5e14ee13960723d58809cb0079a03cc03bac0f2c0f2e03c903a78acb0d65702d14e44ab27211d2b28c122418f492e842de2294884bc7fc8406410a199010534672234cc90a240a770535814e0145605140f940649040641ef1078fa1e414b940f2b454f158d45d783c9107953584524fca6f429f3117246ff237fd0e008d6f06b901ae80dc20706070b81be80e3056244f032e8c90c6c0a4f6eaf0f2a6b10a214eb08d5848457c1320ac368e9a03be03c294ee544a4ac26875407c504ee81daed37542895607824529dc8244c3f2820021209153c3ec24695a1a591a5e8cca03330334a7cc54aad4ee42e1d0ffc0ffe07ff957e10ba2073407fb23fbd1d1e8cc702c60d518a7ee1f86080287fe07ff03ffc5e2455ea440f01d791d8c8e734663816306a8c54e60eb10c7a43ff03ff81ffe55be42b1153981fdc07f8478781f181f560fde03a327530ab808b0b02c481f99aade0a372abc954cc1ee6d4f12a3b831d918ee863203188311c8e5a0c9743d82314c1fac8a9e0230941295aa694f9446b9206a9b122a39bfdc1ff81ffc0fff2ad381fe11e1e0fab03a323efdaaec8b17043902a28151c10134937038b90e308d6f035d036a81ae60700a6850cc603ff03ffcab440fb3ab0f0fff2acb95604ab08559b4e788162874343ffc6a8c07802abd8e868200a2e1d1ffe0a9702a603dfc0fa8074243e721630128c0bfa05a748e5844514741a6642fea472c1d21128c1cf19fcf0fff0745b55f07df41ff81ffe07ca43a021f0539e2d51a128c1cf153b907fe07ff0198a99f41ff81ffc0fff03fc21d191f7e8b176d97040045c322abc11b6555f28252bdd077fa4169454f81540153c54ef05c9a203d18be7cba09048b86431e253e510b4085603322332d199c86684669a33280ccc0ccf0669019a80ce20ce70695834d80cf80cff068f81a9019de0d66034601a800d5429ed2a4d823c93e5c8b1a062f83178537e0b93432321191153e05b106050247857bc12091ffc0f736a3b953b90b1c0aaf2a789547129f28ccb4667219a10ccc0ccf066901a9019de06a0058d0b52516de08d716750400424122e190c788c7a47ff141295ee83bfd054f8154082d28b936a7781788101e86644665a33390cd09f2e466501998199e0cd2046b8339c0d480cef06b301a8053da0488458d023d908bc059c43d822db80c5806464639219325cd41c6152f87e1e11b543fa1ffc0fd6454f02d4da0948dee46f7a214cfbcc12090ffc0fff2a3003fec1d8c0f1703e503ecc1fce07fa03a4338f5128c09e7026414dd5404c8a37066315228a91688530a7ca216810ac06644665a33390cd08cca03330333c19a40ce70679833ec1a340d2b033e033fc1a3e06a4067781a300d4029ed2a52216900fd88a9e2a4d83ddd09ec53a807b327e2d0dac86ba06e98b5250ffc0b6f22cc0293c5a063d4e3ee8549a43ff02abca93607ec458d14e04537c3d9a153d4f4218f487fe07bba13d8a8ee0c76463ba18c80c62472d064ba3d9918a607ec454f53a8aa43d484a739338f9205c521e0ffc05a4297f07ec85c3a31e90ffc546f07bbb51dc18ec8c774319018c4a0948a9e234307ec8713a38ad1ade0d7706b7037f81b5c148723d7040045c322abc77fa08db2825305a559e20a9f02a802a785e3c19964407a1788f9743ffc198e53f00739839dc0e800742074583a381d2751521ffe49b40e795404458588099161e54054264028dc09e805fc2a079512109414fbaa8828d5243552333c0cd40cef0669bbf6aa1423339199e0cef14f6823d911742f3e07ff94129425840ef02a70d2740e88873e42d2018b06d8e8e27438a235bc1ae406f4037b1492aa11874ad1a568cca033b3bf6820022e1977ec86764677233bd199406660667834ac0d480d3f2a080203d15640ad2454f82a78a7f22e4e0aa1412a19ce8ceb4665033480cc80d3e06a38353c1a5e14f9a80749b4403d04a0a6eb040045c3216183a56d04a454f81540153c0b934407a2c6811b4b3a60ffc0ffe07ff83fd91fded3f01d1f0ffea687094602c6537587ff8214c29f2885a042b0199119968cce4334233280ccc0ccf06690339c19e60cfb068d034ac0cf80cff068f81a9019de068c03500a7b4a73a8a9e29e1039f90904853445c3249f911b608f24230822f813d604885e8322dbc0a5805e29fdb0fff050387e1c09ec53a8039f27e2d1b548dab436b236b91ade0d72035d035dc1bfc071a06e9838ac149e0c7a4547a14c0192e909e031534268241214d17ada046104792235c0910920645238189812bc27ca09048fff03a222c680b481f7429c081cf9091253834f928123816ce048845bfa16d8a71621e6a7090c7a47ff829fc14a4052a064ba69388b3039ee1ffe29bf1cfd36c74713a38ad1ade0d7706d7013519d54269e1ffc0fff07f72163074741ff81ffc0fff29b1217f81cce076003c481f201f5e07f103fd23fdc1fdc8e8e44f50331c53b849b40f3107fe07ff14cf5151405460809a38b90e308d6f035d0362c1b540d73038014d40a6988fab46638fb383ff03ff81ff68cc71fe70ffe07ff94d01198e073103af03c3c0e8cd34224da0f2f8a43872608f041ff81ffc0cc60ff107fe07ff03ffca6640ffb07d983fd80ff08748671ea279e7f3c3ff81ffe52d224da03cb80f240e9e039201cf11e640f2708ea03cbd1e6c077603cd01688a60c8518028d01e411e3ed31244298236c5aa684610795a16903a4011721ea690a482002e3b83ffe858605578eff4a09488db187d02b590aa02cf19cb51f280f78880c8a5fa38ee0795297281e568a9ea09505344429853e510ac25ca0457b2f100cc88ccb466723cad10fe088e1a4983ca919940666066782a789d240f1e42c30339c19e60d2b069b01a241a740cef069983598155e127e54f6817b86d06078e42770f5b45aca0f1f457bb3ff1f58c132009e80b87463d23ffca25252b445d302e9c0c42062206490324c0e700ecb05cb8323c1d268a3702fe1395918e48b3f0713a38a9a23a8d6f035d035b81b1cbe021ffe52a8472901d501df60f7f07c901d01146e13c3437424c317b442e1d1ffe52a242e8817480e69441208008401429a22e1d0c788c7a47ff03ffca300854c054d017501cae0fab47db81028081805cc05cf01d09146e05fc02d114475a1f207d1454f13a48a4848df7437e237e91bf686fe46b7835c80d740d7706bd01b601b960e2e06d3036dc0dc4071a036b038a81b1e0e1b06eb011401874861c430601850184c048e03d32325d0c980652029501824193e0a8f690321e7918e48a560533a214c09dc0a1a050b103bc09a4d1b7290d2254809708500445d022385a1a311f04e7a203d107e08f34673a33280cec06b20849216e0323431e9a3fa8e174386238691c36870e46b7835c80d740d7706bd01b601b960de60717036981b6e06e2038d01b581c5406ea03640114020d0ba3242db02de80b74048e064ba14a8151e8a5629032214c81de51b70228810010f4c89ae0533a281ca41606546071818a80f3c8f5b4230946b112b651c9101f0c7a43048327c0f3cd1c118e504d444d3a22bd0922088a0228812e114ce862aa3a30c3a430e218300c280c2603d33473910a614f943322333919940ccf0673833bc53da0c7a42470424911ae08f2445d011841eb68a4f28e82362d0d8c8d8e46c7a35bc1ae406ba06bb8369c1c5c06e2036b01ba8192e89a74547a327c131e85090a0108af424a343ea8d3a35bc1bcc0e2e02c21068846d023cd19ce8cca033b0a7b42124888f9b290400462d8286809a4895228d8a11806940080f42ad0b3e86a3a1a91199406660673833b9c9ec1001623e080f446d0156a8b3414d108c20a46168f0d0dcb27c1ba00e0c0489063d215c4a33e0c174329343e829a22e1918f48609044502948192e8a8f4717ab8c1111c0a5606b902548096206e607ada299d08c20a0716868b478686e04f604fb227c90c4c0a7205c9ad08602dc16102e0cbc480914040145c3a3ff8a2c68f0f440b82e7c146e05fc2721a36a90dac8d6f035d037681c5c0dfa070d01871905c8b3f288ea15800b08bb76167c88f34cbf8d478241214d11ffe05a2288ea15f03f9e0a3702fe0a770698819241bfda3a484b94343143a22214c29f2b4b703322332d199c8668466501998199e0cd206738347c19de068c14f6942a418f4aec8461d218715d8c0d6f030a030981b5407060963a7eb1134ea08406ffa32980ca40c7246b902a3d0b8086e6049d02868533c3ff81ffe0e5f075d01e180fa80fde43f901fd81d169d00451baf01978902e1d18f48ffe07ff9433ca2128ba605d3818840c440c92076582e5c191e0ff34749a3f6d146e05a49cad0b8747ff944010ba205d203b083a3d146e05fc9fd705fc051bd0fd9678af1e87ff143dd1f5687d142d2138d48524100518f48ffe2872a10380ebc848c075b27ca03f3685a402e122d984328865c065b0187125fc632e1ffc0fff286f83fc81e1e37e90e8d50d454c023c1d1b5485a406b7938e59c6a47ce06f9939782e143ffc53b825ca0e890dfe071711798241214d11ffc0fff02c702a78a1040e73073b81d080e8c8e8f074903a4c1d0eb4c4051b817f03e50192428252214c29f2b4b703322332d199c8668466501998199e0cd206738347c19de068c14f6942611c2e8e1a46b781ae81bfc06d608f58269d1cfc8972046d823c908c208be04f5812210a58282e1874861c6849235bc1bfc0e2e25470b87463d236a80e0c04d45a37a2eec1bfe870046b901ae80df407181a6621824137c45d609140b87463d228dc0bf8507445d302e9c0c420622064902e5c191e4e5418e5040145c3a31e91ffc50564787a1e28102e0b9a14c0236a91b5686d646b7835c80d740d8606f9838b81c1c0dd306fd038681874861c5a6621824192e865c085e05c085c3a3ff89fd68fab43ec03edc0b980f9f42c31412d10a7412aa0923bfd7d8514f9442b0199119968cce4334233280ccc0ccf06690339c19e60d36033e033fc1a3e0d3a0677834cc1acc068c14f682abc9ff007b668092362d0d8c8d8e46c7a1b211ade0d72035d035dc1af40df30384838381c3e06d6071501ba81bf6070e04d3a13511874861c42610d3313da804b1030483168639422bd111c087f044501e797ada0f5b67fe140100b808b5e085702bdd0c0830ea0c788dfb515ea35dc0c980e1b032322db88e6416d8093811cc4527a18b829a2236c11e48461045f027ac2124bd0645b7814b018be459804bf8a0b85c3a31e953b88602532f07fe07ff83fe81cd40e6b03b103b181e2c0f1707c981f281f640fe607f381fe80e90ce42556603b9d9d0e8b3f051b810010904853443ff015c40b480b4e03f621f89153c4f1f44298521d0868085f06b721ae11ae68d76435e235bc1ae406ba06bb835e81b5406e806fb81c181c3c0e270719836581b9406e606ed8379c0e2406f2038c01b800e040570271f13e340fd0bec24695a1a591a5ebbfd46650199819a40a770535814e00cc80676067b819e819d6202e02442235c16de047865ad2957829a21ff89ef88a2b028a03d991eeecf800269240d118ae0c72450d197782b8812d009620c16369f4e921dfe903bc170e8c7a67aca2de80b740b76064ba23980a540a8f67b1813499ed20baa462902eec32a4114414ce86322343a31c913f427ba170ecf5e05d5240d0130e299e170e85ca0629031c91434319a170e85c045af13d4409a4a03d063d24ad458542e1d18f4cf4842e502ef80ac00c7245852196884f42e19170e87fe05d5217801726cf3907bbb3cec0ad4909e4557030a858542e19175d3cce18f4863206392194042b489fb43930400424121ff811b62cef0595ab3d108c008be0407a24a8151e888e0228829581ea6b3be0fea212210b34a5a20802853445c3a1ff80ae24e7227662362d1b1c8d8f48f9035bc0d740d7707bba35b81b9606f106f3037f80e220e2e036b038a80dd40514046d815c009a889a7677693be00fd090350208225a817548bd605ed0b0a8200a14d10ffc4ee20ce6a10410968096604c303d999db03d1e170e8c7a43ff13b4c0fd0cee20ce6a1728177c0c72465b0c66829a22e1d0ffc04b204b50259c1e8e8baa47b32261c08c20a4607a9ab54c14aed22218f485ba05bb0325d0a540a8f44eb0a6785c3a22bd9d66ceae424e035bc1b5406e8071393a7d110e0927026a2269d151e904f4228816e80d708d7203730299d20688a1a05df0c72a755a35bc1adc4e71085485c086b7037cc5f013aa21bee741a09680967339b0c7a4457a1270692605bc4e750249c19761f6b134f040146c5836a80dd008af426a2269d09380426041986ce9124e09d6151f0d4f46a921aa919940ccf03350339c19de0cd314f6853e5e7dc1ff89cd607e2451b816889cf2948746b7235cd1ade06ba0374037dc0e3131d69ce41f74224fa35bc1adc0df32738ce6182f71f7c86fd237ed0d740d77036b0363c8f04158810e41d20272e1127d1ade0d6e06f9838b89cba05c242e0ae8c8146f17f68a3e100617ec74160a383b3a5e3c203e1e6cc9b42667cc7082fe031cd1c4e87144715238ad1ade0d72035d035dc1adc0e0e070d036b8290e47f61ffe073c64da4e3fa6380ecf82fe298083ff03ccd9c7a4cb998e105fa3a5b07fe24da0f33a71ab38d8f94417053f36ce3542fe077686fba37e91bf68d6f035d035dc1c5c0e2a070d91f0830e42a780b40fb0a0c7886b206b5a5718244812389c28051c08c1b38691b36cc9f035d0374c1bf43d720b8512254240a37ed09220d7706c788af8241214d110a6043803e7336450a240a76053b829ac14540a2707ada1ed9149e08cb26f1017090b828b6702db01f45153c4df042f70bc4528b606a846a9223fd0ccc0ccf0469819f019de2ba209114dd507cfa16187ae48aaf06e9a2b4d0d740d2b46cd82238199408ff4469cd9486fba1bf11bf486fe46b7835c80d740d7a071701b881b360dd626e388ff82be1327c11fe88d326e3237dd0df886fe46b7835c81af40e2e03710375836a82a3e08008b86463d217090b828b5e05b3816d00b6c05ba03e8a325d213c8a9e02d0038b90d740d6f06e30385c417a8a5e0285022380b0807a644ff21401186e89520623818109b288cca033881a001a6c06a106ab0266916568bb304bb023191726841206a922bd9199e0d3315bf0482433b033dce6d4147018f4cd2b46fba1bf11bf48dfb437f235bc1ae406ba06bb835e81b0c06d806dd8372c1bcc0e2e0368036981b6e06f607070366c1c540e1b06eb135b90bdc061c461d231d918ee865a22bd4d5366ae1358c9ace85b426ae816803e8c31e9192ea1c5461388a6852902299151e84ec04e90275a438c1198597431e99a8c85ba064ba16d00b4007d142330314c599431e99a66cd4642dd0325d0a68845102c201e99186e89de0304896383cf431e91614845106130229c135c0c9742da014a812568a8f445d0232c14ce988507ada281c09c03cf30f3d0c7a5147a2948111408a64547a14c8437a325e08008c7a47ff817090b828b5e05b3824980928092a02da01f45153c4d0046b7838b874640c9750c583e7d7ae48cb6032e016800b0c0aaf1f612374d0c388c37434b21ae80bdc06040333038a88270119b466f01a8818e68886462390b88200214d118f486cc03740385c1c4e08ff4547a32ec192e909e4717a1ae81ae40d97037d01c2899a2061c461bb233d0bdc060402de215f008a208e743d32b8c10b400a1b04ef0254818e6899e462381a010d0292f94665019981a640d37035102b7c5ece2cae0b0804ec0c2d0b87463d21ff81ffe4cb94310818880e700ecb07fda3a4d198e05a809c4017090928051c09f7242851adc8d6f07138c73978901ff81ffe4cad45450404d198e0e2e476301d211ade20652e9b07fe07ff893e0994e87ca50e9074083ff03ffc99140e7303a433251fc8c15c461fca5360d988d9b46b781ae81c5c0dfa7465040146bf81b300874884711ff05a8028e045c93e50205a4c92037f90b848d6f03663e15a639131fe640412500b6808af485fa1b19184c0d72070721c582d44be68850a35b91ae68d6f035d01ba01bee071802d401470746405c25eb905c183ff0f31c76341ff81ffe07660773a1dc01dae0eda077501db00ee80ed603a501dc81c7e0e96039d238f8198e4c0242c6015887f2285ee260d2214c09124c512620a2cfc0b4040751dbd05344289028a8144e0ed343b5245c917ce19240527837f9151e8d6f029801b848e5add5e98088a5226172100522e48c6f06ff237fd4064192406b7835c864640d9f06c3886b4108c21a1485e10db82002100522e48dfe46b7837dc0b82b232044702118435a876e5ba0a14600b0c405c020881da9101e847026b345b5459f8122418de05346603a28a8144e0ed343b5245c932480a4f06ffa7818151e8d72029801be8e6dd301111141ef1115f05345cfd076883ff03ffc97f20ee7477503b6d0e748cc702c5464583ff03ffc97e20748474983a19198e058a86b307fe0e7892f8c0fc4843805a792f9915141013471724880906c147027f213fb0b850cc702d40147027f205c249fda428508700fc7406507fe07ff03ffc1fdc07f847f903fcc0e600731075d81d781e1c0f8b03e303ea81f5607ee07ef01d190ee284a103314bc282c4904f846513bc87ff126dd16160b1702c483efd97321f9a0d988d6f06ff01c241c5d2e9e9604325e18f48d6e435c235cd0d788d6f06b901ae81af40e17071381c280e300702960f4ba5192f117218ef0d9b46cf21ae81af40e1a038b12e7463b4325d960431de41028b6f96b10631192f0400429a23ff80912048e2595a144814ec0a770535814e014540a2703d823dcd149e08cb25a7a2cfc0b4c4a9007eb22abc32ae8a9e0695a1a590d308cca0333019a80cc80676067b81a100d10069c06a781ac80ce40d0e03510355c1a0e197a080ba2dbc96b4080f65ae01e8596c407a8452f12a74547c18f108941cde02c1265e10c1d2a7e96b009ab5a0d0448046f093382002112839bc1f1e0cbc2d7e8101e8c0b022084de8c5412cd8380086cc46cd2366d1b3c8d6f06b901ae81af406d806ff01c240da00df207070374c1c34071608b902a3d6d8e4a03052f4af48850a22ac1adc86bc46b7835e81b3e06f8071381c0895c224ae18f48ffe2569a214c2142885e0455835b90d708d7346bb21af11ade0d72035d035dc1af406cc06cf81b840dd006f803830385c1c4e0d96038501c600dc00702257681ec195de4afb42f70147018ec8c7765810325d32d26586170e8c7a464f83148186c8baa43091ed48cbf214701ffc190903d0a873109c81172063b231dd3da82084186d0b3f2548195485198293c11960a8f4495b2b7011fe88e7463d214c00a1413ed192f057124a3045c818ee862a16d70c7a42b88169822e40b6b49f6a194013de8a1618e54a8d459f92a409592197a0caa213e014660a4f0465cac68332233281a56655e0c788ffe1147a5d8480b80aaf20b4a34ad0d2c85a60665019981fac8676068b034781a8e0d4f0359019c80d440d57054f0405d13d61f0705b781ea1953a0a8f452b029781ee688df0505a2cf985640c5e0cbc2191916be66360dd08dd24375235bc1ae40d77036c037f80da00db706f90386c22e5280e1ffc0bdf05ef1984863d23ff8943085ee1788a353d0d508d5246a9a1aa90a380cca03330333c19a4066a0340034681a560cda033e033bc1acc068c06698405d32f44a70250907b087ff1294c09ec4a6a03d0a294a530c14d1148c09531db1227c9188e08ba063ba627c240c10011ffc088a2516a22e808cc0fd6454f128f813ec89570407a2ac80b402b4a1ffc4a43252701e8514a5292e0a6889df05233d4987ff02228945a88ba023303f59153c4a3e946b040044ab8ffe0101e8ab2322f063c46238312c18ee86464713a32a81ade18817d85053444fba27d914e40a7304cba1410111cf3b618f484814c5401b311b348d9b46cf235bc1ae406ba06bd01b600da00df206e9838680e2c0a8f6501a31d9196e62fa0a3928560800991a101f0c7a64df927f138008a4f03662366d1b3c8d6f035d035e81c5c0dd3038b02a3d18ee8c764315364682b88222812568b6b430492500135d038e1ffc07b045c3a31e91ffc49e34cbd2199119940d2b24f283f5908cc04814366236793e6e8d6f06bd017281c5c07160c6a4683854f0168093f410011ffc19544c8481e85827021cc4b43a7f34426806804340a405d19940666022501a7019ae49ca07eb22a7815a68ab20407a110496ac119809028aaf05b787cdd15a68aff42f0015c815cc0ae726e304014cac235bc0d9804814240223281097100e6ff694844ba09172829a23ff81ffe0474028b126b10940093f0e8d2f120200212090ffc0ffe07ff925890808080a0405810f010f4043e0487038e90e3c0721039401ca81cbc07304399039981cd487360737027a8198e058c1f86a17b8931288530217118b0396525c9167e498405fb8fac039642d3818de05a4039627ca00e5cb232054f0396982d285860695a1a5919940666034e034dc7d66fb9e17ee11724396237f90e0085a206b781ae81bee071802e0ae8c80b6c0e5a5f73a422e0b4c1ff81ffc0fff248c03fb81fde07f847f903fcc1d76075e078703c3c1f1607c607d503eac0fdc0fde03a32be3892788b0b058b816241f7e87e64217468186b721af11ade0d7a071381c0a49ec271909d430da0dc027be22e4db1e1ffc491c07ff1246d926c05a2926905ee033137fb829a23ff832fc8662028d07bc4406437fb48b9237f90e008d6f035d036d81b663bfd20b481f9908a207a844ef110206d5034380f43042e07dfa198817eedfee122e040145c3a1ff81ffe48d042a402a5c0a980eab03bf01ef81efe0fa707d781f601f668fb703ee01d09198e058c04f51235091f48b3f05a7016900f9cc8f80fa348e6247807cea43c0ff201f3e845103d331c585ee840ef3e0f048242d111c5877fa416907cfa11440f4ca12b109a2eae85fb831e90ad886ee46ef235bc0d740e2e06fd038680b8485c15d190187118748652032e012250ca4214c085c07ce45a71188848b48ce8383487e8200a2e1d0ffc0fff23cd2251c094c094f03a603a6c1df40efe078581e240f140f17478d03c6c0812081705cd02e7c1ceeaf890663816309118885302170dfa90f008ccb466721998199e0689068502d3818f4857105fb92245846a3d4c030e230e90c1847ce1e6331f091bee86fc428c035bc1ae40ef643888383890da47db46470c17898b81709215c061c5ce00c3aa432a2cfc68b40b4e02d201e011e0ec878238b0ff2081de07824f8381144779431e91bee0e1702e1230dd0ca487160b0d1a1218f4c87146170309c09c28a53192f0c7a461ba27690c1260f20a688c7a44d78182413540c97461391c98779431e90ae2485d42d1016840f008f0745fbc7f6863d215c477fa345a23fe03c1d7f9040ef2424121051c5c8d6f06db037dc0e0c0e1702e1230e90ca404940495369082f702fdc3e0e07804779305a408a21e0a90688dfb46bb8386c0c38c83503c031c583e0e41690779218503c14158a40c417090b8285b62416235bc1c2e0c3a5e63061c8241214d11be63a3222fea14680a30077a477b2118411b608f34673a33280cec0cf714f6812380910852c57450534463d215c41bee86fc46fd237ed1ade0d72035d035dc1bb406ec06ef0386c0aac0c3a430e215b10ac28c26030a0325d1de4860904ef07c1d8e063bbe18f4857123ec217b85e2207805ea6108d41874861c63e70f3198f848df7437e237e90a84051806b7835c80d740dda0388836dc1c1c0dde23eda3238184c0c1742b081381114e15ba18f48c974633369fa3d501de98f7c8bf71ea6108d41874861c430211f3580e638ba18f4c7c2428c0c3e81dec88db213483bc9308e0c27167a8eef863d231dd18ec8c5322b1078060b481e098f448d6f07170e8c91bf48dfb435d035dc0d800d8f043b022bd111c04510779288f011143bbe8dbc062c03c0305a40f04c7a246b7c79e887c0c7786bf8362c1bee087620ff06f4071702c6c80e0e8ca0ffc0fff23c1211601d340ea703ab01d700ec00761076323b281d960e7346638163013d43f9145fb81d61085c05a21e6c0d0c4759c14d10ffc0fff2351039c81cec0e7f03a083a281d1c0e8f03a423a481d260cc72394a10b8085437ea47432199119968cce4334216281994066606678334819ce0cf3033e0347c19de068c14f682fdc169c3f0d4543813c413cc0e7b473d31b151ffe05a11eb681cf913d647430c65a1ae81bf407181d19017090b828e8745af016d88b30459a210d0c7a47ff8316c8e460e7e4319018c48e5a0c774713a38a91ade06ba0384838b81bf40e1a064bae8c80b8486520f6a061a85c3a31e90c540c575d7d46fd42f711c0a3904277814ae097313970534452b825cc28343ffc8dc63f0d44ed82a1c09e209e6073da39e98e2a85a26ee9053447ff83a198e060744636f10c00846a073e473f231d912a60a5704b98236c18b60997498e850882d0c55687ff82cfc68b42f1105a70e8687ff91b748df21cfa16cc19528dc646ed45a703ffc17ee46de1f86a1d1113b604f104f30168637343ffc1d0c85a220712276c09e209e6073da39e98810daa21ffe0b0b02c5080998d023a1a17ef0bb20a688fff235c83a190b140b4e05fb8fc35150e04f104f3039ed1cf4a12b0b43a7f340d0086815099033280ccc0d1e033d11af40e88c2352180031d91cfc8c5b052b825ccd1b4118479e6b85242213cdd82b111acc8d6a85868d03202602d140e287ff813c413cc0e7b473d284ac2d0e9fcd0340284c8199429ed23518f3cd117e05a253af05a23f2d07fe234022c2c39e2a01a101321630085c0ffa03b103c581f260fb203fd4681828d018b0639c1460287435c8385438b91ade0df705b38b7f85c3a2ea917f68dfe46b78e0a828c0a1f86298315975f42d19e6b4325d18a631de0b44f32e198c0b87463d21ff883b0464b232122cfc8ce48621031103fed1f8e89ea87b907fe233681f890fc240cc8ae107fe2334a3fd917ef15c20ffc465a22b8016840fd8c6614a483194c6b75197d150f197a8a94d1760802c49f46b7835ba2905194513d407fe02d081fb18b288dfe46b7837dda2ed1931292086bc46bd01c0a2ca474822ca41ff80f100f1643c603bfd13d443ec21f2a5242315c2e1d18f487fe22b7a214c085446324310818881ff68fc744f543e08200a764c114c884b143f07fe231323abd1d7e076244f510f951bfc8dff4f03035bc1ae515de0ffc458e22e0916300ffc45d422b803ec81fcc07e25bf52199119968cce466501998199e0ce70679819f019de29ed0200a1ff88be0449f46b7835b81be60e2e23033180a290d15280b8285c25d1945fd83ff014680a300f665a3f0f77863d317e5196c445818ed0c7a464ba16f10ca00ca7049d031dd151e97a01c55048243ff02a1c09e404f022a503d1d1ea685c142e1216d816bc45db22ef235bc1c5c345d1d19459e85c3a1bb81c4f150218f48dfe4380235bc0d740e27038c34bb83ff117358b289d2044f503ec81fcd172e0fbc0f9b1bf52199119968cce466501998199e0cf3033e033be2ddc1ff81f1e0f9343e0227a83a410f960ffc29ed22da01f890fc209ea0e901172824121ff88b220ff622ca237f90e009d2046b781ae809e404f006fb81c601e8e8f5342e0a17097464345d02db02d780fd087ec62cc012215a6208be7a090534452d0235c089424ce170e8beb05f98baa84f50748087db0f960ffc458947fb21f8513d50fb60ffc0b4e03f1227a88ae08c6f08b927bc43e500dfe46ffa7818115e8d6f06b901c181c2e06fa8ae30d8b06fb81c181c2e06fa0457a741e1f9427aa225c1ff8888685ee229d2276c150e04f20278027a81e8e8f5347fd03fec0ec40f9307d903f980ff40ff603f122d380ffc454a22ab0d1743f6410017f9033c0207791534101e846002a9012a988fc2e1911b404ba898d0b8746fba37e91ade06ba06b7037f81bbc0e2a0a48015b915bc8c77463b2177817ae2eaa0ffc444716ad911441ff60f9307d903f980ff40ff603f122d388986040143ff0d16889c61490224fa35bc0db00dbb06ed038b88a3a07ec5a2eb115489fc10420800840145c3a1ff87f9040ef0407a20e811b404105677913f8746445000479b133108c2097204bb812e8848c8f6647bba3d4d6d868a5e02b0a17a8869a691e19ce917089ed040146fd237ed0d740d7706ef0363c6d222b7a170c87fe02e0a1709746405b605af01fa10ab80b3e459d2178879ce85d602ec02eb80aa22ca9445f0b2b820021ff81adc8d7346b781ae81bee0e27038c0e8c868ba07e843f62ff2081de080f446d01570848c44cc4673a33280cd8b3de0a688b864479a11e9117c0a7a15d0a265d0bb0b08a0800853443ff01008082244a44a48235b91ade0df70713817050b84b45d02db02d780fd8846002a9103bc88f808f64479ae50014e608db1a5683ddd1656851806238c778200b127408208d6e46b78362c1bee41fe0ffc445502e0a17090b6c0b5e0e06214d1170c846002a9103bc6d042d1e223e023d911e6af365ca0029cc11b606765a56813d819940b2b609b01ac0175c0c4f4326042fd0b751196170c863c4673a19d119940666033b0351c19ae06a203588a7b416568bae1e73a2f180bc40b3e5583a11005a80bcd903270c4f829a21ff811ec88f35ca0029cc11b634ad07bba2cad0a300c47063ba38a90d740dd37ae5040146fd21ae81bbc4512170e8c7a6225a18840c4443dc1f8f3f9143f0ad5ad87d852420ffc0ebf03b121d91fc8d0d5d13d4443d4757a3afc0ec90d6688708fae07db03e6d17eefd5e88688c3b03fe10d647e3410010802c3d121fa81f000fbc07e007e381f8476c2c406420411028101e8664466723328199e11724673833bc1bfc870150960a7b420b08d6f06bb903bc11ec8dd706f58385c1bd40fbb445d0117827600b1b02d2016610c581eba8810044e1e9d212b109a2f368200b0ffd08220410435e235e80e0445ca0800880f43322333919940ccf0673833bc4258048e20b143e421f6052421f8422280928a6ba87da43e545a71d2085fbb56b86b721af11ade0d7a070b81c082164104e7f230b87463d218840c450f7217ee0b4e031c2461871542fdc169c06384713a38a91ade06ba06b7036381bf4149020ff0400441d01008878243c961e3a3e5c1fef0ece0f8007e08767040161e223e3e1dec1005876685fe877b040143f803fa80fbcbf914827237f90e048d6f06bd0362c0d7804104a48117385c3a31e9872e8972025d025dc874086210311031181f8e8f7a47ab2297817ee05180639214394394389e8710435f03f083d391edc8f3e452f014603248684a870a0fc703f08e3b81f74855c046d022380844866c466d233280ccc0ce706772cda829a2277c510f0e0a86fe86805dfd8d06829a2277c51e2a5220a6884ce44cda277c14f4053621b8a11b059c0047a4673a33281a2c0d1e83cd040145c3a31e986be8621031103d291ef48b4e028c02fdc0c748e274715235bc0d740d6e06c74358a1aca3dd90a30203205fb85241ab5c2fddfc8c5240fff41ff81ff40ffb03b103e4c1f640fe603fd03fd886961f8a149c0a2e83e90b8743ff02d3886688beb05f982ea91bfc870246b7835e81bee06bc1a2e852400fd89d205fe40276c09e041e14267212e87a9c10010a6887fe1a2d109ec85d688d7046d83ddd0a30430003f62ff2081de34a0217ba7c1c83c2080f47a9a10440aa40a5e21578170916bc430207b330c4c11ec8a73053d088ce162c2e190c788ce7433a233280ccc0676067f01a880d6210a84260a2cad088005c40627a19396a04597812aebcd6170e8c7a611a831dd18ec8c53062b018c40c64bafa080085345fe4103bc099c899b4407a29e814e4082616a02b07a11ab6c78200214d10ffc2cf1214c2339d0ce88ceb5095833280ccc0cd207a9a19900cec0cfe068b034781a8e06b2068d8355c1a0c04f00407a1044855e05c142db10b108502428c026723d991eeea88904ef8297883ea3d1e0a688b86615902e4d0982895a04cf229c8856c88bf04f9227dd1414062669a107fe07b3227ac0a350aae170c8bca05e58b3e8200a37dd1ade0d6e322b048245c3218f10ffc04bc05c9a2a9812b4400d02442f41918b60c5e063b21919846a0c0a03f6218905d9c10010a68847a4479a84b014f4093e14f6a40850cec882706653cf8829a2339d19d68cca0669034581a3c0d0604f5813390a6c282e0800af9e0407a255c117e1fb31337040043ff0100811b42cf1211901fb1163442351b6383d995f3c426907a9a13c08498424621338f779095884c966d42e1984b68c5f05c9a12b01336868046832332819a406760675aa60829a3094519ce8ceb4665033481a3c0d060284214d82674bdf054c0859e46772199835242e1d0a300a5e063ba31d918ad08e2170c8b8743ff012e812ee097a07a9a3ddd17268518052f02eac18ee8c764318818c83ea62eaa1c5486ba06fd345d829a21ff87f90169107a9a13c0843c047a4479a29e853da846102672a5141ecc897707a3a1468149c2cf61eef07fe0673a19d119940666068b034781a8e06ac03590346c840889771e7ba3ddd09ec1990028c029781e8ec1f44291029381ecc8461025609f2829a21ff8099c899b44ef814d814e40f4760f303ddd09ec0518052f107c41ecc8a4e0547ab41159561ba2170c863c5680212b018960b93432322aec0c5c0b3e465905e685c32282d0a1089eb462f935d83ff0276c09e404f004cf213391e8e8f5344bb35fa83ff01588085c41c34279013c013d40ffa03b103c581f260fb207f301fe81e8e8f5342d10ddd042561fcd10993bf6820022e190ffc41b14252025280f100f1643c60fe450bdc099b4683a19a80d3005a220b48e3b83c0c1001170cc06360c822a481526054a075503dec0fa40fae07db0fd5d0bdc05a202b5234ad0d2c8d2f46650199819a40676034e034dc19d629ed047b3064c71dc3e7a09048586134dbf47831e3061918760c86064383b1c0ff83f9142f701689f44c18f182f285fe0322032281d7c0ff71fc8a17b80b443bfd20b48e3b87e7410010904c1684459022cc1d7e07641fc8a17b80b4408f34675a33481a5e38ee075921619307d05490bdc2f1146a7a35490d548cca0667819a819ce0cef066981688090485345096105510908090a049f2f6a885a8416de84c100582128f8f07cb8fe450b444130209a210440aa011725c7701c090f848d7a02c3049f980b806bc0da081a610820866a068387c1c089c3d2e0a6889df47d508bf04ab89f282002203d80b838ee0f850400429a2100811b4055a08b92e3b81bfc87c246b7816182a4886e80695a34bd0d308cca0669019a80cd80ceb06838223823c4969109ac8108914f40f4b47b52f3dd133ca1f8028c0297809580f3a4547a29383d6412090c78c0fc45ab816b016b407f007f5012180c8005a21d960e3b87e550359167e40ed57ba0eff40b480fdb454f0ff2024fc0fd3607787c1e03b419915f38e52a170e8c7a607121808180e10b24386235c81b6e2f8145291b268200212090a688b866038ac8590804055002c307f7915ae976c5dff0400604ea10080822055020540122481963f915f2f301d5d5e42e1d18f4862103110168877fa3ec2202da3f4d12b4400d205e0170548a2889e6e8305b62059031cd42280e274715235bc0d740d6e06c7104f828c014681ef487b4446d87e58802e88bf06650fe69fddc100521648e17470da35bc1aee0d6e06fd810410b848846215d0b87463d2168880cc408b42e801808180e10b243862386d1ae40d7706db837ec0b84892a0d932f8185c3a31e980e28621031103f4d08a0407707bd2146018e68e274715235bc0d740d6e06c7037e8209ea1140b831f9602288f5688b9237f91ade0df721494066642d040142b881bf11ae406ec037b02d9c0b2c8b2f441b8aab8200216185dd0644e0ffc0ffa03b103e4c1f640fe603fd405682c3176c85c32bdd077fa0b934559856a9ffb216886ee804006014226487fa88cca0673833ec1a560d36201888d510b0c404442108bdf88f14100109048b864407a333919a68ccf0335033bc1a6606aa14f682b7c08f488f6446b8d27447743fd92043040045c321540104e095a02b5223d91796348d53db040045c321ff88018840202a80eff424fc056a43f422f2c80322f29179aa406579b41ff812e6ff260904853447ff8337c0cec0cf702260a7b40910852c1267044052d904006003220fc08422ce01678af618200214d10ffc080f43322332819ce068004cf227781ea6a12c1b51011443f44255c09584d467f8c85a21fea2332819ce0cfb0340034d86ee804004241214d1170c84ce44ef829e811ec882708f10203d199c8ccf0677834cc425836a202442d27415be091f048f012c1153e0bb215ed0664033b0353c53da2f1103ff0eff45ed4932b109581fa108a23d4e0d00aa557a0505a21a2d0bc441336868046832332819a40664033b033ad7b5c10010904bfa95788a353d1aa486aa5cc3a3328199e066a02360235819ac0cef06698203d268a12220800848244cda1a011a0c8cca0669019900cec0ceb14f68e14911de890602361346829a2339c0d000d1a04cf229e814e408ef428209f287ff8fd5c7e1a8720039103a5c1d340ef703c2039d9128c3b1a077fafe007efa8b3f02d13f69829a2145876ba1d9a0904bf6a42d401d99085c38ee03c0a16901e0c8a9e1f61234ad1a5e8cca0669019d819d629ed109639429fb4051d03b3411d0085c38ee03c0af5340b8484825fac8fb091a568d2f4665033480cec0ceb5d5d0a9e05b38f06820022e191ffe0a920549815281ca60e56075501d581ef607d203a0a251876343f441f370488448f0247c579412097e223f2c1f97216a00b48076c43e8210b871dc0f9e42c30fb091a568d2f4665033480cec069c06758a7b44d36e50a7a9a3cf97e51053442890145855961db20904bf0e423a010b871dc0f9e42c302b491a5686964697a33280ccc0cd2033b01a701a6e0ceb14f689a6c15e488f6448f0488859f8168828e81db228b41db20800848247ff8faad08080877021e021e810f6043e0487038e90e3c0732039b025187634072c5f730fbcd0b443ef342170f5340b8285b67de5145a1c7d3a33072d21618155e3ee7434e234e919940666069581aa1e6441618844c14d1167e3eae02d4038f9085c05a4039722a787d82af1146a7a1aa1199406660343034ac0d123ec2072d2d11464640e4a44ef8fb21746605c05909224a80b68e8d20a688c3a430e218104bbe8a6a1375058652f53eb05da48c8c81cb485860557849f91a5686964665019980d380d37057fa2bc90b6c0b5e0b81053457c78e4a829a214580b5038fa0c788fff1f42a3218190e0e6f076383b281d2489461d8d03f197d208b3f16ad8fa6955a4fa667d3005a80ee9047402170e3b80b480fd247ed22a7877fa49fa0a68be86423a01458085c05a216ad8e3b81fa48586780b14740ee9053447ff8f4241ce40e73073f83a281d1c0e3b1f37214480a2c0a2a039d21cf9094405a80c9207ca040b4945b02e12f7bce0043ffc7c280e7a5da4812807cb48b3f05a703ffc1d0c85a403a222a783f88847402170bdd077fa2f11093f321687ff8516c0b8485c145af016d87be4073a5f040f87d7c40853447ff814680a30334e039f239f91d0eb45d03a2211846d0408db1f1dadfa90cc89ffd46650127819cef5a661f42cef0479a339d19940676067b81ac853da04890200214d10c78848e02da042194328852c0655024cd0c8c844802920312c101e89f744150b2b87ffbe1d87ff8f86c1d0c842e7c33192419a73d7287ff83a1971dc3cd71d0f3def244b053444d78277c7ba0893b05398f7fd167e0fff1ea68f8100e7485a103a22168868ba3a1a1ffe051c114801d117b7af57e1ffe3dd10a2d8f5340b8485c15ef68cfbd1aa48ccf06778a7b40e74851c0912a64907ae48b767b410fff1ee901ce953da86764677a3328199e0ce7034003468199c37ea1c770d1740e88bd8147ff814680a30073e473f2254c08c2099744f921410479cf481eac43ffdee543ffc7aae07445ee2a2cfc094005a805a701ce91d0cbd63680b04a00a2d8f6007b76bd5f47ff8f6f40b421cea1ffe3d207ab90fff1ec881ce97b6a051c1ea692259e900cfbd1a9e8d5246650333c7a9a051c0679833bc0b8485c14c9202d787b408496049b0421911fe8442045d3d048200a249812543d72447fa2a3d746488470717a1c611ae406ba06cb0632d1436239e08e833c01ec28cfbd0ac43d4d02e1217057b04b8f855838b365443c354959c08ccf758938ee0c923d7284298f57c7ac6bd1202e1217057ac8b7ea43322332819ce3d690c920d01018f4848902da024a8212e86520a688a4602308a7016ab43ffc0a340518039f2d1f873f43ffdeacc3ffc1d0cb3ef4861197a87ff8f5347ab605a01d0d0fff02d081ce90a38d18a7a708b3f025003ffc7a9c0e8642d103ffc7a501cea68bab44575ff0e1b46bb837eda2ec10011a9e8d52435523328199e066a034001a181a140cd304cba25cc12ee09ab1683080f9e8f840182d20f49c09400fff1e958cfbd7a26bd2d039d2e3b875fed1760a382032273b3d2807ff8d16839d4147114843ffc10a63d1e42500f44c1d0c8acf7369139a273b082f64a30fff04298f45d168e0b4a0743210b839d43ffc09403d1313200e869a2ea37dd1bf48dfb46b781ae81aee0dfe06ef0386da4cc25185e24048a7987053442960a0e829a2292824841a011a0c8cca0669019900cec0ceb047b222f9c9ec2d782e141a004cf41001170c866406a7a87e829a25a1d12a60a4603402594c340c14d10c788a6a0292024cd16e4191a170c87fe59f704004241219900cd806760407a122108904bee0a68a9ed1c292291d6a54255c415c10b80b0cf32e153c3ccf45ef02f7c5e22997845592f0e8bb607da515ae9aac7281345a1dfe82abc5e222b5a43a43a5a18f485c2484c85c1829a2ec6879508b3f1e5e214580b44ed867974945a0e9505344a3a0f2910a240a2a051383b4d0ed49f28101906490700cae67452702a3d14be0530187e22049e290f14c794221d2076b01dc81dbeebda0a68851205150289c79062acb076b01dc81db6876a4769a7ca0406419240f788f23d209eb2265ccf076e42c30f209132c197a52e5019911dbc8cca054f02abc1a5615a255963b7e5596076e43b523b4d3e5020320c9207bc478e638065733a2938151e8a5f02982204824128ffd155e0a9e0569234ad0d2c8cca0333019d81a64069c069b8f168091208af4447021fc091c0a4f024a012210b808b6f10c591cc9733a2938151e8a5f02980e4914316c84a43a41d2a08008482429a22e1908e805161db0a10b871dc3c3b4459022cc1d7c0eb24479a161819ce8ceb4665033481a9e0d2f1788976585c3218f177ea8bfe05ff818000c880c8a07e7216180a68bc0603d12f0591bee8dfb4f94235bc1aee051a028c037f81c5c0e1b03d8a1ee91874861c5cb62291829ec05a407a923f5d14ae08db0230b4889dff03f5d153c33c01e0682bcd535a8ab21dfe8ad2869b234dd199406660332019d80ce8e4f67692f00e155e3bfd15ad0aaf1dfe82b49153c0fd742d210a48695a34bd19940cd20332019d819d629ed724b0482431e2ed7114760a3e051f8121018fc064103e12161876f889af1b41aec8076923bae5deeabc451a9e85a4066503e1d1a56ebe22ed821e84695a1a591a5e869846650199819a4066a067f0353c19bc0d5e06758341c3e0e0f4b45578ef200b483e1e153c3bbe45af0170109383924452901c311ae406d04343040147ff8ee20108c089f1ba0ae4910822082f052901c31110c1df946b9018101b6e271e0b8485c145af016d816ce0f87454f02abc15a48d2b434b21a61199406660335019900d380d4f06af833781abc0d07178887c1c08028b8643ff03ffc155e088e0423016096e828c1f420881710110c0c0e3bf3040145c321ff810fe041608cda1041181c883a02e202ec97b34e7dc200410010a688f3a54b52277c5e228bde05ef8353d0d548cca033501a181a3406b006698b418101e8ab20cbc22a781f0e8c4e02d20ed884b401eb212a627ce0f800eaf03ef01f81d7b416a0a3a412090c78baf645ab02d5c0b580b5a0485012180c7c06401da78874876fc11d0768885a203ef2b3f40b421faa1bee8dfb46b7835dc1c36dd0e0ffc0fff1d8f226bc6d0688531d90052400fbcb8ee07e521618402caf1145ef8353d1994066e069b01ab8181c057842bd2154044341618402caf1146a7a1aa10d548cca0333019a81a5606a40669bafa86b72be69cf8c14d10f4089df1d892d5ed29208d6e5a26035bc1c2e061c4244b9a083ef29f1d085c2f1146a7a1aa11aa486aa466501998199e066a1c77034ac0d480cef0669841550b0cebea1bf68d77070d830e972d818720800a50b53330aaf054f0ad29cffa385d0e188e1b4387235bc1ae40d7706bd035b81b0c0dda06f9837f81c0e0e2e071b81b401b4c0db70376038180dd40dfb03640e93108e83ad64f022e8c910a60b3f71dd04015d54817090b8290ae442985240757a049c0247024a816ce218b44230104108223abc1bbabac38677b7fe829a23cf91f7689df191d8a21d4a441271d5d416880b423eee08028b87463d2222814a405bc432e032d8108c0410455f82299105e3aa342702182009d06452167e3a7a44298524075408489741f0401420b020bc4e3cddd40904853445c323ee91e7cb45a04ef8e47971da8c0b030302e4d0b4805e102f103eed67803a890244284b111ae2c2256810534431e219d919dc8cf24665019980cd40ce7035b0359c71f08646429f029b8fbf4da0c6af608af443f81224080290ae04938221c0b808410421302138089c3a6a42173775829a23cf91e9c89df029a22e1d18f4857110c5a16f10cb80cb605ed82ea9175605a40637014600a340aaa07b721eb9096c0a57046d8254c148c0bbf5a4921810e8bce9046d06357b0457a781020fc8b3f1d212490511ee4bc274041dba10a610a10a4803b6d745cba32463d216907466321242e02323812540926651505ba64850c7a42e1217050b7441920800840143b721618742605c242e0a127012540b6710c5a3b79155e088e042301680153c04104569210441a568518066501da90cc8066c097d880f859f8e809741e849673e70401463d229484342884602da02de8114c8c974613814c821788c6b0cbd053443b42277dcf5c30e90c388604030608749cfcc277d2c74e66c0912e7a25e228bdf03552bc84cbc4e6b0409a81661ae686bc435d035e80e3007026d930edb42c30e6b12c74100108028482429a2e7156898369c430a0bb1872e69490076921da1167e0edb44ef096395e2286a846a921aa90ccc0ccf033501a2419de0cd302470122114b4088e04230273d6e8284ba3da1076e5cdf8e6006d0639681a458c7a829a22cfc736088531b418d5ec0ed08edb44ef816184b1c8bde05ef82b28159c65e2735236831abd8e69876dc2f7817be198147ff39a0076dae490155e05861147a2f7817be198347ff14904435010c01ae6b50b0d7938ec44298e6312920886a0218035cd0d78b44c035d035e80e3007020a7b01224d9d4e569167e39731cc02e5b1c9ac353d1aa48cca06678339c19de29ed11df04015cbc237dd1ade0d8606ff038b829ece5a618f485c242e0a19480cb8865218f4b4450613017090b82865205bb34d686fbae5a11adedd0e108c229a1bee86fc46fd235bc1ae406ba06ff01c241c5c0e0e0715053d841081ed40c71395642448e3b87248ddd618f4b92b1c9a0e3b8729805c242e0a19480cb8049c43290df75ca09f28824121991199c8cca06678339c19de29ed0faa04889c1e39378200214d1093ce4e60800848254f68122111eca3fd52af0d6f1ba18f3e824e05c1829a22e1d18f489df04ef03cf91e9c8609030439279c8f03cf95d8c048972490c2703092ebe9a2e04008200a222814a408461ba6a20bdba0c100108028482429a2277c71da85a407ddacf0071dc0fba5c7b812210cec8cee4677a19e11994066606678334819ce0686066d033381a1638f8453982238108c374142088203d11b4055c02112264c09744dca560e11ea170c88d710962ae85584485c404ab02eb8175eb2a60af8d0c66470e0720a68b6831b4e0d5ec70f4842e0215010b06fd48fba479f2199119968cce43342277c1994066606678334819ce0cf303430349c1a6c06890352033bc1a140d6603500a7b4713a38bb5c6121258718c05a41f77381a428d0235c37601eba09048534569881221149405a40fc68fbb8241214d171508496169881221711e8a4a04758247c117c04de458d02558154e0af6457ba2be815f62cea0904848e1c27012211f76b806428c014681edc87ae446b1bb0829a22cfc11dc388f5c03214600a340f6e43d72254c148c09b744d5a1129b49c12090a68863c569881221149409ba426f212411356b5fa45af016c409c805e002e1219191bee8caa06b781c2430b4e111167e387602d10f3e829a2277c0b443860424b012090a68b806428c014681edc87ae44a9829187058380b4665019d853da0488422f0236c477c14d1091c3806428c014681edc87ae44a9829187058384e07dda11847066048254f68122111ac23be53760b670457a1709110e049106fba4eb51ade06f416373775029a23cf913be048902470e080700c8534428c014681edc87ae44a98291870582a60433b219e119940cd2034001a181a16e08e19ce86744675a33280ccc0cd20342034381a0c09b744cba25cc4d5ce0710b48381a591d8fbb9443884b1c02431e93de21f280457a12500b80865c0847816f11be686fa46b7835c81c4e0dff22f3068003430265d09bc89775a631ef10f94107f82412a21c529084aa14a484cf44cf412096780344d5e1d07fe07ff03ffc1fdc0fef03fc23fc80e600731075d81d781e1c0f8b07d501fb80e8c893f6fd32adf0801053447ff01224091c37da42890df800ee285166d990ffe023a0ab301e5eb69a0920b7b18200a3ff86f280771556603cbd6f44368303d0adf1c1f7eb68e42040221c2d3808af4364235e80e1c49f20ac437c4428e124187ff030e96d38060403f3216186f66997a43322334d1994066a069581aa85e221484459f99579bd6a28cc25409ef110190488db1fc14d11ffc07b044a9829186f4c8b3f290919545788a66a50a9c447a10bc10a14b4e035b90d708d735a26035bc1ae406ba070b8361c0e3036940c390ffe023a0dc446e8085621b66213206f1236831b4e01689bbac10050b44375145278ddcc6eea888a04230dd05105e374d470ba386d1ade0d7706c301ba8114cadda028d0a8f9147ad169788c10056ebe8e174386235bc1ae40dbe036801b881be437524200a31e90ae2082f04170c3f96d3c865003160b6b861d2bb185d908d6f037081c184108051a0200add4d105e082e140d04014423374187ff01ec132a296845e23061c5ba1a35bc1b6c04e0427502299135c8d8746b90db286ff038b9b64cb728200c3ff81f7eb6cb0797adcb110d404300a48235b91ae686bc5a26035bc0d740d7a070b81c600e04061c4a7b1b3a8200a14d11ffc368e4204010446a1808871a87a1e85115e89df06c5a36390d90b43d06b781ae81af407e646ff037781c54070e061d253cd167edb16080084014241214d1170c8b87463d23ff80ae208531b6703efd6d960f2f5b47210a8085804081a860221c101eb50f43d0a22bd19968cce4669a183013be0d8b4363236390d90b43d03330333c0cd40d6f06b901ae81af407e64344833bc0d540dfe0717038381bbc070e0244253d8187487a8452d01128139e897605c9a2eac3bf80baa460ba17a80ca40adb441b91a387ff010b853b83cbe1ffc35461f7f0c3a5a3e061c828d018b063bc18710c18daf208028e2a4715a1ae81aee0d8e06efb6928200214d11ffc0dfe0717053d80f5092a3428c0c3e80a340f734407a1ec112e60a5702248254c132e919d139f04004fe68a514510e080f54f691e182d10bdd05e227f7a18a618e20a04b68f140d343d1a26104f829a23ff80a24051603b8a80c8850c53d845344c7c29a42b6d083422be09c0305e145c27be1ffc357b07f703fc80e600ebb078703e2c1f5407ee1b3e0f2f969eadbf820023469686e8cca0215010b0eb7c10050a688ffe1b11a385d0e188e1a470da1c393c080d6f06b901ae81aee0d7a03f3235b81c5c0d93036801bb00e340dde071501ba80d9004104457a20e81114084e02270212c0f42856e456da1ea1215c09df049382cfc6c7e85161b2282a3d16960b87463d215c40aac8bba02ef0195018e48cb7192f053447ff014680f6089530523363d87ff04bc03b8c10010a688b87431e231e91ffc0571023a02d2c1fac85564230831b80a300bab05dd03dcd0ca80a57046d8325d6910b5934655010b00c0c64361874861c4302018306b10889b02470227808028ffe03f32d8451ade06ee08aa22138228e8b4b0add053447ff035b81b7c06e406ff01c241c5c347c0a7b01e853da807a844ef8d6f0115e92230e75021fc124e049104470d7d9af441001170c8956025510c4829a23ff80a2405401af7027b80f6085116b850ffe027c028b814660f735ae987719ae3a13e06bc892f0253f0534463d23ff80ee285161ae983dcd0a208cba064ba327c6bac8d72038a117986d301b8864a2281a0a688973052b8236c139eade103452405d53da0cd205b7833e8499c14d11ffc09ee03d82287c12a60a4607b9a137912e60a572293040145c3a31e90d8c8d8e46b901ae81b2606d00376037c81bbc0e2a0a79ad63015b685ea0214021481754861645d58303c19741179429a23ff80ae2051202a10146813dc07b042888254c148c0f73452b82d2c16d610f607ff01dc511a408db0495ad24910fe745e170e857105dd02d2c2ab41005082086b846b9a1af168980d72035d035e81b0e07180381053d8d234d5b91b168d8e4364235bc0d740d7a06ff037780e1c0c3a430e22d38a79c22bd09280b4e59cd040145c3a3ff80ae2076105cb02e6c1fde90b244a30385d0e188e1a470da1c393c080d6f06b901ae81aee0d7a06b7037680dd80dde06fd81b20115e907e45a38d5240820855604270adb8200a10200834d41a08028b87463d23ff81ffe04c805fd0d4b10ba40602060301d84172c0fef4747a42c9128c0872070d2b6f90d7404f8036b071dc134c84266a1f0c7a47ff03ffc6a3c35164290014840ea80efb03e321d01128c0872051b930387ff03ffc0f0c0fde4745a251810e4347a3a010ffe07ff8d4140ebc0f0f03a3224fd4ee418711c2e8d6f2dcf2d3d2d1f06ba06bd06ce90e30070229ed056115b7040145c3a3ffc69ce84a604a70205c173e0e7744a3021c8134c8daa46d5a1b591b5e8d6f06b901ae81af40dda0376036381bf40e1a03780d174115e861c48a1a87d87ff8d33d09180e7344a3021c868f40a371a5b831e9169c0c77463b217090b828650065b031e943288c975a20238b95f34bb1a16342cee094034c35a623460863d215c4182e9dfc032902a3d0b80893a25d10a3740650c7a5a3d02d38146e1f7402e121705696e0c77463b21940196c325e1c4e8e2a4715a35bc0d740d7706ff038681b5c346f18750400424121a851a8c8cca0667819900cec0cf60407a122153da04405a9508ea0475822f9583c10010904845e045f901b861d253cc30e410010cc80d1e0980080f8e90840185c3234781a9e0b93462fb47f8677a47785c9c17090b8286525a03048256a1023cd677c04884673aa7b416de044a52c704be0a110461046d88f285c3a4c8c63d437dd1bf48dfb46b781ae81aee0dfe036b0386c18748a3705c3a269d09a8a94c05dd8baa86d501c181c2e0e27026a230e918ee84b141090b4f0a2d92258200a21b810cc1042168e429208f4af363df5040046a7a35490d54ace046650333c0cd408da0673833bc19a62f36101f046a09110d6e46b9a1af11ade06ba06bd0385d550437dd1bf68d6f06bb8386d764431e90b74d0820b0817021b1686c846b7835e80e1cbb22643a413e1a348d1b4665019980cec06745a0f04015292021f80914d06a170e8a8f4533ad0990c680c5208ec0a1f85c3a195118e48c0f03190baa85e389cf864ba38b91ade0706070b816110e3414d11ffe33440739039d81cfe0741074503a381d243373073d2cfb00e7889df1a04217b84faec8e21ffe340407432bdd19f7c2e1d18f4857105a7017050b8485ba084f216d00d740c9746ef038b91ade0706070b8871918748b06060ba2ee82b643ffc1d0cb2994b1d0fff051b817f04064192412e501d116780324719ed212241ffe092a02e122d381d0cb216454f33b287ff82a3d14ac33c818a8a1538153c0e8645a7017050b8485ba084f2c45c0d74061c46ef02c182b643ffc092c0531052f842191cf68e7e446db3be829a229296a1410010cec8cef46650333c19ce0cce0479a118408c02de144bd880f8200210050a688b8645c3a31e91ffe31514247024a8149e052a02e021cf90b6c05ba02308325d5a1a0e2e46b7836a80e0c0e1707138871918749fac4306018503bf8a084073da2eac17760c72427702e4d09a48c5b05e302f1c0848041042088cde4139eb37c4673a33280cc80d470407a236859f484b011e688da3f51053445370296811ec908649710ce78200a2e1d18f48fff02b88cd381d0cb21642f70bb191c2e870c470d2386d1ade0d72035d035dc1adc0d860378837981bfc0e07071701b400e3406d60375015c05ee83299039e228dc09120a5218f48a8f863d22d3817ee05c142e12bb190b740e1746b7816d083d4a770646404004200a12090a688b8742470c8dc5fe805c045af024a80b680b6704930c9d865c2117219450c848213caec8461d218710d740d6f0306018500c220d7306e301c181754a08405dd82238113c325202082104465fc330e4459022cc08b4074e474fa1d4111e689530523019d1291027ca0800853445c32cbfd1294094b03c203c191dd687784779a3bb913be0461168684e69976b2db8241218f11476051e051f028fc1f0e8791479d21eb11e96ad0244a9811840d1089f246650d1a8241218f116ae05ac03ef23d7d0fd4a512454f01184199406a10b290dfe486da35bc184c0706070ba1c6829a22e19170eb28a086d8c848213caec8461d218710d740d6f0302018300c28061106e301ba00e0c0baa504202eac1776088e19290cabc0f1c8f1e43cd01e601e568794478fac91c09dc3216423082e4d5a1a0bc704e7a295814ae2d37151f053445c32c91c65380fc603f003cf91e9c8fbb43d7284e1172689df02308c8ec178e2d0d0547a29584e7cca6065323253642d2d5b5e23053445c3218f10c0207a247eba3d490f6289df054f01184649ead0d025d04e68200a2e1d184c061c470ba38693c088d6f035d037681c6e2edd4360021280ac0887645eb820bc0cbc8540605b0400429a22e1918f48a92054b03aa81ef607d2079323e6d1e7687d044ef8a1310bdc325802ca22c9d08c20c4707ad2146832480a8f576b23869642486ba065b9ad58350ab3bd199408d7033b105294b507a4828d0a0685c3a2eec4b7410010a68846105230254c623e2d3617cf080f82412354959c08ccf046b92e9844f016105fb6861c42a10385d1adebfb20a302cd9446d8f6e9443a8f185a704e680b8285c24a4824a79913245c91bfc87004381278191ade06ba06bd036d81b6606bc643b2ec6470ba1c313c088d6f06b9035b80db00db70200a29481114089e022881041135c651e1ffe048918750c824743c31e91c2e8e1b46b7835dc1c5c0dfb064ba16d02e041005170e8c7a47ff815c44a48318058ea81cf1146e05fc1019064905d8c8e1743862386914a40d6f06b901ae8151e8d860378837981bfc0e07071701b400e3406d602b80c764192e85b40304817090ca88634062902ea90c2231db02082c3f80964135213160abe17b704014613016e80a64c50e08028c7a42b88c6e45d8c917245f3837f91bfe870046b7835c80d7406e807198376c1bce06f2038c015c0091c0a5218d00325d184c05ba0585221382b041005170e8c7a42b88385d0e188e1b46b7835c81aee0d8606ed01bc41bcc0e2e071b81c680dd4057002470294863400c974613016e8966c3ffc0b68060902e1217010ca885a402db031b80c5407444547a1cf942700a560230839ed52c20a5e073f2236c59e208f3584f0339d19940cdf033b033dc089829ed0499908687ff839e962f8296a0e790b8645c3a31e91ffe0571051b817f04064192412e501d11091c0a9e18a8a24a8149e052a02e021cf90b740461064baa5841c5c8d6f06d501c181c2e0e27030e230e90c180c17504202eac17760c7245c9a134918b60ab304b9069102b5410050ae20a8f58a0a30980b740532030e2385d1ade0d860378837980ae00b0a44270452820021005170eb11717642187118748d6f030a018440da40daa037081c181c4e208406392be89142c0a1a04d3a1349105e095205dd810410970883a0280222e8623e080f43322b4706674110410568cd6466ba33280ccc0676033a2f368200a2e1d18f48e174386238691ade0d72035d0372c1bfc0e2e036801b58192e85b4188004ae0134e84d448f5810413d9e299e0802a0a14200a10590cecbb1961d8385e09048664466723328199e0ce70677884b053da0488447b211e908bc08db51130d6f044f2fec8200a31e953b8307a079528a3d135e309d169e8c3343e5020320c920294811140a8f4457a2118435a041042e0220bc0b682dda07a7ab8c03f2c0c9742980f6f8200212090a688b86431e23ffc0a34051807af23dbd11b61f9516700b3c45f3c309e0407a22fc12ae08f34673a19d119d68cca03330334819be0676067b81ac819ae0d1b06830113053da184c44cf2597808800536053902e4d0910893344fba16e01894191a0ab4bd860802917245f7837f91bfe87004381235bc1ae406ba06bd0362c1b3e0db603740361c0d78048e052902228115e884610d0a1041213c84110417842f12a46851a028c031bc0c080f5e4ca30f6f8200a15c44a482ff402e0217050b483017101907bc43248104f4247024980b68092a0547a2238113c0451052b010410822082f182a245c917ce0dff43802436d1ae406ba06130376c1bce06f202b0015c058542e1d605a2ec8430e2bb181ade060c0613018440dc2070607138436c5cb20baa45d58c10552d421381e6f053445c323c7d1e568f1e43c722a7808c204ee16868273d6066aedc04bf0b9382002203d5e1c2fc157cf2235d698c2e1d18f48e174386238691ade0d72035d036f81bb42fec576ea1b881c3e0e2a0298032dc0ac089ef06392172813fc316a0a800542028d0146018de0c6b044f0c0291c2e8d6f071b8bfb1184c197a0800853457ca818715d8c0f1f43c823cad0c18061403c72236c08c20f1e427707f6c5f3c2d0d052b8203d111c097b139f05ba044f0bf6d0a842f9917f6235bc1c2e4bf208028c7a46b7038b85d908410464ba1c310e1c888702da035c81af406d00364024ad105c413e08028c7a501907bc40820904f420b020b80b082fc808b9018711c2e870c46b7835c81c5c06d010d18c9786ff21c011ade06ba06cf882f5213c71e60a688b86430e230e90c2806110302082101e3c8c7242770be89140e0a16028003c7d08c20a46168f013d85f48056a455982e4d095c09f2426f21a39199e343e0d2ca97925bd0a674633237390d74389a0cc89ffd46650339d096435bc70bc45c918de070049d185c297630187152d4061403ce27e5479bc277d32041ff81ffc0fff03fc227a83a341ff81ffe0f1744f50e7783ff03ffc1c7689ea1cd7296a1e8d1487209f292a13fd29ed49ae2f498200214d108400421023d229e853da933c099d0d4f46a921aa919940ccf03350339c19de0cd314f6810015e6c809e290e4c0a08242bda0a689f0704cda26795e6e130609048b8647ff8bba05e9211e24673a33ad42560cca0669019b019be0d470697815a9153e0a9e05c9a2c6812f4250b4211224c844d414d1170c8a7a14f6a19d9199406800695813390ad4897a26c50664466723328199e0ce706778a7b48f14236cf704bc7c241412095e5229491096012210cec8cee5099033280ccc0680067faf228673a33ad42560cca0669033f81a0c04c11337066a02a8108794a4a3be854f82a78332cad48458d0332859d28ce70352247890ccc0cee53db087e08030b8645ef02f7c5c9c10011a9e8d52435523328199e066a0673833bc19a629ed52b10bde05ef997886fbaa6286fd46d041a568d2f434c22418093c0cca0669019a852f20676067f01a7019d60d0704cda65d808f49f070260a1260125c055844bb05860bb62ee285b382948111608cf125705860f6ea7f791a5e9a3f47fb05714bed040046a7ab381199404200695856a85c3a31e90ae20c3a57630bb210ca40d6f037081c18182e892a049302eec503437f81c5c4b76170e8c7a461d218710c120608061301844192e9fa917552dbe16e3a214c5b8829dc07ff01d380f300f2f43cb0391c1e3eae4944d7aead824723be901907ca0324805a2173401238149e0a8f452b0b9c859c004004200a1209111c08461733810410f2084110417820b85d1229ed02442b72d19ce8cca0332033dc101e893356f4016d81e3c85325cb30400429a22e190cec8cef433c2b78519940ccf066902f1c19ce0cfb0343033381a160b93423d2b530101e85d6053d0b7a09b94100108028482446d021185cce041043c82104411ac406e40768401442301041105e082e02448293c151e8530052f0b9655c5408a650e1a19485c3a31e90b8090db084f216d00d740c9746e3038b9140c8d6f062b81c181c2e295617550401463d21e39149c20320f9406490151e8a5602d10b8a540768530052f82978111408460208225ac5c600c9743048870c1874a5dc114d0e2e4719235bc1aee0db6036d118a92ee12fc8445010010802888e0423010410822096b02470b7685c2c88da0407a1991199c8cca06678339c19deb72e0800ace017080b72d5c06184619cf0534433b233b90cf08cca03330334819ce06890685811e913540a7a5bab048245c323ffc0910adcb54b42339d0ce885b60665019983f3605c04336034c819bc0d370795a2d78110c0a9e02ad02dbc08448adf05e38467c57b425ec5bc22dcb4673a33281a2c0d1e5bb70cee4677a1998199e0d1f068b827ac505c13b013a4061c4270286b838643c79139c860c030e2385d0e188d6f06b901b601b6e462a477c120a08208876501f0d6e96b30b6e05b84a9dc028d0f1f94ee01e395a30088a115f0b87463d218081e6487b24519299796a08b6d05b66a9dc0e9d29dc0f310ffe14ee03cbd1e3e851a16c6812090a68a0320f7889728209e0f2b444703ca9153c0b4602c302abc15a48d2b434b234bd199406660669019900cec0cf7033d033ac53da202e0244284b116de08d70535893385c3218f110b40aca0567853e50cc88ccb4667233280ccc0ccf067d81a181a740d0a06b30b53040641ef10457a413c10fe088e0795274650bac06060ccb219190bc20b6e0b05040045c32203d1996a9c8433301710e70c1fc16abc14d10c7886060b4982e190bac0b9342f082f1c111c273e170c863c45c7819095954a7703cb412090910ad315a9505344a7ca19913ffa8cca024f0339c47942e190bb0257e0b601242091c1222170c8d3e06a38353c17268b1a59d304425a8129dc1c8f0534449f022f969542e1d18f48d8b4364235bc1af4b4420a301e4211b408d716988b495117cb4b60800848242208110880dc14d15a4a893e02d8023d9092086744333067a8241214d1560e8488453d019d921b826ea1a2c8d1746650333c19ce0cef5a0f0b87463d2362d0d90926e06b7835e80f1c8dfe071701c38992c1a210d128cca03330339c19dc29ed11ed04aa022089b6881582978547c42dc29a4197085fc118411e6948909f50b4705b3ace685c9a353d19940d5a0be1088e08450a5e595d0609192f0b8645d782eb8593c34f959bc34fe0d4286a24665019980cec067459b50b8642f102f182cf417091bee8d6f06b7037f82920abf21a9e8d5246650333c19ce0cef14f6847a829a22e190c78aba1561121710175e05d602ec02eb85952047a4479a14f814e629ed423082c7c0cec8cee4677a19e119e48cca03330333c19a4066a069b034ec0d4206b40352033380d340d67161b0b1d9193c064645b702cf918bca226151e86e84815a35bc1adc524208008482429a218f119ce86744675233ad199406660667833480cc80cdf033b033dc19fc0d16068f034a81a64069c06a381ac81ad60cd7066f0346c0d240d370351035a81a4c069e06830356c53da048856160b135166c2c730595a1180101eac764224024cd14d40a6f02971dfe83ff03ff81ffeb0ba08008534431e21ff81ffc0fff05af82c7c0c8c852e065583178195c093342f9213d813ec2c5942010107808900997458702b7c13be088615e70400429a23ffc101e882b422082bb80ae80526057f029f913bc113208008534431e21ff8167cac3645af82c7c0c8c852e0499a20f80abc844a02bf032cd0a740a7b04fb817c913d60997450704c1820021ff81ffc0fff0595a1180101e855c058702b7c2bc418f10ffc0ffe07ff82dbc0b700b0e056f8191916be15e209048b86431e21ff81ffc0fff15ffa2c780b2405900479a339d0ce88cea466501998199e067606990351c1a9e06b2069b81a7809108b9342f102f18167c8b6f02dc02c3815be0646464d05788200214d1170c863c43ff03ff81ffe2bbf023d223cd4258053e0537029cc14f429ed423081180163e0591033b233b919de86784679233280ccc0ccf0669019a819f60680069b034ec1ab406b4066d019c00d1206a40667035480d340d670407a2e4d157605e202f082f1c167c842245f32265d0960abc0032322db8161c0adf044d215e11364272e0c0c327a0800848245c3218f119ce86744665019980cc8066c033b0351c1a9e06b2035101221172685e205e382f18167c893202dc010880c8c880f45af811800aa42cae111c24ce0800848245c3218f156b885e215c0a339d0ce88cca0333019900cec0cf706a38353c0d6406a214f68122117268baf05d702c9d53d20b5f0407a19190cb00caf0499a20f859d410010a688b86431e21ff808f488f3453d0a7b508c006764677233bd19e48cca03330333c0cd406800350835680d480cce06a90359c101e8b9345d781760175c0b2745af81919195e0b3a42f9210844cbc10010a688b8643ff0ad0008f488f3453d0a7b508c006764677233bd19940666066781a001ab406a40667035480b3c880f45e301084172685d804cb85f2824122e190c788ce7433a233280ccc067606a38353c0d6406a202442167916768bc602dc02e4d0c8c8baf05d702d7c593c2e190c7887fe07ff03ffc0b900c3b030f030f8187e062006430321c0e6c0e6f076503c680f980fb707f581ff0171605c6063f83fe91fe48e9246638251813d4058c156783f1955a2aad255dd040042412236811ae0488433b233bd19940ccf0673833394ac41005170e8df746fd237ed48a20d6f035d035dc1bb40dde070d84cdd22ac1872080087fe05a70a7700be0879a46ad2356d19940cd20332019d819d62add553ba10b00854203e18f4a0320f94052400b8285c24857030e90c388652032e13a29562053483ba22d3ca3a4ab180ee8851c5597086f25e305a8101907ca028b610a1244b053455612145853b81e6a54e68586056782b1c15962a9f4673a19d119d68cca0333033480cc8067606a381a881ab62aaa43ff014680a3005f147b3aa9503de410010904a5ca07ed2a7ac1654880f445f0122108d4167a0e3080f2551429ea020023ff855208cee4677a1998199e06a406a703338101ea3fd05b9a50b82412a7b411eca5ca07ed222f91df410010ffc2a77433b233b919de8cca03330333c1ab40d1f0667017c50a30051a03de23d9d54902a5a101f0518028d01ef154c03d9e0800a9dc03cd210b8548c8518028d01ef11eceaa54152d0a98119dc8cef43330333c1a3e0cce1524080f82412a7b411ec847a422f023582444255c117e09f6447b2346925c4a7b608008ce7433a233280ccc0664068f0346c5490080f44ab822fc4fb411b012ee283e53d62a3107e92a845541e0400429a2a7e8101e8ab208f1229cc53da86764677233280ccc0d1a0352013e911d4167a0800853447ff015f04b940fda454f0a868543c849e14f6a33b919de8666066781a901a9c0cce05b9a50c82002120911ec88be53b104004673a33ad19940cd20332034bc101e855a15a50fd255052339d19940664033b0a7b54e7c10010a68a9fa0407a2ac823c4893e14f6a19d919940671069582b49153c0464046d08f3824123339199e0cef14f6823d942580488445f03f693f3685b6055791bf824128ef029a415404e368460059521a890ccc067414a4812090a688460047b22ca9093c1a450d430a3714c6080c8290e53ca23c49cbe08008664033b0203d0904a3fd047b2117824441001101e8ab208f12236819ce91700b3d0664466723328199e0cfb03430342812be746611ae23ca155e08db059d22dbcffec362d0d8c8d8f4364235bc1ae40d7706bd037cc1c1c0dfb038702d9c25d0170208008482429a211080882080f43322332d199c8cca03330333c19ce0d3a067781221093c047a424c024b82c0c203d0aa0a5ea18748e17470d21c391ade06ba06bd035b80dac06c80a4391e0870ba38691ade06ba06b7037f80dac148723ed07fe07ff838ed0b1839ae08028b8742530253826941ae81ae6521e155e2b4a08008482429a234ad1a5e8cca0669019900cec0ceb0407a1221104e535211761fd65293053444efa87b829a28ff5093c046a0673a24cd199433de0a688d4f46a923328199e0ce70677823d9093c421a11ec8460101f0b8742b888715179c0c171875040148be047ad105e134a088c24ae170e8bd205eb061c90e3853482412a4e8477c840045c3219d919de8cca066781a00199c0d5202672664143f4100109048534422102928127c047a447b21178123e08be14852a4a50d008cca03321efa86b906e2820022e190c7884ce4ca7820fc101e86644665a33390cd09fcd066501998199e0cd20343033fc0d480d0a06b301a80098289ab058d02adc179409ba42ce2181816dc191a1f7487e447e783d79168e29020ca78944c7b7c1ff81ffc0fff034021a050d048cca03330333c1a640694069b81a7815be0b0e02bd2302d448c10010904853443ff03ff81ffe057c14688a2c10d0086814341233280ccc0ccf0332019d81a640d0e034a034dc0d3c080f456f82c3847fa048842210292851228c0b04ab04de829a21ff81ffc0fff0220812a8133c86804340a1a09199406660667819d81a640d37035301a7815be0b0e10e3810010904853447ff01221093c08f6420a0118015e68af2430305b28200212090a688b864267266405142080f44bd020fc47fa0b93423d23549127c4baa090487fe07ff03ffc0cc88cce46650333c1a4e0d36069d833bc1a660b0e056f88ef9090485344221024f811ec891f045f02a9c579414680a303d5e08008b864673a33ad19940cd203320353c1a0c87b6216c2e4e15b68b070ac328731436a3adc1e1407c407d301fc41fd6963a14740ea603be03df80f9007cc4b1d0400424122e194e02857c142621018101c08b2045983af81d7e0ec70479a339d19d68cca06690353c1a0c0d2f026725a1c3320075045c9a12f01796075142b5228b8153c25ca0eb504004241214d1170ca7ee454902a4c0a940b9207bd81f480fac0fae03ed0201c171c056a4695a1a591a5c8d2f434c233280ccc0ccf0669019a80cec0cfe03440357c0d640d0e069b8349819d60d070267226792d0e0f5a540e2136013640af6509601221127c9a720904853443ff0a0344fea844204d981221093c2800023d23078125c08d60497a7f68241214d10c788606026d0191950000488449f023d9117c07d0428d25ca8241214d10c78849e0297011e914fc88d6049701958139c13060904853444dd229cc1494047a446b8488820021209170ca74b13eba129012960ef703c2026790d0086814683233280ccc0cd2033b0343819d623be429a21108149426da09048b86431e29d9c4f8e27c44220812a8133c868143330343809b889b645ff028ed2c7418f119160fdf4b1d04004241218f14f428a3b07c701210121623ea11aa29eac0ad48a9f054f02bac0aec277052cf83328099c8664033b0353c101e897a20f327a80267266413b141a010d028cca033307f0d1a1c0c0b212b040045c3218f14b1c85fe05ff02e284f24a762026721a0119940664033b09c68407c10014ee08cca0332019d8101ea77e4675a33481a0c0d2f026725a1c0ad4897703d8a2a780f748a2e12e50fd78200212090a68a3fd0244211081494093e04dd211e91a1c883f033301a04267419c419ce0686069582b590ad48576054f09b104dd41209170c863c451f818052c7410010904853445c3218f11796042111b18203d1726907303322333917fc060106650333c19ce06860677884b00910844247210400424122e190c788fff02e401878187e0c86064381ff01d24a71013972332819ce0680069581a842d0e0f67428d097281fb48a9e0593a16c025a4212c203704004332019d8101ea71a139305a4408a21eaa1a0c8d074669019a819d606980cbb015a90f788a9e028c097287ed4100109048534421001084099c8d064669033ac47fa9b8e0aa004aa0fde026791fb4868046832332819a40664033b033ac32ec07bc428c25ca85c3218f14dc28b8f02e403218190e0ec707e9216184de6932f4f66a4d34695c100109048534455782b591a568d2f434c2332819a4066a0332019d819d60d0711e8080f8244224f823d41001170ca656135b89afd0d00868146832341d199406660669019a80cc806720687033ac0d3026c042c3087a115ae932f02520252c153c26c404dba2bbc4db414d114e60a460525259483c0a668820022e19099c899e4b4386640129404aa4d2b04004241214d1170c8a920549815281ef607d207cf215a90b0c0d2b434b234bd199406660669019d80d380d37067589a6c09108442049f02bc9123e23da09048534424f011e9125c049815ff0400429a22e190c78a66842c3087e13d8a0bfe05ff818000c020644063d899c10842080f43322333919940ccf03388339c0d0c0d2b06a5833bc15ae8a9e133aa1108477641f60a688ffe1332a26e9149416ca08008ad64695a33280cc8069c0407a10782c041f081f9c0fca44b9040045c3218f1179604210407a8d8c0cc88b93466502ff80c000fce469b016182bd4100109048b86420302038116408b3075f03ac911e685860673a33ad19940cd206a7834181a5e04ce4cc802b5917962e4e0800848245c321ff81ffe258e421e021e810f6043e0487838e90e3c0721039401ca81cbc0e66073522018120e258f42170964c4b920b9346a7a1aa119940666067381a000d0c0d2b069b01a840d60068904cf25a1c12a40e4e428d0649040641f28130722a784b941cba155e2b5a0a68857102b5249f8155c0e5a52e501cb94baea5f202e022d7815ec860403030313c164e8b37023d229b84bbe0c37470ba35bc0de20de60717015c0834414d10b740a4f0547a29584bb825df061ba18710c081172431b026e91bfc8a7306b7823d90dc208ba140d060c030a027383934385d0e1c8d6f06bd08490effc17050b8485ba084f21ae8124c0a4f06df8371831968a8f44ff228584f7c169114842acc4b72056a434c219a81a0e04ce4b438577c09780e4e43932393d0a340a5e0c92197785c322a780e5c85a412d202b591a5686984665019a81a7c0d47068382c68099c968705e5039390b38851a02db1f9b85758967c2d0e0e4e428d2290829a21a051a0c86660669019c81a1c0ceb04dd229cc148c046411ed0c0b04ab0664125ac137243a438fa463e23ea12b1894d90aa0085b0220812a80ad4899e434021a051994066606990335c1a6e06a606ab820ad09048b86431e295c116ac0b5a057b2302c15662e4e1966191a15be048245c3218f11ffc0ab311bc02e4d18160bb3457b2247c193616ca08008482429a218f11a9e86a846a928d8d1994066606678215c19ce06800343019f019de0d0a06b3013392d220421041f810781356056a456b22a7815d6057604dd229cc14d40a4a0525811e847fe253a0244219190b7024ce0ffc0fff078583e9d170c12090c7887fe07ff894250b540b5702d603c2c1f140fa703f803f991d14a1d2076fa10b84a2294761bee8dfb46b7835dc1bfc0e2e070da3f89201a2a780fd4a512466501a002d0e194f07afa1ee1145c8a424a1c10020b4807ea454f240383320351c101e88da02ad0b3a863d23ffc49922354126e2214c49cea4fa477d81e090f0c078a073ba14700b5093ba49ee87d402d423fc863d23ffc0b5023f51239a3e7d0fb00742428e08bb11ade0e2e08c1a16e8192e85b445db07fe07ff81dc01dae0ece076d03b981dce873a474b08f81269c2e1915ae8ad6454f82e4d3f868bcb066501a0026748d610cc88cce46650333c0d000686068508ab445208cfe0ffc0fff1225a214c085c197a42b3015900cc88ccb4667233280ccc0ccf034001a181aac06a406850359848ba23f5125281dc01d9c0eda077303b9d0e74876e515687ca00b8285c242dd016d09d142e190c788c7a47ff8925048e68f9f43ea01f600e84851c1176248411ade08d30717092148c1c2e190c788c7a47ff81e090f0c078a073ba147045d8921046b78234c1c5c23ee42db016e8167c8c97462d819300b68064642e1218b81bf48b93435d0302c12ac0e2a05d9a311c639c1ff81ffe23f711fe0915548cc0e8f03a4214703e50205a42e1216e9169c1ff828b40ff6028e04fe40b8285c242dd016d085fc16a01ffe0770076b83b381db4073a474b238f83ff03ffc1d0e945a0fd10df746fda35bc1aee0d6e06c7904f820021209170ca3ba1201a2a7c153c0aea0575815d8158c0b93520b21a010d028cca0333019900cd806760342034f81a8e06ac0359019c80cf40d0e0358835a8101e8b1a04bd09094091088de0211224c859d414d10c788a4a026f226e912a609ab4463818a00920853e064f019190c5c0c1a0bcd0400424122e19099c994f04bd02f28101e9f2e4665a19a10ccc0cd2067301a900d400471458d012602ce42e190ad492f905599fc582d40169076f4522c29a41ff81ffe0fe74a2d0e8b88b912dd87ff88b00739c1ff81ffe0efb07bf81f290e80945a1daf0fff073ba3b390a38460e08008b864695a1a611994066a03320353c1a0e197a43db04004241214d146b2a38f421708f3847748d4f46a928d8d19940ccf067381a0019de04ce441fa3bd824121540088204aa04cf21a010d028d0646650199819a40676066b833ac105688bb10960488823d212791d641190a6a410010904853451d5a1a011a0c8cca0669019900cec0ceb0407a84b023c4893e091104004241214d1170c9990026722e4d12f40ab305e50577c101e856a433223339153c0aeb02bb03328199e1f2e4343033bc1a1408d704d581221149426ea080087fe077303b9d0edc9e0602d203b79153c12d211b188de0101e92f903322333919940ccf034303428455a20320f80104f85c32216c088204aa02b522679156606804340a2e4d199406660605834c819ae0d3706ab82ecd15be082b45930af682002353d0d548cca033501a0019a6197a0407a12a84cf44cbd1a44100132f4080f42ad0ad6820022e19085c0ad7456b22a7c3f868cca034001339179604213d110b8642d208cfd085c0ad7456b22a7c0ab40ab33d110b8645c3a1ff81dcc0ee743b723b793c0c0a9e08b9015a115ae92f90559865e90cc88cce4669a3328199e066a0343034280d5422ad05c9a80c81756104f45d521b210c2240de0ffc0fff10fc2214c085c197a43322332d0cd08cd346650199819a4066a0340034ac0d4806a0035508c0d0b500770076b83b981dce873a476703b69150c3ffc45e822de4785839dd1d9c851c09082234c155e127e454f0460d163405b61675040145c3a3ffc152e0fa703a128ba876d446082e141b301bee4896155e127e454f0147016341210446982ce90b6c44de1fcc8e8a4a2d0edf83ff03ffc45a20740074583a3c0e909fdd093f22a7845201d12213c916f244b07fe116008b311fce945a0ee107fe116183b9d0ffc127e454f014700fd893f92149145a076b83b99150c1ff81d8c945a1d2d0c7a46fba1bf11bf686fe46b7835c81aee0d7a0717038381c360dd6064ba8719149e45d20a688518028d01da91da6895305230133112e6135144d58302c4dbc8a750b5005a4093f8ede85c32516824fc8a9f054f02e4d1dbca290428c014680ed48ed3425e12fd8f9410a48200212090a688b8643ff03ff81ffe2230112e01e781dde0e4b03d0a39e91e8e8f4a079fa251813d40cc702c305db043d08d2b4697a1a6119940cd20335019d819fc069c06a7833ac1a0e1f0710e9a65d83fbc849e023d223d908d4049804970203d104e099b4260a2f2c0bc8160a0a6887fe07ff03ffc13be21f8072d81e081f3e0fd307e583e180fcc8fcf0743a1fa1128c09ea0663888910a8421f94f94024a8149e05c247af216902d0e87e4454f07ef097cc84ac3f9a21320200212090a689fa2109608720407c11040954134c133d053447ff088a913be21f8101307e683ff03ff81ffe07a1473d216307a3c10050a6887fe07ff03ffc10fc21e044ef887e00f040f9f07e983f2c1f0c07e647e783a1d0fd0a1f950fd03dbd0a301f280c9202a3d126e0a5e029803d3d440885a40fdf07e4863d217050b84909e435d01c001c541172063ba19410ca47e50ca7c87483b741001170c85860bb6087a11a5686984665019a81a9e0d070cc801339133c8b93425510b6820025490998431e914bc0a8f4ca4a1ba1196c4b3e0ffc0ffe07ff81e781dde07a1473d23d1d1e940f3f42c305db043a2076842d4145a8fef27b751a5e8cd20675a12c8c23a302cc2e435bc37246d68547c1221127c478e21640b8742b890c786c32361d1ade0d7206cf81ae10d142e1d0c120c37461d22f38436608a6430b236291af4385a09d804ea0547a27191ba48d721b6f0c7a50ce232380b788df3437d235bc1ae40d9f035c014a80b68040144230229c0820882e12570c7a50c20862c43288cbb0547a1ba11ade864218f485bc464ba6cec37d431e91be60dfe02de21970acac31e91c2e8e1b46b7835dc1be606ea23b7040145c3a31e914fe2159470ba1c311c348e1b46b7835c80d740d7706c301b281b4e06d806dd836f80dc80df3070f838a81bf605bc4529024a8149e065c065b013580b8489ee04230229911cc09da450f0263926d005ca06392169062d4100518f4884605290293c427e870646b7836180d940da7036c036ec1b7c06e406f98229911cc04d604f7016f10cb80cb6030e22769143c4da218f492e84fdc21be90cb80d7207178c978241284ac425804884677a64280cec8cef46650333c0d000d523e0f16600a690ce74675a332819a4066406a783418f83c100518f48d6e06ff038b8192e85b41050a1005105c04160495a1b411ae4070c038a12a385c3a31e90c440c46064902e5c0b9c0c8f07752834d14fe20e407e9a11441eac9f9607bd283b51ae40db206db83838135c20f846b781b281b4e06e441d5040146bf8385c2922840142b8820bc082c04e002c20305c61bc36580da80dca107382398098c287e0802842404238a1f82c305db03dba8d2b4697a1a6119940cd20335019d81a9e0ceb0683865d83e0e0f7a452f0f56906103f4d0b0c176c1058a7b750dc8869846b7819a80dd00d070547a293c14a407b44b438f4a8200a82f51ade06ca037220b7837401c181c2e0a8f452901610fdc411441eac9f9607bd22879108e239a0a6885860bb607f793dba849e0695a34bd19940cd2033b033ac08f499760469828787bd4211820842e1d18f485a802e0a37dd0df88dfa46fda35bc1ae406ba06bb837f80e120e2e0707038a831968e1b08b9031dd4108061a4f6a22f4c184c0baa46290c9785c3a31e90ae245ba0800848242c305db0155e132b4695a1a590d308cca0333019a80cec068403440353c1a1c0d07024427c780884080f42a807c8c0954197846059d19902e040183ff03ffc20268cc7038c21d211dce86ba06b990a18218821ac208416a0fcd412090ffc0fff0773a1ce90edc85860bb6080c8290e0ecf4ff7932b87ff814483fbe8586028e01ce93fe48518028e01da93fe0853444ef025cc3db27b721ade35fe17b415820e044b760a688514028b01e414064521e290e902e22f904f613e70e2a18ef0d6e46b78385c216451fa080085b0045f011e1092088da0220080f88f1080f83ff03ffc4042074845878e8783ff016300b101fa20ffc0fff039e21630799c1ff81ffe0fe642c60e8a83ff03ffc085c176c0f6ea34ad1a5e86984665033480cd40cdf034e0353c1abe0ceb068387c1c3dce0896057fa16050ab0307e146e3caa2d1e10420904853443322333919940ccf0673833bc0910893e022f08f2851b81470767c227c769434ad0d2c8d2f434c233280ccc0cd20335019d81a9e067e069b833ac1a0e0488444f9f15828e076e82c31f6987ff8147039d41540088208bf04ad823cd105693310ce9055a04bd810890a109acb19b70df74fd88dfb85c32199119a68cca033501a000d5415df0cc80b9382d4073a820022e190cc80d4f09a9080f854f07ee508c004410255131b893c1f9e85c3a1871186e85da3bf90560161508f34d1f8d0686b7835dc1bfc0e2e070d92ff863d2325d258e93260e31040047ff8203d112e8ccb4333067082ad05a45097408da26bf040045c324be4fccc16903e50170625a415df0cc810c48217065490d008d064665033480cc806760675997682d8022f824841351134e84b404b39034871721c611ade06ba06d5035cc0e0047ae151e8d6f0dd10b6e196705a81dcf05fa0e7387ae8f3c435bc1aee0d6e06ff036b88f5c38b90e308d6f035d036a81c4e0700063b27d2863bc66d0547c31485d541001090485344217014582ed81edd4695a1a591a5e869846650199819a4066a033b019f81a6e0ceb068387c40244422f847b431e91bfc870046b781ae80dd007180547a194464bc2e1d09a89f39134f0b87436621b391b3c8d6f06bb835e81bfc0dae038b01351134e8c76463ba17b0177c2eaa170e86cc46cf235bc1af40dfe038b02ea918ac31de199686684333033480d4806a032b50df746fd264846fdc37dd23e037ea1836097604e5a2669095426aa170c84ba022482669139489cf44d52306c12ac2e4e08008482429a27c1c1da4893e023d223d91176045e048f82478101e883f3df30400429a22e192d2215df04ef07b7c407c362d1b1c86c846b781ae81af47baa11b4203e0a688b8642672266d13be04b0454f82ec857bc362d1b1c86c846b781ae81af40dfe0717038a80e1c4a8e08008534455902bfd083c083b0267229e823d4267912b42e4e265a6ca62ed80ad742a81ec8834c249e10cd4085b068384ce85c3a31e90cb40bd30c2d0411101f096a04c38baa82002100809541b294970899e8200249e0265a203e08008d4f4355233280cd40d2b06698203d265a0ab20e8c0ecf83ff03ff81ff40e6a03b103c580f940fb207f383fd80ff09e8703f4278c4170c87fe0f4521618198c1e860e98237f91bfe87004381235bc1ae406ba06bd01af80d980daa03740361c1b2c06de06d981af009a28a8f452901248091c04d607a3a761d3b268c0b3c6f1cf10efe9d058da08b9382c41e0783ff074c11bfc8dff46b7835c81b540d870268a27583cf207e842c41e0682be1d93820022e190ffc0ffe0efa212900bf80ffa073501d880f940fb207f381fe81fec07f84f0522c2c0b101cf143f4278c4198c1e574e98237f91bfe8d6f06b9036a81b0e04d144eb1d9385c321ff83a608dfe46ffa1c010e048d6f06b901ae81af406be0366036a80dd00d8706cb01b781b6606bc0268a2a3d149e0a520249012381ecc84d607a3a761d3b2684ae02ac02ac813ae0b934d5a06d04773c74c1170e8dfe46ffa1c010e028d6f06b901ae81aee0daa0374037dc0da80dca038501c700e3006e00268a404c17a4089f0615831e90934089b049b81270131e8a8f4f058325d194e052805bfa27b818d4287a0c62197a3c0e04890efe9d308e98237f92058482a1c2e870e46b7835e81adc06c8209f0c9e0c8d1d2939f50c7a42b88329860bc100123368af745590611869b41ff83be285fc1cd50b8743ff03ff83a2c9d314585874c11bfc8dff438021c091ade0d72035d035e80d7c06cc06d5036d80dd0070606c3836580da806de038501c701b660718035e013452026097205e904f0c3b968fde42c60fe78200a1ff83a98858802c603fe80ec40f1607c983ec81fcc07fa07fb01fa13b241d9a424b0227c1ea69db4452f8263d081066f2151e85220200a12090a688b8643ff010983a9e041047a3a104409dc1d3f026f2110809109021433b233bd15640cca0667834ac1aa413620ad1048e0ec9a2758151e8a52026b02abcec3c73c8200c10050ab01d6e02470763114a47626080284d60ec382a3d13ac73ca08008401429a21ff814fe092702490293c1ecc84260208222990822041c42610275c0a9c0f774d5a015a1144c0ee74695a6ce4c2341990407c14d10c788c7a43ff01258113e0c2b07a9a306c111c0937024e02a3d0a441d4f07a3a13b83a9404de4343233280d1006ac03590273d0bcc8a5b062d819190cbc064c192f05710d5da294c30541ff81ffc7142090484420244219d919dc8cca0333034ac1a74056845738580820022e190d0c8d0e4665019980cc80d4f034b0203d17268ab2054f8568852904e08e9601ff83a5a85fc1fed1b2e170f1d11080314f909961b298200a37f90e048d6f06bd0362c0d7808af4227104886ff21c011ade06ba06fb81c602026420a333214d229f22b5a21b8137a08029cee4e78873f43a0a8dfe4381235bc1af40d8b06d501af0115e84d142131048824e042a82e042e1d0ffc0baa48be02fb83f1431e916b605ae0b8107fe07fb22fe83f0c10051bfc8dff46b7835c81b540d870268a109845341ff80b180b160fc507fe07ff01fe117f43efe080288af44439a3b85c3a31e909a01ca14301017f0e6cc33fc0d1204c0139f0558060d84d102b4416f086dc24cc24441ff81ffc0fe703fc272a0170e8c7a42b8817d8397a85a805d5237f91ade0d9206cf81c183982860a460b21150194c04b1373d05bc16ff057106c581c18394422be170e8c7a42b8817d817548dfe46ffa35bc1ae406e806fb81c180df41082430521620191c0ca6032902dfd389e16f20ae210134330838b90c148d6f0e0d09bf182d1c6646b7835b81be60dfe07170404c38fc1c9403ff03ff81fde117c0ff1040145c3a1ff838f6896702082227811361c8a07fb1b2e85c3a31e922f8858c060301920186e8e1b4857035dc1bf605bc0b8107fe03f9045f07f3c2e1d38ee6cba14fe24ae0a64427a08028b87463d21ff8180c0ff642c6030dd0e18870e46b9035e81b4c06c80457a20cc111412e20ffc0ffe06c5836480d980d9f036901b840dd00dd706f5837dc1c2e0e1e0713838cc38a28ff647f7a331c0b1842ca091271360bf81fe2126e0cc6151f040145c3a31e90ffc0ffe02fe039a80ec40f1603e503ec81fce07f8424706ffc0fc49bee459f8702c198c05f60e1122ea914fe0a520495014a81bfe87004841212e116fe8d72035d0162008100d87036f036cc0e3008a6426b0467864bc2e1d0ffc0cc602fb02a3d175487004380a1c090d740d7706bd01c600dc006bc0db486e5436840c734773a6e99168c0b670fd907fe02b88259c15561c000773a2d180fd8862c023402d9c599c232c240c2e1d18f48b1605f7022bd17548927024a037fd0e00920a06b901ae80df4071808098476c2e0410010802853445c3a31e90ffc0cc602fb02ea91bfe87004380a1c091ae406ba06bb835e81b0e06de06e5036cc0e3006e0035e06d081dce9b4f0db4822bd1616058803f426ce4375e0a8f4527829481254052a07b3227b8097084d6064ba1020082208a64407a408513b48664424f019680cb80cca028702dfd19ce0f7742d2023580fd8846111e50c7a453f86e5437321b9e0639a6e9916ce065018b50401463d224ad16fe8836065d8234918a6325e080285a402df024ad106c234a0802896702082212cdc8431e9196e0c67084f0195064bc1ff836f60c7342d2016f80fd8892b454f049f9117404fc0695a34bd143e0cca066903ddd0cc80ceb046d853e4479c10010ffc0c47027f018b0125687ec45af02a7824fc8d2b434b233280ccc066403510203d08c02cae0802883302488249c111404940547a12e136bc863606339b59863d214010ca809ef42980c97863d22dfd18e68cbb03150c97863d214c00a140c9743150500829a231e90ffc0a2b028a03d991eee8a4f0547a14c0213c0c974315065482d41b2d86a7a1aa91994066a06958334cd94c35c8717c68e8200c14d115640856056b234ad1a5e8cca0669019d819d6148b215105f6175504014240a1201106c4ef20800880f4a7c9704844509c685c3a6b7c361888ab0a43a217c1adc86b846b9a1af1339e8d6f06b901ae81af40db606ed81c101b66070204d702ea909c0899f055f8bdb8d75030d9360004d446d5236ad338e8d6f06b901b601b6e09ae28eb040142b886bdd081004b2060ba1c191ade0d86114d04014d1d81005170e89a746d5235bc1adc0dfe0703810411754884e17b70b87470ba38691ade06ba06c3037f80dac0baa44d3a262c45342e1d0b941aca0d6a0135117760bbe061b238690d740e2a18e50b87436b236b90d740d77070d038ac186c85dc18e50cd20d210b874a43a217c1adc86b846b7835c81b540e17036a030d9131e0bbb09a504f802fe1aae8200a11501136089f0208226b80964138a0802847e44258229913b484c211cf1aaa4d1a9a178675a3348697c67d135000a8f445502e1d18f49a740d4da35bc1b540e1707138135117760bbe34eb0b8746b701bd035088dab436b236b91ae406ba06bb81bd81c340def07158124812541a41061b2177017740c77458d82cc85a9c100509a889a744b511d985c3a31e91ba686ea4cdda1ae81aee0bbb05df038a81c3618bf18e5040145c3a69a009a889a745dd825a834d48d6f070b9a3e8200a35b88ecc1005170e8daa46d5a1b591b5c8d6f06b901ae81aee0d6e06c3035f81c3406ce02448249c0924047e442581041114c896a061381071177430da184e04c204d3a36a91ade06d806dd813584ed412244534332898c417991a568cca0d590c7a432d1a2486690ceb861b21224184e04260208222990d708d721b0f08db0a11096603040688409a88daa46d5a1b591ade0d72035d01b601b6e0e1a061b2309c135c045409c50c764639231585a9c22ac290e8d6e46b9a35bc0d740db6070b836cc31d4138a3422948746b7235bc0dd00a52151f040145c3a67f11ade0daa03740385c09a889a74547a12c8206809be061b2309c0c20042605d52263d1bfe8d720da90a520547a374d337686ba025901b58339a269e08028b874ce38673c290e04d444d3a67811ade0d8606ff038dc339a8baa4204018400bd80987032f2127045341005170e8571036901c181c2e04b8460b81020186c8489061381840114c8baa46c3a35c86ffc2e1d0ae266ce08028b8746b7037f80820898b17550b8742b8836a91b5686d646b7835c80d740dfe070703868cd64481c200c1ba11ba68d6f035d035b80dac148709a910941ba70d6e435e235bc1af40706070b81c08182e0baa43080c368200214d11a9e8d52435523328199e066a0343034ac1a140cd3056922ac8101e8441026f226ed09dc26ae170c87fe05c9a17c51a9e8cca1ab5053444ef825584cf4100109048c0a03120466d17668b2b44130247846341698cc142a78cbc43f59153c0aaf32f10cca19cf053447ff01ec1145465520800885b21ab12ee170d0a4f151f0482429a210b832e00488446b148a8200214d1127c047a447b211b01176203e170e8c7a470b8389c18ec8c77432d0177061b42e1d1adc86bc46b7835e81c4e0702319b0b1a0b3d0d6f06ff117287ff0169824f249fa1ffc183b0f61185e0a690ffe0b3f07b0829a2277c133c84ce44ab012a89a8c2a3d2f40632e105e13821ffe19180c97017050b8485ba05af02d9c1f94076e43f22236c153c04610479a339d0ce88cca0333034c819bc0d37056f8221857b42e1d1bee8dfb46b7835dc1bfc0e1b05d5245c80c2018720dd08dd34375235bc0d740d7706ff038b81c540e1b2547044802371912885093bb8224011b82114113820842f6c5d545db0407c10010cc8066c0407a2ac88b8c1919101e8d6646678cce85c3a3ff83144888a0529063a031ea8d6f036c037f822e418c805d5263e50d740e2a309506dc06e98271931ce2a3e1b6c06e8070b8389c138c8a8f4c61214c80e0089ae435d0db3861b2309c4d741820c73414c84d7431e91ffc05a202d001dc51fac948442330186031a804814850a35b91ade06e8071382a3d196e31da170e86cc46cf235bc1af40dfe038b02ea90c6031da0e000e2a08b90c768308018c0186c8c76470d21ae8715431e922e40c76432d0c36863d2222814a404660c5884284090286cc46cd235bc1ae40e2e036818aa863d235b91ae68d6f035d0367c0e30092b45b50c9786db236dd1ade0d7206b703668c4343ff80b44189d0ee30d9e46bd0716863d2222814a414844c3b062051ade06cc0369036d81c3c0e270c428548d0c120618064ba31dd0e308c5a435d011981ae610a10903040144b7a20bc106c120618f48ffe036c037f81c5c1172064ba182430d80c7746299848863d2182017de186346b781b601c5c0c974629031dd0e288e2a46b901ae81b6e0e1a04e3230d909d426ba170e8db607138548d177c31de13bc0973099d053445c32291813be09530b43a611d26988d07422082bbc0cd41845034c02e4d0ab0412e12ae055010570c77462b016807eb44df029a44d34407c10011a9e86aa4665019a81a560cd30825a2ac8407c14c864bc3ff82cfc0771425085d5d16160589058b81f991f7e97610b4381e852ed8168e4695a1a5919940666033b01a701a9e06b2066f034dc1aae048245c322e1d1ffc048902470222814a404884bfd2428510ce0d6e46b9a1af11ade06ba06bd01b481b6c06e8070b836cc0e300702080985e7c138e89c644a9025bd135c899b45d582edc17268c36425e0274cb81c2e191ffc06620bf105ee90c180c2f0b0582e4d2bbe055803d42309c0c788c7a4447013a80b0489c645b9036d90c8c8d6f0326107a820021005170c8fff06ff237fd0e048d6f06b9035e80d7c0d9f06db01ba01b0e06bc0bba0203d110c083a0208222991194092b45af05f010c080af742a702a7c08388b9344a9025e84cdc3ff8138e89c644a9027482f46266e08008ffe0bd12385d0e188e1b46b7835c81aee0d6e036c038b81b6e06ea0bcf8271d138c895204d725dd0133689d20407a25dcb81c5e3c2f3e5dd60d74374e170c8b87431e231e90c080608030482ea9192e85e0065502e4d0c8c84ac054f831285d9c100108028b8645c3a3ffc1c5c871846b781ae81b3e0d730bba0203d110c083a02082232812568b5e0bbaa18100c100af745d522a7c0bc02e4e22e430da0802853447ff0104412ae041044cf21138b01c2e190cc88cd34665019a81a5606aa056ba2b59153e0558172706804683a33280cd40664034c168e8200a1244110e141c08fd17010ba622a2820268e2e438c235bc0d740d73085084880906452112e8217380acaa385d0e1c8d6f06bd035b80d9010a12e730dfe438125a711ade0d7a042f0362c0d78122325e1170d0b98a1c3924828d7a047b81b2097842e1d18f48ffe0b87822bd1b1686c646b7835c81c5c0db70b8f01e8526488b8745e7030b817548bb72a470400429a2291813be09530b43a1a010d028cca0333019901a1c080f422085c3826f454b50c085a4a214288fb06b7235cd1ade06ba070b8389c0e304a8e0aa02b5e1ee68a2f151f083a0b6f85a702dea90a146b7235cd1ade06ba070b81c60202656562de48d6f08b916e78200a362c1c2e08af4443854b50820860406b9a30dd0d7449b208028d6e07170104120260887030e24d6c457c2e191ffc060c024705a702d8216870b488582c0f4287a84445018500fcc91720b1582e4d1a9e8cca0695854901f7e84380457a362d0d908d6f06bd038b80e1c586a0904853445c322e1d1ffc06804665019b00cec068806a7812212d4c0baa45d582e4d12f416a903f3218500f5089de052d0223c4e7c1120157408de0845053447ff018480c2207a843f32277809740449052d09cf8200a37f90e048d6f06bd0362c0d78041048509173852d864688b90c3a829a22778937c1110457c10011ffc0b0b02c482c5c0fcc93661f7f053444ef8254c4cf412090a688d524b1716478717235bc6db410010a688b8647ff01238127e153803d0a222814a415c40adda57f42c320fbf4827058e02c8e164e0b0582e4d2cbc080f43322333919940ccf0673833bc202e849e046b847a829a2255c117e099e44cda29e814e404bc047b2339d0ce88cca0333034581a3604f613e505344340234192a748cca0669022fca6bc10010a688d4f46a921aa919940ccf03350339c19de0cd3080ba203d093c08bf11ed04004241214d1170c84020a9d0582c2c560b9346a92555d199e049e25d30b8747ff0178012f415df05d52266d0f50860804a90548d1b6c8db746b7835c81c5c070c080994f68200214d11ffc16024201054e82c1615450267227780f50861403f321618aadc14d1170e8ffe05d5812b01754899e4309027783d442e1d2b9215fc05d522eacaee455e0a8f410010a688ffe0af4233280cc806760407a405d117e14df424f0161811ec87e64675a185019a407a8468315df87ff01a001a5615df03d4218500fcc858602ac0ad6829a2277812ec133a0800853445c323ff82a9e8b9342c30353d0d5487e64665019a80c280680066981ea1101e89de04ab899e87ff017800c22154f42c307e6820023ff816160589058b81f991f7e955b0a6f95608200a2e1d1ffc159b4809a38b90e308e3246b781ae81aee0d8b06db035cc0e0006da0457a5240108c0fbf4208220bc2a4684e04304026b91754845102f001f990b0c155b2a9f15940a8f022bd0d908d7a0387045c830e410051ffc157808b9018711c2e870c46b7835c81adc06d80703838b81c6e06d006db852401f7e888e0423010410822082e0417824ad09c089ae44e914be8200210051ffc0dfe438021c091ade06ba06bd036d81b6606bc0a48021181f7e84104208820bc09c089ae422881f990b0c155b0aa7a203d0ab0066448450ad6829a24cb51a5695311a5f0d4f46a923328199e0ce70677811e908d4405e08008b864a6f8203d0cc88cd34665019a81a5606aa26c70b8647ff025e809740b9343d42353d0c280cca03f3234aca9241001296c14d20a6889df04a985489133c868046832332819a406760675948c829a23ff810fe088a03d0a291813be0953096b899e82c3132d852909c7829a2291813be095329a704004200a14d1170c8ffe06ff21c091ade0d7a06c581af0115e887f04450221c0f42841045230277c12a6083a02270534d0f50842c0407a199119a68cca033501a000d0c06aa02662137912ec0c0b17270400442b02168407c31e926760c27192f113c170f040142fe028dc28fc061c461d249b8115e8887020821098134e8daa46d7235bc1aee0dfe0717038ac8bcc14d1117e0550056ba34ad1a5e8cca0669019d819d61017424f08f68200214d1133c86804340a3419199406660669019900cec0d16068d833ac101e9017445f8127813e488ef446b04f68200214d11ffc14af03d0a277c12a6099e43402341919940cd20332019d819d65236170e8c7a43ff03ff809c089c744d7213a009d4065203040139008a20c9745d521f99195405e0031802f6d0b0c065e4557016d815ac8d2b466501a701abe425a16361662108c21da08028430043504108407a405d08d4049e08f5067443330d1b8200a217c086810420a381480470ba4e2c920c51f821424a821adc8d73435e235bc0d740d7a071381c600e044a8e1114138218f4946e45ad83ae80b84851c27f30c7a4a3084ffd21428d6e46b9a35bc0d740df7070b817050b8490b2271b0401445b022dc0ec2145b028e08ff89dc0c7a8200a4fe8286688b6045b811701234091b03b082058091807524517823fd0d988d9b46b781ae81b0c06e407170374c1bf40e1a02e0a170928740c7a450f22a3d196c0ca7192f0c7a465d82978192e88a643290161061bc100518f494040a0da14800a420f6b451782a3d0dd08dd34375235bc0d740d7706b70366c1b1e10a10457a1205090088320239041089ffa10e010bc10a146b721ae11ae68d6f06b901ae81b3e06e806fb8385c1b0e0ddb06f381bc80e3005c24859041c0278c427a18f48b5b07b921709145e4fe6271013bb42e1228bc09284fba140e4faa08028df746fd237ed1ade06ba06bb835b81b360d8f085093c088eb9225863d2329c0ca01402080293d8445b022dc1234091b03b08147011fe86cc46cda36791ade06ba06bd037f81c5c0e1a25490c7a49dda42851adc8d73435e235bc0d740d7a0374037dc1c2e0e27038c01c080b8290b202d713c5828e10bc828e04a8d18f4852002908a8f8240a1201115e883204258410824493a08437930b84eb08a683662366d1ade06ba0717037e81c34109c0b830b8742b8844f8555c2e1d0ae205c2437e235c80dd806f60597a2cb90bbc2aae0d74427a215c10b2217f138802e1212509c4c10050864043608210c7a46b7235cd0d788d6f035d035e81bee0e170381017050b84904e084f2197030e435bc1adc4286232e22be1bee8dfa46fda35bc0d740d7706b70366c1b1e10a109118447c47f4291813be095304cf21a010d028cca033301a101a1c09ab136f0b86434021a051994066606a7834dc17268a9f15ef0b8745e9098e856ba4cb40aa0203e15ae8a9f17270d72037d05bc821124d4c340412b05c9c40606a941b211af41c3a12ee0857055904cb508448d2b4665066c855b0b93820022e1912ee04bc21890cca0cc906804340a33280ccc0684068710c089a1880f8220082b8845858282412255c266c885b02200266d091092e20d010b87430e230e90c2445da209c15ba12ae0550042d8266d263220ae0ccc335e101e8550042d8ad7842b82ac856b410010b0c0aaf093f24b7c56b41ae8380418711874860903040325d0c202eaa12e60a57139f119c1a3d0d6f1bef082b44cf24ae466bc19d824441bf11bf48dfb46b901ae81aee06ec06ef0363c1c36114515bd0d6f1add0c7a47ff814800a420f9a03a021e49146c0a8f4374248dc6e9c25ec284445f096ec1ae870d4254c2664161030e425dc08e0108a080086804683a33280cd40664034c04b48407c28d8935c24580a384b4223688b934695a33286a7c333c19de1222170e8c7a42b8816f1191c065c218f0cca0ced0d074335069882a810d5895d04de85c3a31e91874861c4308830988bbc137925741a0610b609570231082b842b815682b5416a0959c35bc1be616f21614884e0229215810a640bd70cbd0b87463d245f01874861c430882ea9181e0bbb064ba13511c5c8d6f1b5506661a1d06660d03117c04d3a47ac8ee44279125445d21ffc0fff07f981d19115e924109062483809220d6f023f238b81b3c901306bd01c5822e40c3a48bc861c8884845c81874861c494b23639251286ba06cd84a0024044a380900920c46cf235bc1af40e2e038b11798457a488d09220d6e48ee84818200a362d1b1c8d6f035d035b81b3604104465048184258401854f01618155e15a21874916c0c39060817550a9e1fad04004695a1a611994066a03320341c101e8857025d04ce86c5a484491cc1c60809c490424b0120e091d01ff81ffc0fef03fc248311ade0e2e0809848e423ec88af46d7212441aee06ce08fd0b8743ff03ff824401013091903fbc0ff092390911a35b90d788d6f06bd036a80e04117c026a2269d1874861c45dd82f585d54385d0e1c91c646b7835e81adc06c824471232242f0d8b46c7235bc0d740dfe036b11f682d4048189100404c24448d6f06b70488d1b1c8d8f435d035dc1b360dfb02d401205124c170a243210061b160df721470401471721c611ade06ba06c5835cc115e884b209105a8024021b311ade0e2e08099210885e90138240246186cdc37f91ade0d8b036611c08381235e80d78413e1136104209048664466723328199e06a1067782cad0b6012220802857104d3a135118748c17425911d988be0269d2086135222de37ea1b168d8e46b781ae81adc0dfe036b01005170e89a7426a2262809880baa44b50410845d88f6842b0236823d4269d208e1352199e354a1ade1b32130c299e151e8cbb0b7904260821098a175508af46cda1ae86c741ff823a089e704f50f3383ff03ffc0e9084f40e790c3a430e218100c180af342c10adf870d21c390d740d7a06cd81b20223e11fa170c863c4665a334d0ccc066a035201aa80b388c3f1727052c235b040045c3215a115a48bdf042d8215c86242cf91a8e8d4a4665019a81a56069102b422b4909941422115e86c646b901b40495c17585c9c19704ed41a2119941a0215ee8568469ba199834b410051b168d8e46c7a35bc0d740d7703650366c1bf605c24493044e047f426b82704239c47f42b691bbc86ba06c7037e883fc17051bf48dfb435d035dc1b360d8f220b0b8745f502fc85d542e1d22c631ea192e8c0f17550c97465d0a8f844388af88ab8b8784bb842286650d47835d0d9b864f8177060bc2e1d18f48d8b46c7235bc0d740e2e07150147022ba0baa45e98184018e48c9f192f0b87463d21770181e0c72432d0c9785f7908882f5021382b0c1005170e861c456da17a8109c041042b0a435035c423e809242a3e139e90930d0d0d8b06eb8450c457c21382b741005170e8571020d0155917740bb618750ade42b722ee80bd42eaa1096239e08028b8747ff0153015360fab489181f39153c07d145a5017050df88dfb46b9035dc0dec0d8f0457a124487cc2d3c15b485c1487b8dde824888af87ff03efd0a380a9e07eb2169822168d6f037a02c6c08cc048146cd2366d1ae406ba037b0363821522cba0d98046609030dfe46b78362c0d9808af4248848185a5017051bee86fc46b7835c80de806f6058d8119816ce2cba1c5486ba1bf50c7a48752323821a6865a028e02fdc16a40ade463b2377d1aee38ae18f4851c05fb82d4815bc8c3a43772377d1ade0d770717038ac192e8c9f18ef0cca0d0d0dfe4380235bc0d740df7084f05c0842b880f86b90ddb85c3a15c4186e861c4827217681bfc8d6f06c581c18115e888a182f0c37430e2176860bc203d17268cd3433506aa84d589b6863d241ec855435bc7174122412540a8f429908a682090b2b827709ce84bd080f824123e3c0fe01222170e8c7a43010301861bc1c391af40494036408af86c581250457c12090ffc0f9307f3048885b385c28457a16a083f4100510bc086708210c7a438c106482e1230e90c388652032e0c97865d8a8f860f858284ab09b7835d06d686650688824121ef81f4e12221c5e8d72037d012702de41a71199434ae155e2bfe17ce2eaa19a6203e09048fff073f83a28244437f91ade0d8b0457a12502e142a7c0ab041e61ade0e2e192f048245c3241cc09108fdf03fa0b9385c323e381f2c2e4e170e906b42b0218440bd018720ae205700831831e90b808b0a4613016d064bc31e90b740c974295016d00b84847c0453892b824123e5c1fd41222090487de03e00488824121f081f94122209048f7b03e90488882508af85c3a17e00be82eaa0b0c2b4e0802889e044384108200a22bd084c08330821040145c3a35b81bfc10350208220cc12d408af45d521b2117ac0d7a0387061c821304018200a2e1d0988098a020822ea90d788d7a0e050d6f1b170401437421ba91ade0d7706b70363c115e844e022204108200212090ffc0f9307d903f98101e848846672333c677c12091ffc0f8b03f70488863d21ff81ffc100807f781fe11fe607c607ef032f80cc0325e18f487fe065f81984198e0ffb03e503f9c1fec325e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21888 25983 == neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21888 25983 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 52] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 3 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 22 0 3 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 3 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩, ⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨(m.bitC 1 1 0 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 5 1 2 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 2 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 10 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 21 1 5 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 25 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 54 1 4 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩, ⟨(m.bitC 58 1 1 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 157, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : assign p 78 = true := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b78 b96 b107 b124

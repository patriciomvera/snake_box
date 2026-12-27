import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109776551452888604806) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 95118293049477) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517546408279781031942)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233367) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 101715094446217)) (.fork (leaf 119309428007049) (.fork (leaf 123318403422882320981606548) (leaf 26)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 101717107859607) (.fork (leaf 135802102669463) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405532684431))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134705007239381) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631447) (leaf 135804116164759))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345474265)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15504007363) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100627510491568734376) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057856721)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025727869210456654004) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16846315755) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607261)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4358437) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4432411) (leaf 4465183)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4538783))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4407759))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4473337) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4555263) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffc9cd08a570296043c9631ace0644ad9122074a487fe27342295c0a5810f258c6b381912b64488256699eca47a323e80ffc0ffe07ff939009caa07250727839680e5c07320733a1cd91cdc0e062710938d116352e320ffc4e4027210213c901cce210dcd26e383114cacd271a23fe80e400752077d01f140fa807fa0583ce3e87ff138e03bd43ff89b601fe60ffc45cc22e8a3c6d0b1c4bba1fad07fe07ff83bed959a1ca20ffc0fff2703214b0193c48f447fd01c800ea40efa03e281f500fe207364c45221380ffc076566fa4752852b923d10ffc0fff270a336c0092809270dc701c941c9e0e5a03974da487ff03ffc0ff007f9038e03a6c0ef207c003e803f681ccec80e5a172249a6fb43ff81ffe4df203fc01fe40e380e9b03bc81f000fa00fda0733ac634901cb42e442b83ff81d8c84f802c4c7e2a56592ecc9b604dcb26e3a13d00a5248f44dc706e699bae07fe07ff81c941c9e0e5a039701cd00e6c8e6e070302b381cbecdd8072731bb63a9422fa6ccc1ff8959a188a47fd01c800ea40efa03e281f500ff41e5862f845cc83ff03ffc0faacacd1cbd07fe07ff936d80e4a0e4f0394039681cb6072e0399039980e680735039b239b81c0c4bef971907fe256683bec0f8c0ff626d0cdac83ff03ffc1ff6cacd1cdf07fe07ff936680e4a0e4f072d01cb80e64073647370381a5c641ff8117c4d99656683fec1df607d5061f4bc782d8a313d0ffc0fff03928393c0e500e5a072d81cb81cbc0732073301cd00e6a07364737039bc1c0c0c9e25f7a13d00a520a470293013f813ec09fa247a26e490e588e5742b106e690ac844de45db117718b9444970398b3405114c08cf045b022dc9aae9832464fa1959899086500657018a4192e06080284032d81a740d460693912e10c42889a4617816609bb416c59a8e8cd6466d333e90ca00655053b0129819de0690034b034fc0d3c44ce09338b778200a18a11ffe17ad0b90039593feccd1c45ab02d1c15f44d2b023e303a50d480df70637ab12d086c0bdb035ca1ae90d4c0d4e06e30363c93aa882e0989040143142359d1adc86a406a781b140dc206fe24eaa15d194e60c6f4417031e8262416c90c50c0902683011f11ace86b4435201a941b9e0d5706bf01b240e0005ae443f04a7818de85f6026821925174e12b2166c05ae437421a940d70b12e99de8b36021112b25168e4cf943524ac78a4f04008314237dc18de8638226b85c803fec8bdb1917b0df9b2741088999c840143142373d0dd086ea435201a941a9c0d5606b3835d80d840dd706fb837fc0d8c0dee023e216900918883b02090209c10fe84c50fcc07fd96c9c8bf705ed92768637c18a19942047c46b3a1ad10d6a8d6e435201a940d4c0d4f036281c001bb406fe265ba2d1c18de8638226b85c803fec8bdb6c9d05b2431423ffc0b5c8596094f031bd994a1ff66653839590bec0649461b816f917b4d93a2f5a97926c9d181845071135d192f28da1ffe048402d2016b90b2c129e261321a980dc006e506ed1323d0d484c7703952606169d88bd689af040142d8a16c90c508d5606bb037dc09188c6f440b021fd0c8205f60be4a309c186e4c0402df25e7016fc0b7764a6848200a7530020d8a040142d8a16c90c5084121b2730d4c0bd005f802df2172898ba853505bba1a410ca00cd60bd6930f098a68c6f443701bf1091886a51aef040042d8a5e7027a40b774547a1828126e0a760bce8b8782d8a14d42fcc0b77434821a450d24865003290329c19ac0d3a033c0347c0d4204b24258aa278146e4c3e430b44a487ff0168498c416c51ffc0641061b8192530ba87004381214e00d4a0d4f226701bf01af60b7765cea1a452f38886e032904c611a3e1686080285b1431421ab00d780d8e06fd01c0409188c6f441d8190410fe84c502fb07e600c929ff646138d9390bd04c0425ff233ed0d0093d24328032b816cc094e029d1134919b60508928b0535054385f98929a4945451d84b282d8a5e70151e8a76029d129e027a894f44a6f82ddd0ca00a3b0305019d41a7529da1ffe0c3e25d781cc597b848dc4879226b813de4bdb02110e69c08028fff02150397d176c203762a61e4c87ffcbd987ff92f5137348ace072fa2c389774795a1ffe48dc48792135413de0e5647ff810a81cbe8b0e05db11fbc08b81cb20ffc4acd07fd01c800ea40efa03e281f500fe207f225d783f59109d2ee213de0bb691f707fe03b2b173109f005888f7b07fe07ff83a99959a1c9a0ffc4b98656683fe80e400752077d01f140fa807f1042701d958b9884f804d791f8991e885893115062842d2022d80b5cc7af091907fe07ff81c941c9e0e5a039701cc80e68073647370381897080fff072731e7509f004d823f1323d10b131efe117c0429031423ffc0e5289ef25b69237195c08a4e031a12b69166c4b721b4fa373d0d480d67959f06b146b321a900d4c104a335d0fff02b106e690ac80ace072faa96895c284d102920293809aa09ae05fb039590e54cb4e447d02cd811ae84220f528697008eaca7b07ff927d00e5897ad466b21942255c18a11ffe4b3c42d202d1c08f88d6746b721a901a9e06b1037f127d018de84220396218e089ae5eb6080285b2431423ffc95e08641031a12b949616047c4242022d8938486b14359235990d4806a50353035581aec0d9606e38375c1bfe18b946cd81ba409188c27061d030dc0b5c887f4396213700b7c8596021091fbd128e0b7e24e982bfd931204b242b812534138e395e0b648fff06b3a1ad10d6a86a4035281a980d620d9a03800365c1bb4064964fa01088184e0c370396213700b7c97ad45bf125341cae8610022809c7831432b9418de859a02d72373d0dd286a403530359c1acd2b3e1beec090435201ac656752b1a48fc18a191b88a4e256d216688bd631be0b608dcf437421ba50d4806a503530359c0d700d661917811f1116d270a09b2056991e9313a13d0c8f482d7329e8374435bd917c3ffc54b409ef058701cc594e28b36022712a200844040143142104808284aab046b21ac50d648d66435201a940d4c0df7035c01ba4120ec7480b5d0fff022e01cb1952205ae46e7a1ba10d4806a5035c01b880df00907562582b9d0aec8a17050f07fd915f60e574309303a12e408b7e05ef17ca831422d1c93aa86e1437121a900d4a0df7036ab0e88200a291894f608d65917a10500d7086b9435281a980dd00dc624ea85ae835921a940d70c8be080095360b6309664258a1482256c1005082b2756946a8a4625358108893e6845c94c306284358a35990d4806a606b3837dc0dd2047c42d247b08200a313d0c508fff02450233808f88d67435aa1ad91adc86a40353035381a9e06c506cd01b841b9e0d97036201bf808240827020a01370138c49d5072ba16b90b2c059a0637a19040a300e5644b78d0040982289e0633a7fd90a10060826410401431423ffc924c0a5b42831274408f88d67435a21ad50d6c8d6e435201a940d4c0d4e06a781ac40d8a0d9a036901b841b9e06f406ab835f80d92070006cb837680d8806fe0211127d00e5884dc24f9217e817ee49f3445b8233810fc131a02090209c082804d024ea8395912de05ae4bd6a26180b2c0c7f066b27fd918de8a1f4328069700c8244ab933b045c044f88d684e70137008028628421112709119c041204138105093aa05ae42cb031fc18de864124ed07fd9143e981864cea33590ca00c9f895705b264eb8d8482fe417e00bed024616ac0afa15cf05ae42b88aff87ff81210116c05a424be927090d628d66435201a981bee06e902d72667893821cb27162235a080286284358a1ac91acc86a4035281a981aac0d7606cb0371c1bae0df706ff8366c1b4c06e9037b06798091884dc0637a16b90c82059624ce8287d9340864602fb01609084221fe0b6485fc5b0898b98627a285808a01ff644d39262430308cd6466ba19400ca40d3f03388351c513c0c6745eb0a1e9722e860680ff0c4f4c19210900a8a0c9f46532a24c0ca00ca7068301a846f6e2aba0bf4040142d8a16c90c508fff02110e2c411ac86b14359235990d4806a50353036580db00dbf06e38375c1bee0dff06cd81ba433cc0c6f440b0209c0b5c98b94c9f01904186e0596061381cb109b805be45bf01714241004e4072bb2534928a853a054385e705bbc335919b48650032a834fc89a4869e144f12608259212c5147e0520051b924e80c428d3a432801984926c4112189e84de030404dd4275433bc89a484ea4304026ec0c428d3b434f219480caa066506a3833fc11fe863c42a910228200a1b510dac86a403530359c1acd160e16342a5a04f786eb81ffe2a5a247d81cc508441ffb4bb907ed919f68cff4340219400caa0cae0348034fc0d3c0cdb144f06668188e99af031221cb11cacc001022e014541cae8450050b05e1446b514462ab41ff81ffc0fff07fb23fb90ad21cd60ffc0ffe07ff923710bc2071e074f83bdc1f0c0fa607ef03fd91fdc8735464f0125091c00f1a6244021383b24215c10ac076464398fba87ff03ffc91708a5a21f4923280ff2074e03bd01f040fa20fdb0733b20396992986f448f812463dc41ff81ffe04940493913850e4a0e4f072d01cb80e6407364737038188f3a8856072fa162409f11eba908848104200a1038080287fe07ff03ffc911e8410042d811e811ec0e07438281c240e220714071b838e91c7c072143920ca5d193c0d5a46af2357d0d480d4e06a78375c1bee06ea06f78430084708b170717321cc10ae383a0ffc0fff242a9218590fa07250727839680e5c0732039a01cd91c0c0856072fa10a41ffe48731c9d07fe2436a39180ea80efe07c783eb81fce0ff724390ffb845f47e3842703b3990dc8a868fc7042c1f7d4600442b11ff40fb4071603b903dd81d1c07de03e50215c908a3afa1ffc0fff03fc01c701d36077903e001f401fb40e67442b9211476343ff81ffe279d43ff03ffc193c0ffa039001d481df407c503ea01fc40e6c885703b2a13e23dec3ffc160e4810640b320f9109e1ca20ffc483a07fd81f56300410050b648fff064f120a50a600531038a81d180f740f9f03ec03979905647be1f2d085702c4875e87ff8213c0e4a07260727839681cb6072e073301cd01cdc0e6f0703021581cbe85890727213f8187d17661ffc0fff0733a215c1d8c8589685d20cc240691d2e26d43ffc900a8c9e24043200872f43ffc8bb648000e5307fe07fd81f562e841005081c47fd22ed810a0787c2a188ff08edf04279176c3c251fd10ee2084f22ed8786a3f8239d8109e45db0e7920cc8fdb462c0c191e71a3f52213c8bb61c2a109e45db03c603b3c0f14084e22e8a13e236651f7d10ac47511f7547bd4200a1ff81ffc0fff02080104408600431023d023d81c0e8e3a4390b0fa44f420c9e0221235691abc8d5f4352035381a9e0dd706fb81ba81bde10c0211c22c5c8e9438ba159c397e177f0c161ffc0fff23db22a188f669e7608f897d91bb50fff04278215872fc1ff81ffe47ae8db305ae428c91f787ff832788e94072603940396c1cbc0e66039a039bc8c22073163ceb1e6d0a5446ed0dcd46e887ff91220394c3ffc12b604d823ab212340a4a0a4f1d31a359d0d6886b546b721a900d4a06a606a781b001b3406e1037881bd01b3e0de706cb837680dfc10c00211016288ef61b9a08c1073087ff82abc158c46ef534d09ee10d208692544321940194e08a6065d8331808ccc6ee02248d3740e588e5763af017f917f6b4210a6087a3831b233d844b389e68200a16c90b58041412faa15d912ac06100b7d46e842b106e690ac91d1e89106e4a0ffc0ffe07ff83fd91fdcc74a0e6b0ffe8db9049402b4c6e8850f13ad87ff918440e628422020023ffc4d3446ef53dc217600d20869143492a2190ca00652065382298196c0cbb0667019c019f606850663033780d4228552377011990e5884491bd10395d8e02040a4200a20bc113688fa041391c4408f88d67435aa1a900d4c06c006cd01b501bb425f544e32276c52dc14580b480a5b436a21b550d4806a506cb01b601b7e0dc706fb837fc327c8d9b060fb3d882002313d0a0c0a16141927fd914ec0418049d0226d151c84320c1ea2f580a9c0c67455b219142ad4c1dd649ca28046bc3ffc09f804fa072bb17a439643ffc8dc687344427912203c651b5d1ffc0fff236da32781cce884f22440f1783ff03ffc0e6c884f8b9907fe07ff03ffc8d980ffb03ea83fd81fde873662e6226be30043ff88d1c4488078b01e141cf40e16078d03c3821e40f17478f01da00f1c0589061f118440f12c6b802112d5da353a530d193e8ca6432b318b00ca00ca706570c0cd1a7406a106938a2784f700c47600086249960016286d3ec60206e7a1ba50d4806a6036891a4d139c3033634aa17544f70b2cf1a198a551400d0d1c5926c99e13fc8f0744dd0a2d836d2c99e1ffc04d8061f016248c4a84fc027d119f50e2a0f9f03e8a3ebc0fb007b047a7318448bd2c43a0b628c4f47ff118b88cd28bfe05ff818000c040755077f81fd00ff807f847b72a1248cd48847143ca7a59436b2778200a3ff81ffe464c440f8104011ec0e07471d238fc0e48081e194ba387d1ab48d5f631601a901a9e14c3036c036fc1b8e0dd706f3037dc1bde32c01690c63e87ff91925109e399a0800c63c43be01e001db6876c63160530c6580463e5a6e27b8820030d1c20543ffc8c72884f1cdf0ffe07ff8213c0e4c0e67439a8395d0e58c5e923160530d9c9c3ffc109e396e193e86564328032b81a740d2713dc195687ff1187111ee077003dd01f050f8807c90211303687ff03ffc109e07260394039781ccc0e67439a839b81cdf17660800c5fb13dc118108c1414c31873840a864fa32990ca00ca7069d01a850ad4cb015ac8530e0de8c4e51bdd07fe07ff83bec0e6c884f8ba1069043492349d0ca00ca70657032ec198c0656142a8530dc03c1ff809f804fa07adb17a43db437dd239ada7e0b121b6953dc21a410d248d2743280329c195c0cbb0663019582986a17289344d72891045c98a7d0fff0211010a410ac0e4e472fa13e00b12b5768a7c1d620ffc0f1b62e61171e29f41ff889103c6e0b0867921ffe13580200a205c3cb80fff105091701109c396e0ffc0fff042701c940e4c0e4f072d01cb80e640734039b239b81c0c44de5d9da2a180baa455e42c7116718a9845450200b150974108dcf437421ba90d4806a506a70359c1bae0df7035c01bca2c3c10051ffe07304563115e48a84ba0846e7a1ba10dd286ea435201a940d4c0d4e06b38375c1bee06b80379035981bdc09ef22c08cf5008f888b63c9905b2423b02cd8645e8a1e12f9016f90b8cb11e8ad2ba0846e7a1a9013de040146b38e8210dd086a5035c0b12c67a8047c42d2022d8f28c27bc375c369f46e7a1ba10d4806a506b381ae008442c4b74210fff0398a2c388a8489ef2288915140e609fb6464fa32990cac86500653832b81a7406a10693a15a8358a35990d4806a606b3837dc0dd2d8be206486ea4cdfabe087ff81ca9134e09ef440d07fe07ff83ab80eca8762075d01d781d9c0ebb03b301d700e700ec703b0838380e720e4e43830327889bc856905430eced0baa04222287827bc89c48aee2277216280ec085342286914440a9485484563014e01d7e8b4614e28af80575c86a4386505b1624a0c4f8583900ddaf0cff0189f80ebf4a7aa5e7019f68cff4340219400caa0cae069f81a78513c0c4743122182577bc2d18538a2be0043d82d790eb4859604d3045382ebe937242a4233590c1270520b628c4f601b90db80ec08ebf429a02b188928152a0d480d4e037536299b05075987ff8249c0928393a1ffe1379075f210a072743ff81ffe17891ccf0cd643280327c89a4853589530c4f4348034fc8994319e0b628b66029a84f48547c16c5239c4cc6189e8c9f4328a32990cac865003290329c195c0d3a033c01a841a4e0c67544f014489ed4313d30648c9f465321940194e0675069d01a8418cea89e8945062144e784e0820025fa02054100119b68cae034005e50547c188509bc13aa0c1005080310a138509c48c2f04e78257894a460c9193e9a28326b13ab458702cb8c9b433ed19fe8650032a81a401a7e069e144f088050c4891a1030498e582d9218a10ffc0ffe07ff822f813dc43e54246829680a4a0a4f052b90fa4884207f607f703fbd0ff007f9038e03a6c0e9c077903bd01f000f8207d003e883f681fb60e67448f8124408f88d67435a21ad50d6c8d6e435201a940d4c0d4e06a781b140de80d7e03648367c0e000dda036201bf8884434c942ea840941f6e842502c4901f4306a87e26220b110c18de8bdb19168bfa82fa82d3c9f1c16c51ffc096e03cb30b38134e24b91f0187ef00f42a0060c28a11950f689ea5041785d7d114c2bb3466b233690a6a0650032a81a400d3c221a45bba309c0b94095767530ffe86b107fe07ff8125009200492039281c981c9e0728072d0396c0e5c0e5e0399039980e680735039b239b81cde0e06023e2359d0d6886b546b721a900d4a06a606a78373c0de8070006ed01bf887f48ace0dcd30d5072fc18a11ffe3b3b5fe0817541cbe84252183101f40e62873042c502d1816b4859a0637a17d49f1c3ff81ffe0e07424a0e3a8200a1ff81ffc0fff21e1a10400822085b023d023d81c0e8705038481c440e280e37071d238f81c7e0721472381c904f42313a194ba327876768d5a42ea81a901bae3fc10717210961a5c100111ae87fe07ff03ffc86d68405020302038085c085f04730239c1c0c8704038401c401c4e0e36038e238ec0e3c0720439103918080404d9064f015a475ca85d5021110df1160e439e058b8ea7c38b412e07c2a05b143ff02bb8162e058a038b21c650a68437042d8a1ff8155e0b4614e28ae3c52f42be00386a2d790b2c137246078182416ee95f3466ba19481a0e0d2f05eb855686c7a353835d50de808501c5a150c05891d4fa12e086e840370e3305b143ff014d086dc0e2f45633ab785a30a71457c02d7e0ffc0ffe07ff90d180fec0fee07f7a1fe00ff20e9b03bc81f000fa007d107ed03f6c1cceb18d21a9215a00acc0fb743f12109603ec2f68bd843ff8869e84252ec10ffe0bb022a18176c0589061f0cb007f80882f60e9062843ff03ffc86108b1e059302c9c0b28059503a603bb80ef00f7e03e703e7c1fbe07f003f921fd00fea0e66464f015a4311a8dcf437421a900d4a0dbb06e38375c0dc443234212810a07db50c3008500fb642d921624739c0bb6203e90c1883ec07e147e7a3d59617607a04f4f0119908ca84490453015d115fe86103011430a058b8fb685db10c1985e41005081d0bfe0b110b32152c8db646dba1a900d4c06e96c53062843ff03ffc847289ff0503814100a0a0742074383b780ee007b907bf83e1c0f8807c643e401f2411de0478072dac588193c0569216a22c1c85b084251a4ca3ddd193e8ca6432b22c6c0ca00ca706570d8f83df42c5c1eeec2cd02c507bea16501ef908500f77421282c3e166c2fba13542ed8739c41f67059426745ef10b19084b0abe856285d5215981e99856e042807bba162480fa303647bd213e417dc0f5f4f38879c884a227ec1bae99ed277541f642c4c2afa15722ed808503dde08500f7761518162480fa41f6181b23de90f4c8bee027cc269a13583d7d850e079c45f7017d01ef4c29603d32d07d13f60df64bc193ba82d927e600f22c28c02df2375d0d4806c50200a10d0bf542f680bfc86f5435281b1a11d426983d4a17ad42888251c50aa0cd6433621940194e0c9f0333019b80ce40ce70677834780cf404c8425ab09c1141c049a816b07a6426d027ec831c8c272fd909f73f69087b133f0f5f4cfd879c8577010a01eee842521222175484ae0589203e907d8606cb9ce03d3213e41ebeaef55ac3109445db8375d0dd886a40352835680da80dcf06ab835f80d9213ba45afa27dc168c176702560de69e6242fed0de88dee4352035381ace06ea05afa2d1880fa7c420942130a419908da0bfcb76717f7040143ff03ffc83b888860447039dc1d0c0745074d01d400ea20ea643aa81d580e4c8c9e02b481364767685d520f190841084a34994747a327d194c86565fe0a1940194e0cae20fe034e80d420d2720e68e9682d9307a81d2cade020fe040941d1ec07d03a4a2d1816be8dcf437521a901a9c0df71faca37b80b7805c641bd0dd746ed21a900d4c0dcf06fd2d3a82002e7386f6c046554282ff010ca00836066b012c9096285207f0f05881ce7107901cfeb7b6044b846684dd382c85838de240b140e965bc502c5c79ca3a3e0ffc0fff205201c941c9e0e5a039701cc80e680735039b239b81cde0c9e021141cc82c434ed87ff905cd0baa417620ba23ffc159c3ae55e1b013440a480a4e029481354135c0e564395218a11ffe329c42ec81a410d22869246932349d0ca00652065381954195c0cbb066b019e40d340d3a033c033180d420674032b0a154513c412a0398ada7d1b9e86e8435201a941b2c0d9e06fb837fc1b3606ee20bc0395d09b4418c4310104e90a22094709d505b243142119508cc88a60224905f80c448c271a4fa307c0c200c6f48e7c0e883030183567b08bd6028501265c5ec313d141d03ba1ffe0b17152d0e5f87ff904201caec12920b4a2c1c0b140b170398af39472fc3ffc82c88ace0dcd301f472fc3ffc786c4157072fb01f40b1240e5426a826b81cac872a4d2e0c6acc28c18a11ffe0a8608128ff0509a205240527014a409aa09ae072b21ca93d3c1a5c0f518a154825407315b4fa373d0dd086a40352837dc1bfe0d9b0377104b00e58c1360637a307da21416c9168e0c3a0324a17e417cc05be453701840094417262f5ab7f53ce30588700f410d208b23ffc6f40058616b201cb166e804f91a8fa1344134e09a61fe0a1ca91cac8dd7450b01454cf743ffc1cbe85851e612134409aa09ae072b2d07439543ffc0ac40ace0dcd301f872fc3ffc81d80e5f45670313d1ffe0b171e1b0ff0509a204d504d7039590e548a0e0b902697019ac866c4f5181940194e2855069f819e8513c38cb4bb1052285431039080fb03961adeb12e0c508df706ff98548dcd3cc582002313d1ffc0fff026881354135c0e5643952d0043d3c0a0e0b902126834b80cd6466ba19b13d46065003290329c50aa0caf0333019b80ce40d1e0338819e8816a37a742250411150a0840a5c1901614117e04a40437820e90a4489964244229d8190c168208008c4f47ff01444128e19fb42912ed3d0b0a08bf204ba10296738886f0bf4019080b4012220ffc407b4c4526e3837348569021283fe80ea40efa03e281f500ff501f6117e339f42530235d0894408908eb096f130d0df7437f21a901a9e0dcf06b7080e82d7419850cc486500329033580cf004b24258a28dc137613a6093213920b0ade3a176c05893d8f07fe2021a14a00a581013464f037dd1bf686fe47fd03fec0ea40efa03e281f500fe207fa07fb01a901a9c0d4f06ad035bc0d8a0dcf0362035b880ac8b0705ab82c5c0ffc0fbb421282ed8635c322f08f907fe021403eed084a0bb602c48c6b8739c047c4f6381f91168c32a205ada1e61166c1fbc10050e0b07eb4fdc48006400245838fea80ffc042807dda3ee809b23ffe5ae42f0d86d3eade01f0a8373d0dd086e9437521a900d4a06a606a70359c0db00dbf06e3837dc1bfe06b8037901bc01abc0dee20070f311080285b24314211040828082602bb217140bc0aaf7134427a3918f42c4b0637a4128c03c18a1166c059a023e231bd20943cd10beb84f8d382286466b6704280ee504227ffb05b14627a5e21bd4c1365fe9c1ff87f9a85d51ffc21365fc441ff87fa228791fc4216c90c50bfd346030301c1f1e0fae07f383fdc1f7cb29c5ce701a410d248d27544321940194e0cae0453032d819760cc6032b01199700e04491a6e810010814889b422b023e9fcdceced08503eea0ffc0e9f03a921d51d9dcfe2509b23fc942140e8e9fe3a10a03e54a1d87f5c042807bb01f680fb8ff02204aecee0800840a464fa19450cac86500329032b81a74066a0693816c532ac11f65fc121730095489a6557b36a0021403dd80fb8fea608503efa08500fbe07dd0dac9700a2ef503d8afe796f6c0466444bbf9d9c1601f650b14f1960b6486284302018141ede8f5e458b8f26009f2047c46b3a1ad10d4806a506cd0367c138e8a4609e307fe02140fbb9bdb0a14108cc865004df11a68200216c508148c9f4328ab59023ecac0c43280194816cc0cd6069d01a700c3284b142e1137b83ff02a18084a3f57426b0135009b20ffa07fd81d481df407c503ea01fc40ff40ff603cc23d190b120bb60f4f069703d4635805fdf05b24999180f8200216c50ffc3eed420481254092c092e039d01db80eec0ef6077b83be90efc0efe0403816e0767685d50258a335919b48cdb432801954195c065a0330819c80cf80698069f832fc0d3c0680142a8162411ae862843ff03ffc08cc84654224822987e18be280f50022bc1dcc8475421d03b6911f4044a076ba880565e8909248460285809f20c27031c017c47e1e0a5b436a21a901bee0dff34a70510028a8265c3b54a2784402b2f443122309c0c0c3ef3429c029f9158c054a4533814d00ee8858a16f00da7d0aec8dcf459b016680d480dbf06e384128c2ecec510a908ac6029a03b997ce01dd2080085b15e16afaf10a5c0a5e03a201ee01f3607d207d301f581f5c040402da82dbc762085d502c48152119f6867e467fa1a010ca00652032a832b80cc20669069f8333c197e069e066d8a15408cc84655971a12e0513c220143122faf409628966427402698255426f849dc16c5189ebead45ff02ffc0c000c5e062f818c01d4e07fc1d9da17540b123e1564ef05b14627af8f50bc205e205e3818c40c640e9e07fb82d9c0b6c0c56062d0eced0baa0aee1f0a816247cf4be8c1f3ba53d45c228fc6599a232fd168c29c5032a8a5e819b4175f0f450cfb433f233fd0ca00652032a8327c0cc20d37069b032fc0d3c1830142a8a0e80c32380703068c4682002f9b04d42054842a4a14d0158c07e947e32ccd10b140b4614e28af81b4fc10017c7c3e4c455782b18506498641b98012e00fd2858a1b4fa373d0dd086a403528359c0d70040a464fa32990ca00ca70667033580d340cc6142a811997688093b0306ad9987e3229f966688b4614e2833e957c0065205afa19440cc4058a142a8e01c3f4c618c65dc100111aebe1444438111008e20472074f81d50100c3b3b42ea8f8890b0a0464465da19810ca00cae069f834f9f13c2b1914a442305e9aa89e053b8ce94312416c50b122949423222abc1976866057a6a1940195c067c069f834f9101c1631e1c42ed811ae8c4f5e81211d00a020502050303e181f1e08db046f818b00c5c05891ed22f759f014269d049410011ffc040a464fa1945194c8656432801948194e0cae032c032ec19f60d06068d834e81a3e0cc603410349c78320a9702d10f7950a6805350891229dc81ac16c51ffc0fff02a42854814ee0866081daf76516fe060902cc855686232189115deb28a115c053c1eda214d00a6a3dbd1ee1a1940196c0cbb066b034e8222a84644290828fc1136862444df096687ff0343c0d180d1e02b5016882bcc2b18319614f5481aa33ed185c0650068781a30c12c16c522f6919f08cc033ed19fe8650032a832fc222a8521051f818910964896642e137be820023ff87a64858c02c503ded0a683d89456309a683270840a4cf9033ed19fe8680453b019400caa0cae0844819c81a3c0cbf066d8f5740b42f47e0f788b461ea52f5490ca0067206778343c1a6e0ad61eab8f5741e6e8bee0d4c82d790b2c3d7342530def9129e06097abf3d6502a4219f90d00865206570333c1a2c0cdb0dc50e9d1096484b143049838820026941106e0a7a0304813a426cc0619188d040044d30453809480548420d098f8437021ec1e6e89a60252098f82002335819f60d3a1654a1521182c041c7043040042d8a1029193e865143280194819ac0cfb069d0f4e919f40548444b829f91734e0860b628cfb13612b1c90a908b970348a694453f43ff87a2a07bc456309a68327099f2067da33fd0d008650032a832b80d080d1e065f8336c0b4219af02002102914ec19a202d8a5ef90ab8894f05cb09e382594f344168c0b5f5db52373d0dd086ea443d81a900d4a0d4e079ba359c0d8406c606af02698654424b00f2108d74627af3ad163e059002c8816481fbc0fe70237011c018b63b3b42c48a69d09703cee03f02c6bc15dcf3b6158c6e160fc08b4653d13cd245838f3896580058a03f62c39c0a682c7558d305b243142c6b8798485e505e7841950de886f5435201a941ace06c6023e2c2610a1a612e15dcf3320b4c0b5f4375235381abcf30e790e89ce1e632f10d161e1ec778cf3cc102c4bcc28e0604019afd04018f63b2678200a16c90c508c0606038181079228b0f03f62f260794605b045afa2cd8168c047c46b3a1ad10d4806a5037a01ac00db206e41004af295107e0421506d11f4022f28368200a373d0dd086a403528359c0dc4047c459b02b99082c15d20b480b5f46e7a1a901b8e058042449c118f63867ec0fcc87a445a3021ec16bebb6a46e7a1a90da1c16c90c5085890f638f19c64ce8c070302018d41ede87e645a302d7d1b9e86e8437521a900d4a0d4e06b381b081b8e06c60379035781bdc0580457f222e876d4b2a2055d9edd9e21ac39d6b0cda7d1b9e86e8437521a900d4a0d4e06b3835d80db00dc706eb837980d700dee1e24a16c908ec05a4045d014582680843c043d05ed9173c18d9089805be823e22cd808a40867134321498483c41950fd486f446f721a901a9c0d670375016c116be8b3625333b3b484a2375d1bb486a403530373c0d6a0dfa05afa96cc94cc1ff81ff40ffb03a901f140fa807f103fd03fd8780e3c0142ea81624080087fe1e020c6b80814bc1803f222b18bb941ff8168c3b6a45afa21ec1b9e86e8437523d190d4806a506a7069701ace06c2036303579db042c1c176c3c0244178c8a18c44cb01dc6ceeb90b120bb602002c6b877b684ae1dc52194019760cce067d8341840b48ac61df7a10705c26ee32080088d742d8a1029194c86564653832b8198c068206938a154152e046542332ee3508aa339f10418ee48810c100177a6882f041b01070510c288816c431888200216c50ffc040a464fa1945194c8654432801948194e0655065d833580cd40d1a066301a2412cca85504d30119508cc8f465dc6a7a80115e33a61a0b812a90ad407e442e602e6810f6057842cf3b6a9dafa162477148650065d8333819ac0d0605db0100111ae85b142592269c147e04665dc601029194c8ca7066301a08771a9ea01a0b811d5673e0a97047f023ec1276853502e00556963aad618417844558c441ff8193e066103480a1545a0c31ae1db4aede01facb69f4374a1a981bec3b3d03db27ef058a41e620ffc05341da88e01d335e0cbf47a32195419fe054a456301f9110f60b460fe70b5f83ff0cb0076c80fd6587393d482b606145105e3077622b32a20f310bb602c48e73809628cd6466d219400caa0c9f0330832fc08caafef44539851866b2a159c074100109628cd6466d219400caa0c9f0330832fc50aa1828118d044919cfa121008f88b360286810d4483c27dc186c189a080085b147ff8ec4075ca8495024b0383c0e120e770727a12500850077244f78eca90b12ec62763291900757210946b280ee6456302ed865e884b15b4e8336d195c3731034001dd10a68152a762e084e1d5d08be02128d651d89412c5230e152665e8b69d6d6d040042d8a3ffc0a5c0a5e052f838980e28074403dc03e6c0e5c8494021401f2913de0bb61d732162411ae88be02128d6500a908f97467da19f919fe8ac60328019480caa066103420341c197e2855117d0119908ea88fb047f0aa784270ebb82002235d1ffe3a9e42028216c085c085f04730239c1c0c8704071d81c8809280428038b2eb2413de220742c482ed8753ea8991a150da7416bebaa76d6b0b0704f7821380e0c842502d8a1ff8176c3a9f425c0a26468543aa70717a2b180b140719429a0152919f6867e467fa19400ca40655069f8341c1a5e069e144f015512342062445bf8bd794f921bd10dea86a4035281b08653286c664fb31ac1c2f05b14627a3ffc74e48bff03000180418bc0c5f03180391c1d4e0755073721250085007de5d4222c1c50f209ef1d4382c683b3422f8084a058c64ef3a73445f027b8084a0589143c8d65064eeb67f03f2a16c1158c05960dc38e9d06d3e3f5e0a682b6e109c1d9a1ffe3836039281c981cb40732039a0381c13de0fff1d0301ca96854369d1d30a1240092411f2749a8b07058b83ffc1cbe858a0398a14d074a488be02128e94454b4336d5873ac75858d0e4e99480dc885a0c117064cf0fff02d822d7d0b2c3a2c07272e911747c05891cbf3a3e07ff8397d084a336d47ffba2e8200a16c90b480b4718de241710d4806a606db01bd01bb405fe45ed016f914fe0414152d0ac61bccb9d387ff822f874143a22421502cd81cbeb3d4152d01089d0843ffc0e62842a072fa14d01ffe2a5a1d0781088742084760d0c84dc920642686060781cc13d581cb23d1611f21ffe09f604fd01cb12756395e1ffe137747ff82c39ce9c3ffc097009a71ce3a123473a28b0709e18e7641c9cb9d24200a3ffc08540e5f552d0da7d5bc00dcf437421ba90d4806a506a70359c0d7006f206f7017f90bd01e8e1cb80108873b439e0046b215d9116c80ea1ffe045002270395d08f8848469d904140803285542310118008c235d2194e25a79b4f87319cd4073187ff8e7017122a85546632329c194c06921a4c8ca71c02c3ffc72ec07315cd5a2c1c737a0b1707ff8397d72f4e66e1ffe09270248012481c9c847c46b3a1ad51adc86a403530353c0de80dda037f0460869300b171cbf38e802110e695cd0c3ffc08540b0e1cbf0fff0587016207122397e1ffe399a072723ffc08540e5f552d38459c070e5f465288a861cca2cb3da6a416c116be8fff02d202d1c6378a5af082e21a9008f886a606cd01bc40de8048104830365c0bfc9e8e0bd70cf601caeb29c2e41069254432329db2fc3ffc1cbeb2944834983282b60e2c1160e38e809e181089cb54149867a88b3602270241d082a15da1ffe3932072fa16241ffe0e4e5ca40da7d1ffe0dcf437421ba90d4806a506a7036581bae0df706cd81bc81bdc05fe45fda17a02f5c1e8e0a608395971960e5742280139111ac845c09b90c4f47ff8149867a889f604fd0a968166c072c472ba60610b6093a8466b2cb3c0c8206500398234fc3f308c6745eb38cb9c8e017f917f685e80200a3ffc722485261b4fa373d0dd086a40352836581bae0df706cd81bc8298217ae0f470e33872b41bd11bdc86a406a701ba99c1cd34d0980865002190198482243ffc6f42369f46e7a1ba10dd48dd6435201a941a9c0d4f06ab0359c1aec0d9606cf0375c1bcc0df706ff8366c0de40dee06d7817f917f685e80f4705eb829820e564c6c8e32c1caeb8b119ec21391148c0a17026e211f11174648208028fff0527812400924047c46b3a1ad51adc86a403530353c1b3406f1037a0365c1bb406fe02ff22fed298205e80f4703959084417ae1c658395d104ccf6209340a0e1c5e8ca7012ccb4ec466b219b1144c06500653834fc0cf4289e0a450690434921940194e0cd60338019e40d42095f44bdaa278098c148a104c10061ffe3864552d0ca711cbe86904348a1a491a4e8b1b032801948194e0cae065b032ec19cc0cc6032b010881ffe389342950249c70ae0e4e472ba11956f44119a1ffe389002150e4e8200210051ffe0465423322298089234dd072bada7d1b9e86e84375237590d4806a506a70353c0d7c0d9606cf0375c1bee0d9b06d301bc81bdc0daf05fda2f7829820e564c28a20bc09480418022b0df0d132c872c4413823e80a2004f967510fff0211092e43db0072c50050395d09f2384545430e15c0854353d1c9d040147ff8293c124e049002490393908f8846646b3a11240d480d9a037881bd00bfc9e8e041384e687ff8397d4544a03342480124808f88d67435aa35b90d4806a606a781bd01bb4cf56080284941bbf01031bb24313d0a280a260633a12d817ac25ee0800b80e1c0ea194019760d3a0232ae085106c040a4b19ac95972ba12c90c1205200c490c9f033081a401a7e289e1c03a19790cc0865206570333c1a7c22014312218256cbc335919b48650032a8327c0cc20cbf023322259abfc16c50a420a3f142aace610cc28cc643280329c19ac0d3a03490259909648c4742e11ffc8200216c519ac8cd74336233690ca00652065381954193e066e034081a400d2c0d3f065b819c419ee0d07069b0351c0cf40d0e034f01029513c37c34284810c80a44b7bf449b0def816ee85361be3a166017ac287a543fa25f9187e053e025b226385cdc313d18ce860d03220621846ba11d5113608a7118d37ba0a45040042d8a327c0d207ede189e92044bb104c085eb0c6782d8a313d197686604328032b80d200d3f069f0a2782f10220143122319d0c2843222e40849a0507033592c70335e117ed376659ecdbe0b0c08af19ba0ca706a6e9aa3333f099e088105341bc922ebc0bb42d064c18a29d8b19c5dc833ae854a4c24b58099ba0dc880a722d060a9333746cbb04251a4ca3a3d193e8ca6432b22c6c0ca00ca706570d8f874b4ca5d1ab48d5e46afacb14513206a406a70353c0e188df70375037bc134e05fe45fdadd9d162e0e2e5bb482c68707422f813dcd2620c5085b0482a8b5f82140dd7d6ebc89ee02c4b6b29bab8dd6013de084e03ae03b1c0ec2d9ea109c1ce2080088d742d8a22f813dc36b242128d6506e828887022203a780e9084644563032ed197e8650032a81a4019fe2d062ed705b14627adc690bc40bc70318818c81f8c8ac61b9a83cb9134ed2626d3a0bb61b9801fa50b14dada0a68054a467da19f919fe8650032901954193e06610683832fc6afe8b2f154d0cfb467fa19400caa0c9f0330832fc50aad43211ae8c4f5b57211d011b608df0316018b80f788ac6197c212e05132342a1b4e8dad9176c1b870bb907ed919f6867e4340219400ca40cae068781a400cb20d070347034bc19b619af079badb9c15ac058a07bda14d06ddc859605af21691b66c1ff81ffe0adb43048219834a00bd7218d040042d8a1ff81ffc0fff029c8db4c0b32056a1b62a14d416ee8bd70205221984330894f02aaa15600ab26252080285341b62a165816bcb65e023e2d609086a050d037aa11090d4a06b83d53040147ff8d7bc0884843c023e2d609104e050d037aa2198314686a502f401b1826242d7d0b4831bc590c358287bb03a380fb407dc6cf508d74627ad9e9163e059002c9011b808e00c57062d88135117c369842c4810a03ed42d7d0b48d6a61b9e86ea4352035381bdcd0ce0ffc0fff1b42212e00844042803ed2d6500fc08ac60dc2ab4190bb406904328019601a0c0d2e05eb821982aac1e55134e042803ed22ed920541ba91a9c0dee02ff2d71c5fdcd8390de886f546f7237bd0d4806a506a70353c1aac0d6703610375c1bee0dff035c01b181b9c06ea06af8d8ed117c36605b17a1088160ed6526cb8d8a6198cd332122e70326538ce12160e042202140d9316c46847602c5018a1153405a405af22ced18fe063e0200a1048be0c235d6c7eb586101bab41908f886925443223e8194e0cc6023aa229d400cd3cc793434e80d420d2769db040142110213808500ebe5b152d8bd160e35fa195101d65134ed7820c5085b045afa16980b4a40aa6c4e0b5f42d231bc85838d8416c4684766bff040142d9218a108f884350286811093d52883b059b816a808808c6f4413817d80a3004c44324a2f689ef41d65134ed7f60bfc8bfb42f402139b04c269d1034d7646bf284761afe010886c0404286b890b07021403af9176c1e373c9735e01d7d04015962821e8e064d7b917dc29f21acc210a00eb48759458383af9134cd782082410066bbe35e6421403af96b04075944d38d795af04d774200c10056b6005b0459b02c383b042ed910342c1c0844d772102ccf1208500ebe5ac134688211010a06b2e8b0702c48d6606b88d72e0d20869243280329c19760cc6142a88c68200ad6c06b5205880fb30dcf5ad321a91a19c10050b480b5f46e7a1ba90d480d4e036c036fc1b8e0dd706f3037dc1abc14c10c6c870310802883b0244b4cd86e7a1a901aac0dd706fb85304102c9a1e0b60ad3a459b17af86e7a1ba10dd286a4035281a981bae0de606fb81bc81bec14c10f4706364312ccb3c818cd6156b0c359358d7b5599ac1080dd5a0c869043492349d0ca00ca70657032ec198c06561aa2357f85db31ae9a970d4d86afad4fe5132342a69f514bd080104004f6408d7846ba30f86538869043492349d510c86500653832b8114c0cb6065d819c0198c0cde032b0a15408ccb4dd07a7ad5646ac63544023aa4f94b19c235d090805a4023aa2d7d112c0dcf5aab01a9068663c9a155e32c51967b36a82002235d6a8e8484023aa66e00a120432020521ec512fc882f027c812d9098aa57a11aeb5441aa084758200223e869decf1211ae846c1137353c1a770f26994125ad944c8d0a86866a9f21438b4fa96b2351f82d9218a1134e09a6079323ced17b60bda6a4334f307932a2646854343345ed8a7c80d4806e606e78d3e908ec34fd69b705f602fa29ea82d8ad42c50aa350c465da32fd0cc08650032a832b81a7e0cda069f0a2780964a2014846018910b98ce9666f610020b628661433221940195c0cd6069d01a880964a20148492a2780b9810ad0c490a9a02b602cecc674100508f8843502868110910760827687b04b804d38d3686538d3ba105e102a6504d33a6538856a11ae849a050705c8126568cd6466ba69703d4606500329011d50cdc06710219183d82002a550205416283ecc1a49510c8ca706630162869981f666538d33a19ac067004afa1301094ca24e497296b623e8617611aeb291199e963383ff03ff81ffe07f607f703fbd0ff0071c071d03a6c0e9c077903e001f401fb40e675a4aa2498123e04910763211f11ace86b546b72d0a80d4806a606a781e590de80dda037f013e017f691820a6081e8509a4084f078bad260bb041399138e8499026e2257d128c279a50dc1002150c0bb602c4b3d687ff0d0c108ec08fa1a45ad23809f03b1a1ffc085704f78f1787ff05e251ffc08be02110d0c5150c304744ad810051ffc05891a1fa285c68ce07e25a342a264086a0442441d8209c687a86f446f721a901a9c0d5606d70110152040a5b427c81ed1176c6da6176c80de155e344f437a21bd50d4806a506cb01ae01b360dce0200a18a115340816041382098645eb3d8463d82ce90c1c0bb619600c1d16b0c3ff80bfca9f2156321e590d480d9a037887a38688484f903da22ed8f6c41005104e082609cd181a4b432d0685fdad0cd0d4806c50260a266c0880896f46aba1a946c34375c1beed0861ffc5d821ffc342c608f0ffe042b0fb78200a2059a0a4359d0d6a8d6e435201a981a9e06f406ed01bf80bfcb39517f709fb03070c4e8200269704b4e24b902052a15488a4161465202d06368b040147ff0cfe017f686f446f7a1a901a9e0d6706af811f1090833f94214010481f6e8442443d0cf183f1434fd0d428650065383358194c0692168319af87ff178999e921bd11bde86a406a78359c0db00dc706f30357c08f8848407ff05e25080285b247ff010a008240fb74221221e808780917024481f8931b20ac619daa2c1c0b0485d20a8504e559d384e68212a33b837f1182852381498f1643ff8084433b70bc4a3ff8117c33c203f12cf110908042807dba2b180b12ced608f8b3b44013040147ff0cb1453e4042807dba10480884887a023e2162549443ff813dc5e26176c675e08f886b4435aa35b90d4a06a606a78355c1bb406fe0a608440827c89e688af0a5b827c84dc844b287582d8a313d0d200d3f05bba3038633c100111ae844a20370400464f833bc2370102a0a4228554d9b062482d92474831443ffc1cbead5d5933a9ee109f404fc034821a490e588e5743280329c19760cc650b92d6466ff0b1b02d822d7d166c4732080091b2142a8cde8335a1196197686604328032b81a7e0d3e235904004693aa219195c08ae209d0b46058b8b5f87ff8397d54b4c99e659413af199402fed17bc0bee0427810a065c60400446ba1ff81ffc0fff19960cbd066780f264787a3a380fbc07da03ee0269c650485d9194e21a410d248d27544321940194e0cae065d833d81a0c0686066301a080cac0ac7054b81029498008a708eb3339439e29a5073dcccd1176c287903c601e29550cccc9534e1e2a0b628c4f5940a2ffc0c000c5e64ef07905994810a07bb49a503c2410050de886f5435201a94109e0428020a0209c0824082606b3836581bae0df706ff81ae01b3606ee037c0110910f4047c5969a1658166c0906059b8c8910bea05a505afaaeb915dc2af7457b82df80c928a47051701370138c0c2602e4a17a065c632f647bb21e114d281e4265ca32f143b923b3d4d281da665da87ee07f30a8a43ed416c5189eb2de45ff818000fbca85414262dcc87472486073f41e190f94879244d382ed9257ccb690fb8878c45db3281961b03c991e1e87d943d8a42a5175c7b620c50b22f45af22879914c373d0dd486a406a7037b95634a7c9657c0dee46a701ba969dc35691abe86a406a7837bd5634ca404f70b66a1534289914f921bd10dea8dee435201a941a9c0d67036101b701b760df70363037380dd4329702a6018a1653e0c6f42fa8169416be8561443d0ca8464fa11f2153408ee312d0401459b8103194cc16c5175c05d916ef047c443d16878200a10c00862110a1ffe0e5f594422068284a89c83482349d650e8650065702478197606565bb128795a0d08d743492a219194e0455231324b949d93267479721e31134e924a0802850d021a8110910f6096f2fd52dd75426031191a748d3e4328032b8193e066103300a1400f5c84fc027c81e3930603dba1ffe0a9a18d70c85c0e608aee05a30c6bc5b6e8a47191e01ca5547ab248437a237b90d480d4e06b381b701b760df706ff81ba808f8854c12d9ac9150bea0649457b8abe94f92b0790a68afd60c5086f446f721a901a9c0df70375031bd166e2d7a1ffe095b16ed213f009f41a8042c50395d0e58848e0398a225c3546119a080284123d4f268805f7016f912de4a620b4a31be115c28861444014f16c4410050c508d6706fb8ab1908f88c6f437aa219c166e06a5035c1ea7835206f485770c8390b18084f10d081e21406eac560bb3b1dc9685ac7f8640285341873858cc58d20788427e04f510f508650044bac7287dfab15863e8a0ca168c31e405afa2d790b14059618f28c7cc0f12ad614417b1308627a13f009f407a94db0a6a8c50b88661433221940195c0d3a035105e20f2f414d15d24373d0dd486a406a70375c1bee0dee15cf91828200a16c90c508a9a02c60213c43420788501bac6e416be85b045a3841710d4c0dda084a010d0104e31bc435201b980de80bfb42ff22f6c17b40b3b4637a16f90a1a05f452110d6706fb896cc23e4373d0dd49fce4352035381aac0dd706fb837b8368e11020b188686090804763c0d09a7454507fe07ff813440a5810f2589d0c57862c42c5418c6ac6581ff607d503f901cd962b484d6026a014d00f30b18e1e8d0fff026c81354135c31674395239590a6825a7576707fe07ff03ffc1fde84d91ccf07fe07ff03ffc187c307718738c5e81fdc0fef43fc81f441fb60e67426cb07483ff0c5c90a580c9e07fd81f540fe40ff660e907fe189b2134421e4b13a18af0c58862ce0ffb03ea81fc98ad43ffc09b20e5e0733039bd8a7c1ff81ffe07c6426c8e5b83ff03ffc1df684d90e5107fe07ff8c53c1d4c0ff6039b213580f30a5a7125c84f957f7c235d1ffe04d9026a826b80e4c07304398a39590e548b4602c507a784b4e0b5f49f2811d51b9e88fa03520359d066c1ff81ffe0e07426c87218200ac4c1082208f6071f81c9183a418a10ffc0fff188aa2c9c0b2a077807cf81fc91ccc988d43f0ac36d1b9e86a406dd8c2ec0f40884f078b267ec3d3c0f675708813e45c262e521ead05b2588922ded84bc18a1621c3074463730b78200a16c90c5087fe07ff814c40a640a6603a301ee80f988fa703eaa2de81cbca13305a302d7d1b9e8dd643520353c1ace0dbb06e381be81bee0daf055fa2af915fc8aff443d017d40c3c89da04ef011f13d4c31be11ae853415d922cbc165c2b3b43048b2a50ca00661069f8b1fc23ac18a10ffc0fff185d22c9c0b2a07f24733262350fc28dcf43742213c0d4806a5078b236ec0dc430bb03d0226983d3c114e17088b84c0a9084664533814d0089220d142c50fcf843d9a3b985ba1f100f92c0da0b64862843ff03ffc612e307442f282f3c0ea20ff6439aa41951f8e86f4437aa37b9168c06a403528353838de8d67036301ba810f40b5e423e2213c120c184b078d29a4c797c10050b64862843ff03ffc180c0604031b03fed1cde87e645a30213c1e3cb08003f62162816be86e8435281b88104c04140aeb053415d92acc00b2c2bb705af21e9110f60bee35330400446bab3202d8c100111ae85b14627ac06914ec0a7a041b810700834288605bba14d460488cbb465fa198135460650032a832b80cc20d37069f833681a7c289e1100a18910c3286090305017080c880c87025889a4808ea88fa1819883301ffc0fff18230399d109e3c5e0ffc303c4809a32780dfc8721075301f181a9e0d6e419b040143ff0c0d86064881f16eb872183ff03a1c5bae1f1a37eeb9520ffc302c475323a591cf4a8520e9307fe1066ab5741ace87e447eb21a90168c689608ca8464448f0a1550cc28650065b0b2a50c12060a113705b14627a1ff81ffc0fff17cd81c841d4c0efb03e303fbd0e6cafb417ef04f945fde866146632331d0cc88650065381954195c0cce0338033ec1a740692066f81a880a9085495100aa2780a6a0534056302a7c0aa0062445bbabbdd7e04235d0ffc28550830a119911f408fb023f0a26c419a8fd646b3a35b90d480d4f06e781bf969d416c5189e87fe065da1979197e866057a6819400ca406550657019b80d200d3f0667819c419fe0d3e144f088050a9085494312214d40a680ac6054f8154016ee8fd643f2218500b140b460633a2d7d0c100c761629024e8307a1e620ffc05280809a37dd0dfc86a406a7835681ade0d6e17d3a4f955e9a67c20ffc20cd447d0219c20c284424330a7aa50ca00b36067d868087eb410051ffc0fff17bfa404d193c0df7437f238e80e9c07c10733abbc80fc486a406a7835681adc04120427811091e2e887a043d811f10f4288fa0a8d175f87ff083305ebc8e8703e0ab6dd5ee407a657b6a6a8c5e9a0f5f427d0785827c813f01ebe87855709aef58627ab9490a4228555709819850cc887854328032b809f40d3a035103d7d2f10bbce1ffc0fff176a038e80e9c0e67577901f89109e0f174c0d2b84c13742ef503da213e45e7c8cbb465fa19810ca00655065701a401a7e0cff069f0a2780a9086244623a14d577bc10010b6293e50233211955d1288a6041b014d40a682e574328019840d200d3f080ba2ddd513c08fa02e50bc88096284b2577fa269c0cfc893b43290ccf866ba33690ca40655069b01a780c488c474306a309c0c702f0c023e216a00a2c087a024626b2c0d7886a606bf81b40d25c18a10d688d6e5004a1a941a9e087b06bf0367c0dfc09570637a28b84f343ff82ebe04b243d0a269c17dc07964b9496d383340336d6cbc11583546119627aa311e080088d742d8a2b184d3405494cf9033ed0cfc8cff4ddc819400ca40655033081a401a7e0d07065f8a154440293e5023321195202e8836020c023ec11fc2caf155d040142d8a313d5d782e9942908a1555c2606614663219910ca00ca70657033ec1a74069203510152144028624429a82ddd185eba8e080285b14627a32ed0cbc8cbf433026a8c0ca00652032a832b80d200d3f06678336819fe0d3e144f0152144028624429a8b65c16ee86140633a18205d369bf716aea22380890b82a1cf42e545b6f040049f28119908ca84490453020d808ac2e4116dbab94837ee2e54562a0b9785cda08d742d8aacc00a908cfb433f233fd0d008650032901954195c06610340834fc199e0d07034f0336c08ea8a97144f088050c4888fb047f0155916feb65e11ae85b14533814d40a682e57572ca19400b1406610348011d516ee88fa02e52e5c870fa13e470f4781841ee2c56406f07a9427c8f66866b06a0d134e12ca1e0e84f91e0d05b14627aa1415074a95403280199119f60d3a0657015212f1006a2029a8319d4402861416ef040147ff8112008f208ee03932b8e45c1239ea11ae895b162a01d25168c2e24159801521576e0cfb439f2194010f60bee033086a6408ea8b5f447d811f85136846e14ce0534074b216285bc00b5f46e7a1ba90d480d4e06b38371c1bae0df706f702bfd0a80837e50aa92875ae10400441b8107008ca8a3f142aa47f82594b7c42a44100111ae84664232a20dc5be20548467da33fd0ca00655033081a7808ea88fb047f011f851360e9642c50b7684f2207494ddc90c68533814d01d2c858a16f00b7680aeaa79103a4a18184d3405494cf9033ed0c488650069fa89e8370a1b890d4806a506fb81ba169d42d1834bc2d7e5b7c10020b628c4f47ff8b6dd17fe0600062f816d01cdca84c143c831191a748d3b434f234f90ca00652032a832b80cc20ccf066d019805b7a1196222a102a4f4a8400441b0a0e8109e183a0f1d062847ff8b575140e0505038903dfc11de0478072da4ee90da886d546d721a900d4a0d4e06b38375c0d8c0dee042781e15176c2d9b494c0abdc3d8e7c424d261e465b28b59a0c48852012cd05b14627aafec5bbc16c50a7808ae0889aa21851100535029a02ddd0ad40c2e087c857a846ba16c51ffe2c5416b80445519768cbf4f4f019400caa0caf032d01a3019fe0548429a814d016ee856a04a7886091074890f10ed05b1451f8a1550cc28650066b033ec0964854844a792f7820021029193e9d084db2117982002102958d285355819040147ff82bb85a16843002188381d1c6e081e0221235691abc8d5f4352035381a9e06d806df8371c1bae0de606fb81ba81bde2d21169d01c690a682d350b198b24c56e8871842cb02d185af418a10b1405b045afa16689d6c16c50a682bb242cb02cb816bcab3b45a302d980c1207185654a2b182ee419f20db4829d80ca018cd49bd98708200217544f70aac6144c82fed0d22a886438c247d050648bde0a6081948114c0ac6041b8106031b2068502ae21678c2eca8a4586c2cce42ea8b40d3ecc16c5175e05da16ef0400446ba3ffc105e0bb613dc21a410d22869254432a5500ca00652065382298114e0837022b01060197606850663011d550aa08fa0233211f8112c294d039821cc50e588ac602c50b3551b9e86ea4352035381ace0dd706fb837b808f88bfb4a60a95e82d822d7d0b34059e0825215710d48a33a59222ca142002235d0b62acab456305dc833e41bb9053b0626119f68cff4328019540cc20690069f832fc50aa2201423324f9408ca8475441b0106011f608fe0c51a14d416ee861405cb189487ff89e3c3c44100119760cfb069d015210c4888370290846582002a00559261f45162b03efd0a682b8f09ea219401a74040a4653261ad0ad41001158c55fe406eac7a562a07d1458ac0fbf429a0aec9165c0b2f159da1824275c2c5d4328019841a7e1028544f04f950c48866046570d3e963a87d1458ac0fbf429a2c69856305dc84d4464e20b628cbb067d834e84d84846642a421484172e80e6080085b142052327d0ca2ac0c43280194816cc0cfb067d029f82a44100119f60d3a02a421891083805200965058a16291fd1856305dc961dc373d0dd086a403528359c0d702b6a459b01434086c0452120f05b246e7a1ba10d4806a506b38375c0dc4047c42df21148166c457e158c19384da2a33fd307c4f96080085b1455782d18565485d515d62256c551c2bf5429a814d05818040a560f2ae0c5768a97a079f25d7d19ac865003480b0685bbc3ffc547a873155f01a2295cf8ae0c16beabb454bd03cf93d3c09a608a7057cd3d460cd7509b2194869b416c5189e8c9f46532195923ec86500653832b8199c0cd6069d01a841a4e289e05bba18910c2805cc0633a12c90962860830712bf355982b8f95e70afa1573e2b8305af2165856e82bb454bd03cf9134caafe1ffe2a3d55f002d7d16bc858a02cb0add0398c16c90c508dcf437421a900d4a06c206eb837dc0d8c2af742e202fe917dc05f504b7831bd0a1c4a620b648fff15db8aef81cac8bee05fd21710301e86a406e782d7d16bc858a02cb0aec8398cae7c57060b5e42cb0aec85768a97a1e7d09a615d9aaaf4f51c9a4c3ca426995d7c4dc90c120c0f5677236434210a9a06b3a29395b08aa3857060789429a0ae7c16bc859609b921824181e2b3b15c7ab7482d9218a11b9e86e8435201a941ace0dd706fb8abdd1bfc05c405fd217d418dea5d156d505b1434821a450d24865003290329c19f60d3a067d01a8444061522080285b242c50adc016be8dcf437421a900d4a0dd7157ba1b880b8c05c50413057682002527419f62b680a91058a059b02d7d1b9e86a406b3811f109088336080085b149b92182416ee8b9708fb040a831423ffc15341a5e04278430116be8b5e46eba37690b140596035201a980e628d9a037301bc40de80dfa029a04dc935a20606072baad010c6805f5059da7b75120c0481024f04e68314231bd20ea8b3702421e0682d8a313d56600b77453d0152119f691e24328018501a7e319e08008690544321940106e0cfb0a910400446ba3ffc55ca9a5e042782d7d16bc858a02cb01cc50a682b1053dc21a410d248d2743280329c195c0cbb06630195850aa0466444b1ec88200a18a11ffe0a9a0d6884dc91cae8606157aa1bd10dea86a403528375c1b360dce03770abdd127e041404130172509cc863e04830b3b82d9297042df416c90c508a9a02ff2a7c8558c863e0352036680dcc06f1059da17b9120c048102e404e682d9218a115342a8e02ff22fed53e40bde05f70aa90558a2ac64352036680dcc0dcf037882d7d16bc9e8e02c5016580c7c0789459da17b90a6813724483012040b90712a1baeaa8a4d260f1f44d307a78556016330200210290b628c9f465321940194e0cd6069d01a842be60966544f02ddd0b8418920800975f4252033590ca006610337019c850aa04b50232a1060264ca969176caa861bee460a0800878143c1213484f7086914693aa2190ca40cae0673019580814840054aa020d80830294d451b09968200210050c508a9a037a21bd51bdc8def435201a941a9c0d4f06b381b081b2c06dc06dd8375c1bee06c606cd836b80dd40d5f02a602d7d16bc858a02cb0a96154b484120413820980884887a023e22418166e0a5b4637a28b809b809c605db03c190f128897029a09ee152a81b6f08150fff05db072982d9218a11ffe2a3b0394a1cc50a681ad1072baa8f5142c0a5b5521a2fb80bea0be704b7831bd0b7c8bdb025004c28c07a158517b404a0048b0410026243ffc4d261caa080286284818214e00824082704130110910f4087b023e22418166e0a5b4637a28b809b809c638970401446ba16c9189e862847ff82a68163e059002c88164808dc0470062d81cc952c68aaf05a30a57c109e078a54d3a12e053d029f2437a21bd51bdc86a40352835381ace06dc06dd8375c1bee06c6037701be00dd4054c081822d7d16bc854002c5016f917b404a1020a01048098885c9463f82858613416c90c5085fe45fda2f6c17b405f505f3831bd348216fa08008fff14e28a69952f40f3f4f4f05d7d134c04a4066b2335d0ca006520337019c80cb20d07025a82198539c8bde0264213250a38041808cb05b245fd217a00b8805564c07a14d00d481a251f9d040142d922a680de886f546f7237bd0d4806a506a70353c1ace06c2036e036ec1bae0df7036301ba81abe054c081822e7c0b7c8bda025081048130c8442443d896f9349879587ff812e02c66297a079fa7a78134c298d45ef0a6410ca0065a032e019b80ce4043a025a8132509948947028e01164232c196019ac0d0652d7040042d8a16c917f485c40c07a1a901b9e0ddf05afa17810b1405ca07e722ddd0a680609056da5274345416c915340bee043d82fe9353205c405ed82d7d16bc980f42c501a900dcc1e96167705b147ff857cc134c0b7744b322e180b805fa60fc08ac614af86e1544fc2ed944fc11d80b4805160f1ca1a900db00dbf06e38379823e863560d20869243280329c19760cc6142aa83a945881088519a084f529104f84f930400446ba3ff80e78078c078ba1e280e140f065485a12e009f005d802c489ee10d2086924693a1940194e0cae065d833380ce00cc6066f01958127429161494011f111f47b221ace86b4435aa35b90d4806a503530353c0de80d5706ed01bf817f691820a608a005105e0440401308d74242011d50864289c0c1ea1e250bd005fe46f721690d1241e0551320a1651fb0df746fda1a901a9c06c5036210c282670266817f684c14f6486f582002100511ae84f802c489ee10d2086924693a1940194e0cae065d833180cac28550233210d00884883b0f64223e8112c182b03c4a3c1d0b1428d2023e2359d0d688d6e435201a941a9e06d406e781bd01aae06fe052da16c127822d7e122c0917052da67645afc1bd144ec13d05194078a516d08d7427e06fdd0f5807aa073f01c380b1227b8544321a410d248d27422a01940194e0cae065d833180cac6d2211ae873c03c601c2851603c1a109e3c6a09f20f0753dc216240d2086924693a1940194e0cae065d833180cac28550a61811953370a15e109e1e2a2376313e17bc2fee0864091e044b289082d9218a11ab48d5f43520353d445c100111ae843220370b2f0233223fd0cbc86520ccb0dd706fb837bc8ea4343d51081a220d20869243280329c19760cc6142a846583ff03ff81ffe0ac7054b8aa685eb063c87ff839b950a804280fbd0400446ba22b808aa406e0d4805a406e78b5f8423040a943123319194e0ca6020022ed85098078e4232a13e830503dba176c078e427d013f01edc87ae446baa15408cc846542250115023ac4620410a235e176c084f0f1d1a5e02c5103182002327c0cc2283a081508d742470247941ec1001197686604328032b8193e0cef069f010290c448456051d09d68290811d5366c9dce11ae93e502332112823ac16c90c50860413ce07ec82d8a313d0ffc0ffe07ff89f24500e8bc605e3818c40c640e3e03fd23fdc0fec873447e323cb9193c0569026c82b18503227d2134a078c82002235d0864040a464fa1945194c865003290329c197606850663011d5091c046544870121455bc3ffc50028e6e53d2a2ed8109e9a820ffc0ffe07ff89f610ac40ac6038c01f980fc487bc03f003c9d0e6087e4426c832784fb227ed13e909a4d350410010b62855102a801029193e86514653247d90ca006520653833ec1a740d46067d01a840a90a16105cb8a7e93eb0400820029f55209a9ee20800963313d727d184ada7b7820029f2c4d4205b142a529a9897bc10014e6e1f82080088d742d8a221c08880e9e075381d2108c88ac6065da32fd0ca006550348033fc2ed690810b63040053d901e641e5c27381e4f05b14627a9e6d0bc49eb64e6e1ef21ffe2790020021029109e0fff073709a68398416c5189e8bff0300233c83ff03ffc1c0e85690e43084f1ccf058a0b03276f0c3e810010b628c4f53c6a1790313c097f451d84be87ff82b18109e1cc20a40311e080085b142052327d194c865643280329c195c0cb6065d819c00d280d3a066f01a841a4e183d451f08c7d0a682773134602ddd0bac268a42b505b14627a2ffc0c00188a080088d742d8a9cf911b6046e048f09d184eca8b674e87040042d8a9d850b689d0e080088d742d8a1029193e86514653219590ca006520653832b819760d3a06a309d090d3806a10693811990bb005c2047f047d932ac137b10b086198200216c516cc149d065d8333808cc844a127526ce020029cd90f840f8e03de22b184d34102a0b628c4f47ff09c99178e0631062b03f19158c13d44328034181a36055442aaa14d02ccc9a28080085b14627a1ff81ffc0fff1372a2ff817fe060003008391c0eaa0eff03e403ebc0fe807fc02da03fe90ff08e6e464f015a4467885d50a4e8100111ae8cbb0667019c00d140d3a0311228e8147c05200290825f908ca840a449d21945194c9b8a03290329c1fae8cc6066f011d5096c8484024281150310e8f6e45ef0162809f40bfb53430430437a4100111ae85b142052327d194c865643280329c195c0cb6065d834e8198c06a10693811d516ee848e02ec0127008cca15a1137040042d8a16d816dc0b66134e01ef00fc026a202eb09a994d7e102a19760d3a08db846682d8a313d193e8ca6432b247d90ca00ca7065701850172e0cb6065d833381a740d4603508349c0a90a15a0633a2a78463e0c970c9f863c82d8a61450a928b9723ed04004a4e8cfb83c421cf00f18078e0563061450b6286564bb9232b80bac05d8229f0bb604d3a4b089f2a1238114e0cbb424421940333417600c122e1e0fc08ac631091eab0b6504403f9d05b2454d098d816be85b052d9a2d1c168c105c459b01208166e09060240837dd0df88dfb4fe001a980d4806a506a701b380db406e00372837680df20d5a036281b500de206f406ab8379c0d880ad7052da145412de26580f6da2fbd0b7805ce02f705fe82d92261d0982929802f4012640b7c861102e5030ec4c96058142a091f487ff81170117604ee02200271c127c0442072ba1ca51c9e072e039a039b81cbe8e4e472b213d8176c09a6021294f483142373d0dd086e94375237590d4806a50353035381a9e0d56035f036581b3c06d806df8371c1bae0df7035c01b880de40dfe0360837b81b5e261542868296d145c0c6f459b933882d923ffc4bae845c045d897bd0b7825bf12e0897c9143c0a5b428a811003f9c0725072781cb80e680e6e07030397d0e60872a4727239590b1204f80269097d40e528bb6409d040148600209c25a418a118de8be63dbb05b24314216f94ba20c6f4f6ea81300bea0c8f05a3830e80bec09b708fa0296d15fc84f042400241815ae89574537815d921804e360b64a5ca02df29744409809b74b9f0b37050f1e988314231bd3dba8c8f061d04f182d9216f0187625bf0279226dd40988b3712de22d1817ce603e0b6485d005d30bfb8200a285c409888160228847d0120e858149c60ad7831422d7d0b608b4720b30d674352253782002235d4b3c25a7023aa4f9504c410010b628661466321940194e0cd6065301a48fdcc100111ae85b14627a11b011f4043202848247808ca8466445301124089408fe044b094054a448cd6466ba19b10ca0065206538327c0cc2066e033901a400d2c0d3f03388351c0cf4040a4cdc020bc46c80836020c094b00980897e424c824d8096c8b774262817c0132c85ca05cda144014740a2706138319d0c70063c4303095184ab4906543daa3d690de884f90352252e929f01ec51e9e87d9427c816284a5c97d103520296d0de206f40f1ca69290b480b4705f7a11f11bce86a50d690401444781d011cfe84f91297213910d48366a162e2534482521690168e06a4023e2373c0de812860b610b5f49a02373d0d480d560214087f835f03678d25c16c5189e8bd602f50319d16ee8bdf05cda19080c88148a080085b14627a12c93030083602052327d0ca28ca6432a269700ca006520653819540ce00cba03350346819bc06a1034481165095484b602b5029ec0b98097e42bc22f58167c319e0800a4fd0259220d904c41ff81ffc0fff066b2335d0cd8865003290329c0d020cf7068383438152e0ac702aaa17a92604100111ae87fe07ff03ffc155e24ce466b2335d0cd8865003290329c193e06610340819c419ee0d07068701029152e0ac709f2811d5086405091260217a8126c1302080088d742d8a12c9306e200602052253c106c13e505bba11950d24891e231508d742190247808cc88fe044b014d8553c10010b628cbb465fa19400caa0c9f034803368fdcc2a18080088d742d8a8d69155e2492440781020110e04440238811c81d3c0ea70232232ed197e8660432801954195c0690066d033fc1a7c04b24c1b82ddd0b98886a080088d742d8a90bd0a5c0a5e052f82dd80f700f9b03e901f58080805b505b78152119f6867e467f233fd0d00865003290329c0caa0cae0330819a40cdc0672034c034fc196e06710683834d80cf40cbf034f0336c096489664b900916509740976025c812d90aac84c6122e811d5123c8bee189e848e0291218e48f2c235d0ffc244b121b210c812ee047542470910008ca85f1024281150090c90de11ae8c4f45eb012f018cea440023aa247808cc88960306937b846ba313d091c05140232a148908a80485064301328255425f90aac851e051f08c7d08cc8ada0c490400446ba16c5470c240c424a824b80edc07760403816e012cc8cd6466ba336919b68650032901954195c0661033e019c4197e06801207011d53d400a7e02a4a1521153e0550097d04320284897a91d28901d189e8c6603f7220682002235d189ea3e4428001f0811b608df10490816947dc0548429a814d0153e055011d728a3c0ca004b2464f819840d20040a44a7903b91f5812c9306e8e8219ac8cd743280194834a0867102f510518200216c5189ea20642f102d9c18ac23d551d0012c919ac8650064f8198446c8102a0800a3ae43280327c0cc2040a51dda1979197e8660432901954195c0671069b0336819fe0d3e0b90015250a908550029a025f90c1a0a3e0c490400446ba4f9408ea843202848247812fc84654338a20d80ca40cd709650cb6065d819c019f6054942a4215400a68231f12fd08d742d8a313d140c05e4440d0400446ba16c5189e8b9a020e058cc08148b77481a8327d0ca28ca642f1017900ca006520653832ec0ce00cfa0663029f93d4004754219205b82d8a313d1ffe05ba05ff818000ff80e6e51bda19401a74311a08008c9f020528d6c096497200baf82518094c07ae47a3a3db909f20bee043d8145409a086c8435201b500de206f40d250a5b82002235d106e041c0259233690caa0cbf09f2a33f88650cda82d8a313d467685b902dd02ffc0c000c5f031803a9c0fca8ac602002235d467a0549467da33fd0d008650032a832b8193e0661065f8336c4110102a08ea891e08cb0a760c320c468200216c545702315118da335919ae8cda466da19400ca4065506570327c196e0671065f81a0046388ac60fdb21529092a092e029a08c7c12f6855212f5051e05070142510dc3b99165410010b6284b24b90060dc092c8bd6080088d742d8a14b814bc0a5f03dc03e6c1f2e85484563033ed0cfc8cff4328019480caa066103420341c197e22fa023aa10c8123c0aa7447f0466846ba123808ca84850487055a8200216c5189ea2ca456307eed319605e205e302f1c0bc80631062b08b490838040a464fa32990ca00ca7065b032ec0ce00cfb068d833180a948534116b210c8410840fe1ffc22c744bf214242ccc10010a928cfb43280327c0d08040a420c8ab683de03f180fc080ce080085b14627a2e680838040a4b198327d16ee865002f102f1c1f8c8d060563055582002235d0b62880f02040221c08880e9e03a421191158c0cbb465fa19400caa0690066d033fc0964983702a4a2e685bbc100111ae8fff1103210b810bc08e707032100811b408de1103a1094442a8a160a7215260db80dbb06fb815308184335d19b48652032a832dc0ce20cbf04bf21478141c886e0b62a2331134a1a410d228692432801948194e0cb6065d8335819f60d3a065d033e80d4204b24b90088050b98226a02322226d0a6805484be5854a8274045982d8a2ddd4492225d467da1a010ca00cae069f8336c440285cc096505b1510d21730185e0b970259280280a908cd6466ba33690a6806500329019540cb80cb7065f81164113611920b628d3a469da1a791a7c8650032901954195c065c065b8336819fe0660025925c80129c0b9a022c8152108c88534113705b148710884416ee8a770617015210a928534054f888691a76869e469f219480caa0cae065b819c419b4066004bf25c800a3c089b08cd22014623a34fd192e065042dd05ea049b060dd22f812fa0d20869243280329c0ce00d3a0350842490a140bd612fd084e0e0d204e1049087fd0f2c29f9172e0c4f48dd8c47820021a410d24963343280329c08480cd6033801a681a740cde0b90060dc0964975f020e012d80a908549429a02a7c0aa0097e451f01428c5dc1001080288d74627a1ff81ffe215b458f02c7c0b200591074d03bbc1efe0f9e07ef01fc518ae073243f0221380ec2842510ca085b90ca00c9f020522d1816be8dcf437421ba90d4806a506a70359c1bae0df7035c01b880de40d5e06f704609104c041402090110910f6087a079fa11f12ebe8cd7432903458434e0fce429a02b6d425415220b648b3602bb27aa50b8a133234950b4605afa373d0dd486a406a70375c1bee0dee413f0400464f81a304304102a0800a16e43280327c19ce0cef0346010294304218042c501a791f9c8655029a033680a90983734a108ae029e05798200216281f9c853402a42694114f4041c041b817a8126c06090bb2031190c489875426d028e8274c16c519ac069a069d05c80306e04b245bba2e680b9805484623214d0306c7421212485ea028503038192e18f20844854e0b628c4f48fb2468418ce8642030a203990a7203382d8a152123300a7734a90400446ba827919ac8cd7466d219400ca40655064f819841a6c0cbf034f01029421aa13249f2811d5123c0466444b084cc0b14077503df03f3d094c16287cd484b8425e058a0ec1058e2309053408d081521275c860934a10400446ba4f9408ea88fa048f0119508cc8837044b011280a908535108d2162874b42a683c0c047c46b3a1a900dcc0dcf05a30162816bc8b3b431c018349d74100111ae85b15065a7ef027ca0475447d0247808ca84664453020dc0892089602250152114ce053505bba17284198040142d922d1816be8dcf437421ba91bac86a40352835381a9e0d6706e38375c1bee06e206f7036bc41a220d4106fa14c414cc2bfe419a840142d921ff808900751075323a590aea85be42e2918283d324ee909f23d7e0c508b2602ca02b9c7e7c781823e41034200c8254168c0b5f46e7a1ba10dd486a40352835381ace06b806af010050ffc0fff104b882a80ec4076403b2a393908241edc422127b604014087a075b211f109f20a170f54a2cdd02643ffc109c1ed8100501cb11cae845c04fb02278f39c3ffc109c399a2128460a080085b14c1b812c916ee894f1003040a87ff87cb439343ffc1cb6884e1d75040042d8a33ed0d00865006570327c0d200cdb0c191fb98259220d808ca848e40ed089b297d0400446ba81d519ac8cda432801954193e0661065f810293d401115448f047582002235d0b629837025922ddd129e0a7702e6057cc08148548464fa32990a680a9f02a801940194e19be43380331819bc0455025b011d50a1225fa080085b14212815290a9285350d282194019ac04b245cd01070c5d41088fddc21383b0c18a11b9e86e84375237590d4806a506a70353c1ace0df70379037b81b5e047c4637a7b75142e42aa166c11f216ee86090c49040047ff87fec3f6087fe07ff03ffc134e1fbb038c01d241dce07cc03f301f841ef407e247e381cc10fc88494026c832783fe08526052307d143fba9fbc0314280280f508a17028607c411ace8d6e43520353c0de206f4037f07b7518de8c8e3c731fa2189f040146b3a1a90e18c16c5193e865648fb21940195c0cd60693860dc096485cc16ef0ffe0ffb2269c3f761b9a0fc507fe07ff03ffc0f2c872a42b48798820023ffc3f841fb047ff03ffc134e1fbb038c01d241dce07cc03f301f841ef407e247e381cc13fb8084e1d7f1fbc03d927e9c3e8a1fd60f57079e8d2e07d0c1f7e858a0fe702d7d0b608b473f8f0dcf437521a901a9c0d6706af0503c23e418a1166c059a0f8825d98637c100508627ece0b60905c4353030d8bd9c67e4c0c410013e3a16c6306e04b248330b778200253d4205430d8bf6410011ffe1faa039523c9d158c17720f62021383acc269c3f2c9fa00627a7b653db004f903d42511d0c527af2158c1ec70c9906eb93f30084e0f6e213e475b44cad0bd45eae1ffc0fff0fba87d8d0e8c07ba03e623e7c0fa28e5e456307b1c3db0193203af21ec11e748b1a022e010f00a2a0a5b436a21b591b5e86a403530353c1ace0d6606eb011f12276235a080285b24497812601dce8ac60f6387b6032640eaf476da3b5908b80515052da277d0da886a41b3d0fff0f9887d740e608e5645631932831423ff83e5e1f3503f301f841ef407e247e381e793db29a5c0c28a20bc3e8a044046ab2355d3da206a4035281b500df8186914b70484023b1e8f8200214d00814914e0bafa152119ac8cda453d019400caa1a50434f024d8c3442b183d8e19320427075a8f9627c790e929ec7042707398200a3ff81ffe0e67439827b1c1c9c8b1a0f6c01cb10a2a045c052da793c36b410f0f8742b182ee4040a4a7aa33ed0d008650065701a4019b6183702592253c5bbc1f841ef411f20c5087fe07ff07bdc0fcc07e107bd01f891f8e07e44f6ca145414b686d4436aa36b93dae06a40352835381bee06f206f71edf831421ff81ffc1ec70f6f2145414b686d4436aa36b90d4806a506a7037dc0de40dee042701d881d740ec6476701d900eca9ed70a5f9edd84271edc88329edb8f6c0eb782d922a6883741ec93cce60620da886d5435201a941ace06b83d970d5646aba1a900d4a0d6f035a011f1166e7aa60d4a1b1a297a11d608008ac60bb906d153270848e067fa10290caa08a7065f846582d8a5c81288e8cd6466d24eb9192c0650032a818280d20069e05bba1850623c14543ae4296e158c4c1217f485ce0bfd0401422082098483c287852dc33192f7e0661432803358cd7c123808aa119619768cbf432801954193e0cda335f05ec0cf585fe854d035680de206f4022122fe9086a17ba3c0c795e0b648628454d107f83ff03ffc109c0735039b27a0d1ffe09ef3cad040147ff8795d0b4c1e7008d2a1a9036860e56421481ca5104c1e7103962116816340b5f489708d68f3397ad87ff828bc0a2c0e5643962799c2f5a07294d2f10328627a335919b48650032a81a401a7e069e0c0a0319d0c2c476a0ffc0fff064f01cd9109c1d963caa792e08521ca60b480401445b02c6816be86e94353020981acc235a104c235a1ffe0e4e475fa2b182ee41e42451781d693c4c64de3c780eb74c9ba16903c7288ba3c390c4f44278784c3ac418a1153468fe1ffe04f4029482958148e05260f08a2b182ee41e2c0f148e4e84fb027e809fc4d923c4e084e326f095b3c4b09a6326519e402d20785913ec04f9075b222e836a28dcf4352035d80918843c03ad22698c684313d2fa40eb74daba67bc98241ff81ffe0ebf439821f9110ae09f604fd011a408d0046a26af0fff045f0702c3afe1d74427a014a4148e05260eda83f1c0e609dd802d20704508029c324352035d81b2c084f024622098104e041202212356d0d5c8d5e435281a981a9c0d9b06e701b440dd40b5e445d018a1153404dc02c501630167697d8463d84e5848b810f00882079e4ee421a901b9e1dcc03c4213f036981b5c0f5119fb03d9213e43b6e1ea2080286c20427825bc104e07884cfd826980f6484f903d426be01e4e84c1436321a940dd01b5c48fc9a3a83ff03ffc0b4c1daf47fb2751439ac1ff81ffe1da8443d01cd93500895b36890401454d076283b2684120ecc21a901aec06dc06dd812310a980abf42be0704439b06a020d500d5a02210216912b66a02080287fe07ff82a680e6c9c11420901109386e356a08028a9a020f020f809188d7746bd21a941a9c0dba036f11718200a1ff81ffe052c0809a32781bee873643f221a9010f470c6389085a43ae104014e070dae8200a3ffc3a9485240527043c909b204d5026c027b81cac99fb03962758439b6704e08028628454d020ec0912085a435421aa50d5486a4035281a9834428d9b06e701ba4104c0827027322d7d16bc8c7b02b90b3b87ff873043a88873547e3a21e8e3c410050c508fff0e75220ec09121d0f443d010f81cac9d220394a216913dc19fb035421aa50d54872c435201a940d4c0df70d10a1bc80dac06e9037b0296d16bc8c7f050b031bd0bea692a34bc0b5f45af274750d4874460c508a9a06eb837dc21801182437aa37b90d4a0d4e06e7036b8e65418a1153473320c508fff054d01cc10878079e4d201d078cef05b18200a18a10db00dbf06e3837dc1bfe084f03c422098104e09ee0cfd81ec934429cec0637a143014b686d546d7a1a941a9e0d9b06eb0139918f62d7a0c508634327d040147ff873880e609c114209011090b14685a08028fff0e69870e80e5289ee0e6c21a900d50081610b50fff0e0986d0c0e5899fa1cad1a5e05afa2d790c508a9a0e64a1a900da806e60c4e8a5b854d035d80db80dbb06ff872bd0918854c27bb0fff052302458145e0519028b071e038f2073043962395909ea19fb0394a697816bc9caf43521c998200a16c90c508a9a036e036ec1bae0df702a60430018de8827020a0158523048c7b031f02f9c0dea85be435281bb82e4c10050c508fff0360036680de8081604130209c39028dda46eda1a981a9c0dfa0366031bd09b8059a04e302bb80e628e57429a1ad188600460917f684b4437e22f9c0d4a0d7e12b51c7238ef1c6f1f8f1c6703d921e7933f6084f0f1104f504f70213c783c16c90c5085e605e7041950ac286f443520dbb8200a2a68386486a406cb01b701b76084f026e01530157e8538057702098104e041202212356d1abc86a506a70366c0dd409c605afa2d790b1405960d079a0182730305878341ff81ffe0ff6039b21f910b4c087a027c070c038748a2f028b03d1938241eda15341c114e1921a901aec06dc06dd867f4246410051ab47032080087fe02688149021e484d6026a01e611e8c9a5c0cfd81ed9382686a406e782d7d16bc859602c503f5915dc053409b921029229c06090bafa6b482a441940d28435d8c25467eccf84100516be86ea46a7035780824110a11ae8ac60bb906d1421e419f20c4c233ed19fe8650032a81984197e04754cdc0247809f00400420524454dfac13e809f81e9637721bca442781ff81ffe07364396232780a2c04fa02d20235d1ffe0cfb433f233fd0ca00652032a819840cdc0ccf0338832fc08ea891e023321128112c08fe047d811f81cae87314c51a16280a6a0b5f449d03759307a0d4f0cb7872a846ba1ff81e368f07464f016903330996d427c833ed19fe8f064328019540cc20cbf0c1384758627a6ed0320c8c97031d062482d8a313d0bd40bd60c7ba63a48f14313d1ffe0e4e44fb027e80e588e574987a60c9193e9935492b219400c520c970304064540a100535092898b683ff03ffc372a073642b2073083ff015a40aca1f920ffc0fff0394a15a478dc1ff81ffe07f142b48732829a0225c182c2b7a0d14989c1a2d07fe07ff810942ee41938467da33fd0d008650032a832b80cb40684034c032fc19b619af0cd2810e40ab48ab7429d05f2864fa19510ca00655034501a24bf6c2b1836c48c9f492b264d50ca00c0e315b19e8189f0b5f45af216280b2c19ff1ecd0b5f45af216280b2c19ff1f7f04004a7a8102931960c9f48b9995685afa2d790b1405960cff8760827e013e80f509a6e0f6519b808eb10940a608bfb856319d78da11b1e854d1ab887ff830f821c41b35039626a8c0c3008af0232a47d80a421a64306111730cc30fff054d013e41cae9a2a08fc868e01cac843e05f706b2d09d804d0436421b250d9486a403528353c1bbe06f406dd036f8d47416c91ffe04250d5e81cb109f209f7045d0395d35960e5644d306ba90a68073142c502d7d1b9e86e84374a1ba90d4806a50353035380d840dd706fb81b180de00dee04b78460935f0072a494c017810b9c603e11ae8a0e0b902511d19ac866c464b0289c0ca00ca70330819e808ea891e0a45040042d926b451b9e86ea4352035381b7e0dc706eb837dc1bdc118248a7015210a70185d461382e7823ec05be420522df82ebe90c734a10fff05afa2d790b1405960cff0731854d010f817dc048c46bb235dd1af486a40352835381bbe06f406dd01b78d4743ffc33f60e56421f02fb8d5ac1b701b76054c34790fff061f06a6416be8b5e42c5016580e628534091684dc90c121aa30c18219850ca00cd60c0c1a9d833026119195c0c96030b034f8623c100108149208022b1a8d854d0373d0dd286ea435201a981a9c06dc06dd81bc01bdc054c22730fff09b924eb00c121a834328032bc0cb41a50043b083a866703358127612c60ffc0fff039901cd90e5284fe027e013e81c9c8e5743962697816be8b5e42cb069b80b1419ff0e6308d74d1501860115e14c30d31066e008ca847542908198522e6311e0cc098464657034f88464373d348c1baa0b628c9f432b21940195c0cd60693857cc306e2dde18de85f53173065219f5040042d8a327c0d2012090815095713cd05b245fda2fe90b8862b20d480d4e06eb837dc1bdc46da23aa37ea0d4806d403730373cc5fc10f817dc158621c41a2a0c28a3ff80a78175f48bda335919b48535032801954225a8d1e034f042302d14327d22f28650064b818208d34373cd11435380dd4058a16bf05b2435f036581b3c09b704efa13c5174e255e080090e208d5919183142357922d48d4e06d701ba8c60445382a44682534140eb7475b24eb03b041094d0343cf91e6c93ac0f3509a60cfd045381ecc85340a9107894783214d0182c4dca0a98057c157f04250bd6a335919b48650032a8327c0cc20cbf306118984c24069e84278f1b8314984c852da1a9036a42c683b2c16c90b8a05c40c8119e5431499da8ce186288c75185a82d8a14e421c410bd48eca14d40cac91f64657030b88a7c6130c4c437591a9e36be080088d74212827b82ee41938467da19f919fe86804328019480caa0cae03308333c1a0e0cbf066d866dc23ac1b580dd20a5b463f85ae86a70dee8328a19510ca40655068d01a24c12c13d4c15c247808ca84664225023f811f6040a441b19ac8bc3040083748b5f8457040a82d8a12c9096289a7049da14d40b802aba08008a7602ad21064083004b2451f84658314264c514b68c3a2785184c4c0a1858846ba1d61315205a40cb6a33ed0cfc8cff4328019480caa0c9f0330819b8199e06710683832fc298604754c15824781e0e8466428b01128112c08fe023f023ec1e0c87894557216280a6a0b5f449d03759307a0d4f03c0a36bc142c296e11ae98cb0c4c2327d0ca28ca64bb9247d90ca0065206538211c19760d06069d032e80d0a0d1f0663011d5123c19550783a6050c9ac235d0b628ffe04e701458117404590463a225811fc08fb03c4a2ab90b14053502a204d0116ee886e05cb018500b4240f60c1024ea0c508c6f461d062e530ba8be60a8511e430a3084f0eb1192523e10c4f46532615c8fb45dc8c6841ac51acc86a40353035581aec0d9606cf037dc1bfe06d60c900a5b8627a185826088c674be018328200a18a113cc84f144dba44cd0a1804200637a62e50bec21fe0b628c4f42f4818e8192e0624469d21a790ca00655064f81a4019fe18320afa0b7782d8a313d0ffc18f7467da19f919fe86500329019541a7e0d2f034f0319d31d62f5e31e88a760423854982d8a313d30c8185146532329c0d4218e34633a2dfc9bdc29d8c28c33ed0ca00690069f82ddd0c28319e080085b14627a10292c661852465322ddd194e061430ab05b24314219180ba22fbe0b6498d105f7a1744c2ec62f031441001229c47c60b482d7a23ec11e2312b040043482349d0ca00cae067d81958081491e4053b062543ac444f052dc296d16bc989d16bf064630bb060d0c49163316ef06284637a4128324c313d0c488d3a469da19400ca40d3f06a3818f0633c325c8d3418a115340c7e0bdd05390871061a90a928c2e08fb14c3820024319155c8a760a4e8d068a4e8670863f9896832801948193e067e0a618478cc28c162859dc530c2a4c3ff80d080d1e034b0157117368c2e0b430628459302c9c5af41ff80ad20acf1f77066a0673012a44cb4235d189e8b1f02c903a5c0aaa98631a0d08d74627a1400140c074103c8225fd30c619c2170e8624434a232580ca00d370c3307fe07ff03fb821803fbe194e1a86308e618a145c31be234206090627a44109be434e90ca04f520b6290e208b8261450a6a41aa0b048b0642c50ad78c28261310c2c478a0c2c0ca703508c678637a2d1c324c47d8081410020a9285464a61a14d492b46088627c10d44c3c22e8246432fd0caa33fe0a724496189e8cbb433021940195c0690069f834f8c0dc195465fc130112fe84d2096d04b24258a269c49dc269c126c259a1ffc0f57427b18248837840088c705b1846ba109430560475422a13e482002247808ca84560815091e0225046682b5057a87ff05e2c7abc33ed19fe8650032a81a401a7e069e0c0a0c6787ff05d787abc269c12cc84b2449b120882d8a325c188e8624461790ad82d922a680db80dbb06eb81530157c85400b7d0b5f4c00a373d08ec0519035217e58200a16c916be8dcf437521a901a9c0d5606eb837fc1abc0dee02df2110917cc083b05fda1101173c05180c930ad60add0a5b4bc197b3841384c184330556821c01160be3414d4904416c91bae0dff0825016f916be8be60375219251a9c0b9e06f70bfb835306b58be909fe8314214640c90047c499d0b5f84fd1364836a236bd0d480d4f0825037585afc2b1853f4431c998c359c1bfe179308f90400464f832bc08148a7621270827098906a146538ca6820021ff8193e0684034c010290be40a760ab9048c42c1221dc8b3c37681bec10940c4d04a10989113e0dfd0827080309a604a384b282d8a2838134e049a0b9024cad24088cdb42a9032b82f38068005bba14e88114527434a410010d208d274328032b819f606560811229d8205416a4324c335919ae8650032901a401a7e06952f050ffe0baf021387634325c0c1018922ebe102a14b68d66435306d682d8a16c9189e862842f402f6817b605be4637a17280c820b774633a24dc0a6a0c17170f05b1464fa19590ca00cae067d8349c0a948549429a814e85bbc2058200c1bf91a9e35ba134e049a29e90bd605138c6782140fb784d311458200216c51ffc08be0b3305c59141e044a048f011991976865e465fa19400ca40655064f8339c0d200676066d033fc2e4007964b9d05ccd081497290b0582ddd2be607a145f7010a00fc494f51f6f040047ff015880acc056803f1247c47dbc1001081485b14b9485b4c16ee89370258a26fd094c26da1bae8dda435201a981ab406b5023e2247c08685c7a134e049a12cd0ffe0221210a010f40fb743f1229d8158c15260b628ffe0a8c857a82a3407964b4305a642d72970405bba57cc2da687a146eba37690d4806a62d19040042d8a313d0ffc0ffe07ff824dc12cc84b1451f828dc147604a6020c820d808380465465da1979197c8cbf432801948194e065503308199819ce0d3f032c819d81a0e068e0687033fc202e848844db0219809c0860c05bf81704182e05480633a1664167e0ac7155d05b247ff017282be6094f02df21e8509628bda024c85af90d480d6706fb811f120260434048f810f017f4923b088506c5037a02fe90a5004340989040042d8a16c92d400b7742e501029194c8ca706630405d0908047c46b3a1ad51adc86a403530353c0de80dda037f016f920260bda17f5093704b3214800800860a03122527469d416c51ffc168305bba24dc2c16896646eba3769134c06a4035301e851ab406b5023e2247c08780434088508d74349258acb19c3ff82be607a145f701f892cf684280b060fb7820023ff82bfc040a47dba3299194e0cc6080ba121008f88d67435aa35b90d4806a606a781bd01bb406fe081296178200216c50b648ffe023b023e80922151903cb210d40a1a15ea0af1a564c2c2c0fb74812858c82c66151a0b0582ddd0b9405be45ed01029193e8ca643280329c19760d3a06630405d091c0466444b81fa1162c163a4325058e4096285cc188f14ba0bfd09be0c49065003290339c0cec09b6137f104d080108d742d8a54682c16162805bba1a492ab08ca70247118982d923ff80b94094f0af9816f9096287a145ed01264298c86c5436321a900d4a0df7037a8404ca60c3ff82c06951a0b0585494096489a603d0a2fb80fc48ac62af505b247ff02df8126e05be44b3217d0134c1e860b6495ef0aff016f916fc57c60800949d07ff0335819f615f303d0a2fb80fc48ac6029d054984d3012942594100120d616c61ffc05ca05f3854b9158c1f8a08008ffe02b1015980ad007e24ac00fb78200a16c91ffc15c64809a37dd1bf48dfb435201a981a9c0d5a0362837680d880442421403edd104e14c64260a2f6812de85be443d817280fc48ac60abd152e8200a16c90c508ffe0ac9855dc17f686f4437aa1bd91bdc8def435201a940d4c0d4e06a781b080d900d9606cf037781bee0dff035c01b180de406d106d70357c085009b7022123edd10dc082604138241d298c84c142f402f6817b6096f4266026680b7c8c6f4a4b01728186e543e0800840147ff0375d1bb486a40353035680d8a0d870221210a01f6e88270260a25bd10f607e24563055e82a5c840a429d0327d20a0152623c88cfb4a898cff8200a3ff8204a0fb74ab682fe90dea86a503630209ca63416c50b6485e802e2016f90b940b9f0aa0a54682aa08a3f02900556016ee860a049b814d40c488b87469da194834ac1a410d2486500653832ec198c0465445390178200216c529e884b2449b820d816ee8690434921940194e0cbb066301195091c405e080085b147ff054b9158c07e24a9aa21ec0f4289a60a7a224dc835c2a6808848d5a435201b701b76054c0ac1040042d8a1029193e86564328032b819f60d2725f105b147ff0253c09480b7743d0a1a4117dc065003f1233eca7ac523c2004269c093414c544b32335919b48650032a81984197e4f9a080085b1431423ff829aa850d05ed831bd29e614f4424c824dc09828b7744b7a1a411a4e85180328032b809a08cfb032b021ec081487e2456311e48a6f896687ff02698147e0a3703d0a503814b684d04324a27f910dc059e04f3a229808ca8cbb4328019840ccc0488202f05b1466b2335d0ca00652034801a5416ee860a029a8b87831423ff81534079642f72269c09340638050f018f812cc93ae4483a305808a41fa20a1a1312134e049a294104004423840a8314247f40bec31be091c119a091c04654453840a837a21bd50dec8dee46f7a1a900d4a06a606a70353c0d840d9606cf0369c1bae0df706ff81ae00d8c06e206e701be00da20dae06af826dca4e4100112cc8cd6432813d387ff01088109e0f174214051ac7dbc10011ffc148803cb2269c09340966466b233690ca00655064f81984197e4f9e0b64862843ff03ff8098284c444b7a13301336063e05ed0131410f60c6f42df21f890c8205ca030d01751158c0649429c016780a928cfb432801a100d30414a080285b2431423ff815340c3e09fc0162428608a4704ff227380828041204130209c120e84424a1c031bd167486410a2381e59098284c444b7a133013360bda0309016f90aea861c04f3a2be8324c313d141c09a7024d0259919ac8cd743280194819ce0d3f033b026d818ce860809c1062847ff018e00c7c04c403cb225b8134e508e0c508ffe052da1440281c0c6f431c050580f68851504b781e85134c040147ff01048104c08270483a13040b38079643f421268182c13ae12cd09ce028d23ff80b12135c03f1221ec10ce110a189e8ffe0320828b80a3007b443d0a2698128e04b2466b219b10ca00ca70330834fc0cf410174633a1238192e05080a45040047ff014340f2c89a7024d0259919ac8cda4214019400caa0fb7464f81984197e058902052405d114e048e08cb05b245fda2fe90c9285c4061b85be82fa82af90afc19260b62861604eba1885129c43220c2c319e08008c9f081505b1467da19f919fe86804328019480caa0cae0348034fc0d2a069e066d8497c5bbc4edc314431fc637c18a10c9005150637a11010c7c055e17f5062845038141052dc1ac51acc86a40353037dc0dd206f6082c0b5f8206040189c10c4f85a38c6f860b13a9860b02c380a684dea189e862847ff816c11b9e86e8437521a900d4a0d4e06eb837dc0d7006e206ff037b818de8638099c01ca9271e0731460b02c380a684e0e089c138c120f0b8f0bfd040142d9218a1082a0576463d0307817f493320bfd1223466b233690ca00655069f81a7818ce8c960c4912f626e50fff0427010a872fc43ec5bbc319d0cf086520d410c4f49b3046840c488c960633a34fd0d428650065381a280d1048ba1a7492321a7707fe07ff8108808d40468023484d6c109c1cda158c4c3e1ffe042a09aba2138737c10051ffc0fff099ca20ec084c07250727839681cb6072e03990399d0e6807350737038180e52872c472ba397d176c129a05afa373d0d480d6706bb0123023e441746e7c213897ac16c917b6064045fd217f90b8a05ce0b7d05b1434801a5816ee8c2f029d128885070269c09340966466b2335d0ca006520337019c4096c25ee134e049a05eb025990c78912f19af05b242e804ac82d8a1ff80a6a0a8705bba1a450ca40685034c9052820024c11192e06080312234e90d3c8650032a8327c19fe47c60b628c4f48f821858185e0c67469fa1a850ca00ca7067d81a480a94853516ef06182517040142d9218a11ffc0fff03928393c1cb40e5b039701cc81cce8734039a839b81c0c072943962395d1cbe8bb6094e21a901aac0d6706bb01b080db00dbf06e38375c1bee0dff023e2104808280827024204a6816be848c437421ba910dc06a506a701b180dc40dee095d210f8254a0c6f42fb0192517f68bfa45cf017102df43ffc12de0e56426082698128e05110395212c9141c049a066b2335d0ca006520330819c80ce2104444cb210c88c2c3ffc0e60887f48fa02b1823fa916547ff81658936c373c16be927d02d2047c82d922f680bfc8b8e098505b1464fa19590ca00cae066b0349c0960893716ef0c16029a0467c623425385cdc4060349418a10d6a8d6e43530353c1bb406fe08128413c2ff418a11ffe0d6746b721a901a9e0dcf037f02d7d0b60903205a3816580e608c6f4563016680e628534058703058245a48e6189e8c2f05cda275d17be0a3a0633a1820310c313d0c14093705c3a25990bd205200633a1858310c16c50cac91f64657030bc8a7c10010b628c4f467d81a5023c805464205214e8194c865648fb2329c195c061603508349c18ce8b774304031dc126e2e1e1abe8d4f1bdf04004205229d823c890d1067da19f90ca0065206878345815ac2b6e189e8c9f4653247d90ca00ca7030b034e80d4211a118cf040044d381268096084a6020524821193e85ea05c3a194034a4100111ae88870222811180e948e7b429a02c38182c0a0e02b7213851a2e8cae19dd0a7a16ef040042d8a1298129c41ae19ac8cd74328019480cdc067120cf118819ad05b245fda17f90be842ae182c05342395059a18df0c9f48da91ec82d92459c2396150a23c8102a080091e208f201029189e8c9f465321940194e0d3a035091db864b0c678212029d82a4c313d19f68cff4328019541a7e069e0633a3258623c1001158c05390837854983530dda85fda17f917b60bda0637a2f982df42f7c5bbc1a906e7c1668825417485fdc100111ae91b208e08470808ea888702230ade859791ba8345234590ca00652069f834ec8d64325889d4305808982b7e0950275e0a42311e2180460a0ca00c97069d0c478330a19910ca00cae069d01a882342424a193e917943280325c181e0d3a0c4906d403730373c22dc296e192e0c0f0c490400469d21a790ca00655064f833fc8c8c100119ac8cdb4328032b8193e068008bd840a87ff02c683bcc435d16ee8cfb4328069086538331823ac1940330c336d195c1a0220a613021ffc0b1a0fd105b24314217f917f68be702fa90ac88b90cd78212014f02a44327d194c86500653834e80d42424a0ca034ea0ca419c60a982afe158c05390a8d0628454d02d7d22882d7a15340d5b48a18d5e82d922e7c2a1416c90b048aff45cf02b5d0b7c85c50aed05b2431422a680bfc8bfb463f031bd0bdc8a1f45f301918171e04e444ab8279826e4349c5bbc100119f686804328032b8193e0cdb020521090094812ca18fe41da0d4a0d4e06e701ba816762d7a1a9e0d6e08f90c7f16bd04810b610c9718cf05b245fda158117f485c405cf85e0852da12310a18412a0b882fea0ca4351e21141ba60b6284f80457043e9185c0b774348a41ec693413e0108e10e20a9305b14328a19510cac8652032a832b81a3406890693815a816ee8c2e0af10847045704658200216c521c40548442381029193e8ca6432b21940194e0cae069d01a841a4e42ca0b628d3f4350a1940194e0694034902ddd0bd42e1e0bd218f215ec85b1468d243a90ca405d802eb01a445bbc1ff821dc89af026c8f1b83ff03ffc0e6c84d80e53068c468d219400ca40d3a035004249192e311e0b628c4f467da33fd0ca006550348034fc0d3c1092431510b18200216c50a8c8a8e42ed01090835c16c5189e90bd42a322ffc0c000cff46232195434f418285bbc194066b42ab90a8c8d074329067e84b784c1882e847c82d922ee8177c16fa0b628bb604f78151919f68cff4328019540d200d3f034f04249192e0c474312230b8181c2dde18de85ec0b7d0c8f14b705b14627a18a116fc05ec05ed02ddd18de8f26434821a490c8206500653835180d420c6745970303c192e050a0c79107d0b6504a6107505b14627a423018ce8bff03000c46864b01854623c1a986b3416c50d08868543280194819f6069102a3217580bb02dde18f40b8f0bdd0bbb05db85be8329019541a34068902b5057982c70b3b86eba37690d4806a606e7841705af4109020542fe917f685c40bdd040a45bba1959195c349e096c25ea129e102a0b64862842f2817985fd4235d0ffc07c503f8847583520d67831421ad41bf440aa166e31be0b6085fe45fda18f8191c31be17bc41160be41572126c25ee0ca033ee0c7c31be0cac102a1a4e840a4657065683142359c1bee047c45a70c6f82f40bfa846ba3ffc1cb4073208eb048208f90535029d103b82ae22a6c55d4235d0b629035023aa1fb81fcc2dde0b6287c207c70b77858d02d185afc18a116bc8abe455fa17d410f40c6f459b847c846ba1ef00fc011d60b6485de02ee05be85630a8f82002235d0ffc07c503ea01fc40814847546532329c6634235d1ffc07c007ed0475831421ff81ffc100807f703fbd0ff207c107ed81930193631be0c5087fe064d01938193c0ffb03e301fc81fec31be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15997 20092 == pos 2 ||| neg 32 ||| neg 38 ||| neg 60 ||| neg 66 ||| neg 68 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 60 ||| neg 66 ||| neg 68 ||| neg 77 ||| neg 96 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15997 20092 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 21] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩, ⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), ⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 46, 54] (by decide)), (m.upC 38 0 [36, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 28] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩, ⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 2 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩, ⟨(m.bitC 13 1 3 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 14 1 4 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 22 1 4 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩, ⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩, ⟨(m.bitC 38 1 3 (by decide)), ⟨(m.bitC 38 1 4 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.bitC 62 1 2 (by decide))⟩, ⟨(m.bitC 62 1 4 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 1 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 26 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩, ⟨(m.pairC 41 0 52 1 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 60 ||| neg 66 ||| neg 68 ||| neg 77 ||| neg 96 ||| neg 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 121, 133, 137, 155, 193, 215] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| neg 60 ||| neg 66 ||| neg 68 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 4 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 137 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 215).testBit k = false
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb4, hb65, hb77, hb121, hb133, hb137, hb155, hb193, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : assign p 68 = true := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b2 b32 b38 b60 b66 b68 b77 b96 b107

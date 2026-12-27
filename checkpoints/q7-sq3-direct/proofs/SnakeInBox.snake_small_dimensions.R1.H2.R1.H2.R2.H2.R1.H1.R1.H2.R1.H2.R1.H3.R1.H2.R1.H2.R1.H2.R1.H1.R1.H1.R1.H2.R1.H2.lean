import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 2348867587)) (.fork (leaf 2348900355) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 37935634358277) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 114908697059469) (.fork (leaf 88520417976457) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 114909770817673)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 48932092846101) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 26940786663433) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508519) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67623924949019) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750395977)) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348809)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 143871470702081848601379020)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107217)) (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 17114816755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))) (.fork (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4260185) (leaf 4243805)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4424073)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4522389) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4555173) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4522429) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (.fork (leaf 4538821) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11275427880))) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 11543601196) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 11677818926)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 131953475846196))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 131953610063926) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ef40eff0a9ba1fa88a168729073501d1228441d580fd80f9a8a0f073a07bd81ce40fd207e8226e81e001d5c0fda07eb113dc0a6c8fff62572315c0cb444af0fc50f9b056d913cd0b0512c614dc89df029b23ffd895c865a2274228ac89d2859286b50f9b89670f9b227203c9987810ab20a6c8fff62572315c0cb405920583442c829b23ffd094a0a7e02a00454919cc8674465f019880cf80cfe0697819841aac0eae029b229b91ffec4ae462b819681f360fda07eb01e001db689df225e81e5181983e560fc5053647ffb12b90cb40f9b225483edd160e40a01f67c4b187dba2c1c14dcc4250fc5409e812b053647ffaf9700e7244a62a6f0fff5aae22d5e221d10ed158c0fdb4537232ec0fd20780029b23ffd6a40894604a3812900a840a7e02a003f581fb40f7b03ab03de80fd40f9b0537311e51db68a3b223f029b913be37004f582386d0d800dae2240111f56aced79e0802aafe121d0b1e07cd03bfc0fd007ec884d0fff585a0c51488b6077203a4039581dac076e03b32454917be1e6f06732339d0ce8b700476d232f80cc00662058f016007d248d2f0353019b81a8c06a102c236498a5081fa00fd8115246732339d0ce88cbe0330019881a5e06a60337035180d423700458f016581f34079447e7a1610683895eb6c93040042d82c58c6a941a0b1aa40266958c8266e0f0007e907eda29b91976442e221803f681f360edb57ea0fb783dc83e3e215c737d160e3efa15b7109214dc87c947bb232ec17bcd1ca6d3c121a13bf02820800853642d8310090810095604ab81cb01d2c0ef7078311051143e05160515910043ba502801df4c3534217103300ee88bc70266233f90d008681465f01988198e0d6e06a7835ac2f7b02921f351002879305661f36090e429b218d9870e8a1f028b028ac0a28051203ca30f2d0b380b3a073d83ad812360ede43d621ed182b884014537216c51ffe84a9021f0160086fc0fbb4aa310e8033e212004b4a104f1877c06e646e7a1314875486c006c382aa80da20411445d223a815d4060c4305215180bb25d4e865ac36e21e030f180e9103320802890e42f810331117c08bf857f17bd075540cc82d8a1c110e0a8706436001b081b0e0e1b06e701c000e3006e20268a134971d219c204bb22e191554438415ad040142d8a2bad0aec8bf6022602e19825e041142b00ad68200a29b90b628d7f4360a1b190d8006c206c70367c0dcc070406cd81c40871011a94268a1349152e413f022e22e19085409871157438614dd07e986f9054a028d41568537216c5177405da08c82152860bc11383bc4b0b686d8437021b990dd581988eaa61974359879330cc61acd0dc41d35028210ff0d661cb6c32d58ff221fe19650d710e74436607dbb0d65085cbfb620acac86070da1c41306806c006c70367c0d8c0eae5e21340007dbb0d007ffc3f581d5c07390a9bb0d4c0f00e43618ae0eff219d81e001f36434c6198433e87ffb0cf915b6433f21a290c7d0b003ede0a6c8fff43cca1f811456058085450fda81410fff43f122bfe042c2bf8160e0b06204290b381f6c87e603e610ab064223c9e085d0cbe1fb503322f7b05062f7b0a4a85250c7e0802890e47ff01038103c044502230247c0920074003a121d14862a396e0802890e618121114088c074017f410c241cacc3144e95b1db829b2396d145642b42166abfe11b3e86c0070d84158638039ba82b042cd4737241591c3686c006cf9e3987eb01005121c8536453730b91143e05160515814500a2442e86175222f8117e0e9a474da1d3913bc1d8646d7301510d800e1b3ac3314521560794853721d202db889de82b30eae05372277c859ac2ac02ef1028057dc1f79216783c9981460630462fb0b440fb8b725423d0dcb5cd0c3ffd168cfc5663801e52810a3bfa1f360401448730b01088a0446048f812400e5241ce4583078e53a5667f21d5d0ada160c1d8846d721b610d800d87070d81c880e32554e1ef607e98557065e4330a1991197c0662033281a981acf0a96131f05661f3407e8215390a843f142b6c1dff02160d700d570d06c0a4a05cb1c0853722c18705c854602a401528152e10194b8f8391d0e488d8706c7036181b74674a085c0a6e4635a3ff885088c1a031d031d81d0c074403b081fe41fee89de82b90ffe2110226788478c2402138a1cc41ccc0e9f03e083e1d0f8c05f00eb0a1ee90e20b14706c707dac3b4c3ff81f34426103fe01d040e840ebe03c403f9c1fdc0fef2131a47ed2002b2361ffc41411f7f05f0212d9095d0e64075007c7c249822101cb01cf40e7f82f54252439401cf01cfc0e8752d1424d474b01d681d740ebb82eb4249478b03fac0ff105ca848687f207dd27585638a9f6c0e21415c42f901e1a0b043ffd0b2441b442f80fb787ffb073884024224211a2164883b085f083690f9a211501fa8841242282115a3a581d56bf131d55043e83c70ac602f841e8820021219080c091683d50ffe07c3a17c083b1077a14dc8ffe20e39073884024216474f83e1d0f8c09de83f7420f439403a581d4c075a075d10568755c10f884040f9a18a2907cd0ff00ffe074383c581fd607fc43f32e8ae036d07e07ffc14780e64077903dc03dfc0f85056e1ffe843e20f9a2c9c0b2015290ab4a3b7e04dd07c510ff077a0800848647cd107a5080c0916039f10214737c21fe0f1c3ff80f100fe707f71020c7e543ff83fd8416120ac8d4ec3b8c1cc40ef00f6e03e003ddd7e2e1eea1ffe859202c801f281f74073603dd01f781df43ec91f6d04420396039981cd40e7a073f9056839c429b91ffe8f7b20d9a1648164e41b444ef106d8837441b8558aa11007374ac6108803aaa1fac07e9836b398f1dcd41032ba53ab758f50a6e47ff106a508840728039e039f80e828e8704ef40cc87ff106740f100f8707d583f9c1fdc0ffe20cf01dc510fed4ee8282eade14dc89de20b8906181f34418242cc839e80eb4078203f883fac348ec10303532353d1f748cbe0331019780d5206990ebcac0f873303a7c1efc07c681990f9a20bea39fc1d7407f882b941794396021fc828239ba82ec8e96078b415c843f905c882b8c1411d5541410fc105f203a003aec0f0c07c107d381fc882c68d7f4360038bc2d1e858220a08fbe88fd857586a041dc21ffe85f007df2164a0a0c3dee0acc1ef1813d02160fd304960a6c85168285040142d8a35fd0d8c982443600363817f60bf6037001b981bfe0e2f038802e19182e8bb602ed013413ad62b5a158d02f657dc1d79814f05b145fb02e78575c14d90b628514028901eb10f68bafb4b4a03739170c86c205fb01550ef5c10050b628dff470321b001b1c0d7f070d81ba463b810461f34410f458f01fa8814285f0077f814d91ffeb90d462b81968164e15d24941229b90a38411103f60eee03f1416085f6cdc2e0a6c8fff6079904047d96390d462b83bfc0fd44104456dc06da06607e288fda57297f0414d91ffebeca432d102510cc4067406a782d7916bec0f520660fcb8243269547ffc14d90b608c6b47ffa2b18819840e642dd018e47d948fcb462b81969f89c14d91ffe87ea206aa11e87d9640bc462b90370810a1f8a08008404020281df925d4b7020433c08a829b23ffd815c8c57032d03bfc810a0eda4fbcb53585372a5a03cde854602a401528152e10194b8f8391d0e488d8706c7036181b74a99a8172d4d6811c35201f998fce832f219850cc88cbe0331019940d4c0d67035c0355c3af30292811c352007fd8dd2d3fac0ee7592faade95f707de45674b03e6e3218c21ace9bad1ad515d2721b2b33564338bf87ffa315c0b20f2062a58152f0ab30b1d80ed207727d9315eb810b05b04635a306c0c1c0b6702db125087ff012a80f10b5201e350d4f433101a6463a40eff7f033f8103c003ff880da074103a101d781d7c07c403eb01fd07f6016c00b0b07fcc59663e584b22af94c0f3086a65f2b032f87f281dc60e7405364537216c50c6cbfbb44c7827780eac405542e0819040c840e8703b105b002c2c1ff316598f9612c8abe560353300b877343aba027436b90db286c003628386c0dd0e6ca0b628636601ea1700190c0c87073f0f9587c9c16c00b0b07fcc59663e584b22a1dc17f2a1a9a1f3607e907bd814d9805a07361f2b05b002c2c1ff316598f9612c8a876c435321459fcac17c0805407397d9305365b99059107f784001450f814f814ee0516028a058650e541ff30b22ae8fc65108d4e4331019800d420d470687035dc774805840200216c11ffe8b07043f8f964168c169807672162916ec8aba02fc010253bc0044809b33fcb0b22ae8fc65108d4e4331019800d420d47033501a701aee05841fec814d90b608c6b47ffa5a6016ecba4a5dd2230e859720522063d218c10b3c06480527014980b8c0574444702c1c45c01d46022528c79082489460a6c8a6e42d8231ad145e051a0b4c02dd97494bba4461d030fc18f485241e9d0400424322218110e04440403016c118d68fff45a302d790d4c8cbe069f035b968fc1ce5f2b4febd7f6407391fd8222ec1d3c075203ac81d71fd4c3a1c0ec03bba7cb10e9a079781e580f32079103c9014d90e723f825b99059107f3a8a1f028b028ac0a2805121db516dc9fc90fe0c3fe62cb30b22aeee80d4c8766465f0339859ecb16a14dcbf831d4ba591577740a3603532e2411e3c8cbe061f8e1c918bcba4a030a2cc39b8c074c83ab3ec9856301ce40a6cbf3b5fa38fd2114560bc707bd010010a6c85b04635a3ffd7e968c1b060f818e81d7e0b6702db05db1303a0d67435a235a91ad686b6465f019800cc40cc70332819780cd80cfa03470353c0d34067218b182d7d2ec8056942b422cf80aa20409446382138371884cc429e013b0d1ecdcd90eb03eec348f3f3f7e89077a078383c5db9ac3ff81fee075e07c383f9db9d4fb307d94352003e4374987ff0fc5c7e6a877a07c3ad4803e441e002a6ebecc1a900fb281d8c3ec64ff98e8fc651096454b1e019880d4c8d4e43508351c197c06600673034f80d38351d4200212190b608c6b47ffa2d180ab0fb9e18ae07567e272cb94a598b5e9f77a16187dc43efe02d823ffd168c055805af21a991a9e8cbe033101a800d4406a9034c875e40aca855002c22cdf82002121918d6859a059b8691d3fbc86a646a7232f80cc0065e034e079b568e0c73a0fd80f7a03f43e588353232f80cbc06a918b1965282c201629162c84221934840982d8231ad1ffe8c1b03070307816ce05b607efa57ac0b200b4605af21a991a9e8cbe033101a8836f649427cb085900af5bbba9a9007f6832d390d9a900ffb829b23ffd0cb4f962121c8a6e47ff0fae5091c091e075d83af91d8e8eaf474d232ec1474d55614dc8ffe1f2f0fa9d1dec0784078781e250f180781478dabfb01dd4876545ef82778616805966e010ffe1f4901ff00e8407c403eb01fd01fde0ffa47ef21e610ee2b0b402cb0fa5c6a68e66614dc8a970e8ea391d3ee4e3ae0fd2390d4487229b90c6c894618a28f9ed147e0520073381ee41f0c0f8f03e4a1da90f7c8791585a032ec17be0596021f31b385372f9cd1f5407d803ed23e7961680cbb6acf0fd607eda29b961680cbb1f3581e646ace3caa0b62863645ef8f97d0c20061103a281fc11dcc8c6642cb010f8a854d59c7e7c14d91ffe84a503c00e434a9bc12d9d214315c7902f956796e29ba0e743e512a6f0a1f1dde2c9785372277c1facf92a0a6c8a1f028b0eef03b843e6c79708ac605838f3e07a1a07800200a14d91ffebe2d4217021fc10ee086e03b325fc00f2c079903c883a68094a11e60208a2bfc3bfc16c00ff9886f03c74f69c7b4c8fda03f481e511d5c05365f122145876dcf8011c36870e470f21c410d8006c206c3836381b3e06e00373038bc0dc806dc036303dec08028a6e42d8af6dc45c0b5440b938305d0c18851a051781171117485da042b0ac71107404d04273098e87e7a16c5157e0abe05c32f6e01ef60edb429b229b91ffe84a51ef0214681eac95eb09752dc08596616160b6001a991a9c8cbe0330033981a2e0d6e035f033b80d1c0d777b510401429b229b90c6c91a94c4d81b000822b43d06cd036d80e2c0722025d05c9c09a48dcf46c381b440df00719022e222e9182e860c48548223817dc06044455a32781956049808de815310a440f47479d257ac13ac48a61ef604014537215180a90054a054b840653a8c971f0723a5e9908b88d87041d021588e34f2cda9cc17c03ca41fa41d5c0fda03ca2f48d0d800d7f06db0371c1c3607220200a29b90b62bd4d42a481528145e051a07bd8f5d508143d81056b22aac1076083f05c3222e90da28da646c3836381b9e0e36026822ed860bc10050b62870147032361c1b1c06d1038c81ba4117490a9158f0c178200a10457ac80ad6438021c051c0c86c206c3836380dc206d1038c81ba45f0e045c558e1d5a82d8af558170c8aae4263037d91bf486c206c701b401b9c0dc617c3825d8268416c5173c05cc0ead2757c0e32845c46c38373ceb243dec08029727080c8f4f17a840ad6441d820fc1174a21d09a5070147032361c1b1c0719037491b38200a10457a600ad64380a38191b0e0d8e036881ba408b8842a232105b15e9502ab9170c8df64a672ba68200a16c50b980b9e0eaf875a908541172080285b146cf81b981bfe0e2f056b2f46009a4883f05cf3d0f8200a29b90b62854902a5022e90c18883b02e601be81bfed0860a6c8a2b1e7d03b6d79f8acaf4978219790cc28664465f019880cca0d67035c0355c341af2861ffe8aff595b05365b350fff8537211e80952087e1e63a287c0a380a36028c01e0079a40fff5e71a1e590f5887b45ccd8454815fe16160d06b8729e6b2f35522a486744675a19880cca0d560f01add450d742af81b9e0f4e83c8bc2587ffa2bfc702e3d5a0802890e445f022fc091c091e03b10205812340eaf4595bc138200a24397976881f045f022fc091c091e03b10205812343c12090307e903c003deddde41e01e5b41471dde41fa4793ebca41f6f0486429b216c118d6acc0048bab41c18be8c5e5d250185016ec8c7a42e8814c197c43ffd0b023c8574570c5f565886309e4883dec6e920edb5e43229b91ffe8a1f028e028d871208f26478f21605c4ec14d914fc115247bd83ffd1f6e85811d4d8e8a41db6b89007573bbc829b23ffd094a1ff363b30fff458f01648164e0aff07eb014d914dc8fff5e01225180a740a7e02a00454916ac0ce64673a19d119d68cbe0330019880cca0cfe06b3835d80d200d7e06ab01ae8788ebc545e2a8f14c786a0f96075503dd81f760efb03ee23c990a38e64e786a39ba786a7f5a14dcbc3507cb03aa81eec0fbb077d81f71732685180bf22f0d83d8c29b91ffc0742075f01e240f8807d603fa03f790ee2b993428e028d80a30079847ada3da96e8ef0c214dc89df058381ce80fd2f0b60b608c6b5e0f377b9e15a21f89414f08825048f7b03c003e6c1d5c0a6e5ddc214703ca468341ef6128247cdbc1c861501851c12c1005121cbc0b440f822f8117e0762040b024682a9a8daf436c2df040d840d8706cb01b457f1429b90f003bbc451b014601eac8f665ba38e42c31741e001f36153749412eac8228a07e905372efd50a380eae07bd81ce9ddc43ab80e740fda07dba3dec14dcbbbc450f815240a940a36028c0ef380a6c8fff47e7a1e511ecc8f5647a3ae23113ae0977052d026ac70e2b31f02d3011480b5c92f242cf0e0bd197c06011c2e241f5341a9e4e0d1505365de103d9d1e548f575bd00eef81e7684ec05230257c6fcce1f20f288f5645838e2356a881056680d047a07eb3bb8829b228add22414d91ffebab1453f029dc1456051402890eda9158c058102c90e8ad2c2c1ff30b60010b8628a1d791dd195379d2805b083ca2eddc1fb4118e09752ace81a9c866006af83d591ecc890e4537218d91f9e84761cff230dc0c540629062daedfd3ac28e1b470f21b001b0e0dae06f701b701c8e0481480c81915119c052939a905b1431b25a50170c8b87025c830bd2f4c42aa747e2aca4b22a19881a9c86a106a3819801aee058402d825a60749e6dee75e885861d5a054dd628a07944200a29b90b6286365d99218400c2405bc02df018f818fe07e047b5a1eb90be004a9058386d34767c86e646e72373d0dd086c003610361c0d8a0d7f06db01bc01c5406d1036c8d3f108b888ba42a404244cecc75d9232084d246bfa1b05098404b6036001b083cba0e2e0302060a87ffa16a4762607a943d8aec853ac28e1b470f21c410d800d8706c7036b80e1406dc03633b1587ffa16a42d2839b24a4b81b990dd086c00362835fc1b6c0e17088182cbd7d7c29b90be03b0707a7212a4160e1b4d159e05aec313614971d7e2b3087b325a507364949703732373d0d800d8706db01c6422060b072d5f04014268a134975ea84c4025c1002989e85b187ff0ead075c807fc07ef23efd0f308f5b47b5211d8165615411cc585468591a399f55c10a6e5d6c21fc10fc0879947b5a11d80be00b2b04ef055042a3475da628a3aba47dba17c0758c0f5747b3a5a507364949703732373d0d800d8706db01c64220637a02d5f0b2b0aa08e62c2f3484d15c8ca440d0db88d8706c3067ac337c3d3a1e548f264595b99987ff03efd08801e6210fc168a1e4d087e2ba50fff5d170eab50b203f3e1ffeba9942c083f3d747e3aa048a9233990ce88cbe03310359c1aacea7a2c2c16c00ebc8317d597218c20a6cb9826a0d0fda07e7a57ac747e3a441cc68c51474c416160b600ab292c8a86620353235390d420d470357032f80cc00584067301a701aee3a4e4243216c118d68fff461d0187859720c7a45bb218c10b3c3a4942e2017180bbc1c8f0291015d1122e888e024c01e511ffc0fd7560f829b909521d4612cf8892518f414d90b608a7a08a92339919ce8674465f019800cc40d5a06b3835d81a8c06a106ab01610749c861e1d248b7687ff0317d749416980bcd2d190b610c6b461d0b2e418f48bef6a2f3a3608a93a388eff013495902c7861adc86ba465f019940d4c0ceb08a916458da506835b91419d119d686620332835583c06b751435d2cb982c30e64c1fb4e8761ffe8581735f0ce6433a233ad197c066203328359c1aac06ba0ebc818c16e78317e0a6c8fff5ccf22b180b0239af42170e7ed128c054008a9233990ce88ceb5af7832f80cc4066506978359c0cc20d56035d075e40c608c5f4ecc830dc6e7831450a9ba1005121cb9e40f2935060b0b07fcc2d801d790b17818c118be8c3718a281005121c8a6e47ff012a40f288fd7497521a99197c0d6e10170dcf01eac8f66423b0e70d3ac285e9070da1c391c3c8e1f438821b000d840d870362836381b5c06c8037f01c240db80e0f0363012057302058504670233c0b1c84914208a12800988216e0802890e453725a50292e048144670233c736486e64360035fc1b6c04114248a13100a6460ae0b629190589d84d29cd58454857d896163af305b04673219d1197c06620697819841aac16260ebca0369ccca2cac7dbc13b853743edd1656087e733306744e89aaf88aa08e62c14dc84a91c818e3adcbe43ffd163c05921cc6b98c83f0211003ccc21f87dbc5505cc4c38792388d48a14dc84a91c818d48871d60fda07eb397c82a035f0820022abc0ac285654210162787bd01fb008008486429b229b918d68ffe07ffae5450b340b36059b839dc0eb0078207cf81fc41fce903504ef8e2446ab4394507dd21fd91f8e865a02c9016040b5886a646a7232f80cc0065e069f01aa40d3816525a38010250842d0660fd40536453723ffd2a6e89df1c48840647218865a03ab01ce5c9f41005160c08ba5c808e374089832c2090905365c91a29f80a8011524673219d119d68cbe03310199419fc0d2f06b3819841aac06ba07dba3ffd0b240f9a077f875e46ab80630462fadcf1c4ac3bfc1f34391c47dba3ffd0b240580644705365c89a1449c4ac7584721c04d24268a3d3908ece24a0f289d611c7d0e3841eacb8e8338b35201fb735671fb705b04635a31681854061405bb231e917fecbe21b3e91c15fa30d7f4a8d21b0011d6047406cf836b9bd445e696a8e954204b7035fd0d82951a436001b0811d6047406cf8366c3bf6889a3d1b0722494a913d9646aae086bfa54690d8008eb023a036b8228612161ffc38a807ed0e36c7ebc36b937281b62718438d8458307e2959e0e31c71a838c91e4f0a6e42d8a14702a8235220da6875843aae979a460ba465c268ce0b952d01e521f6e8f3a429b2291809d8e2da160e2b3c03f12ac8130681056470da1c410d800d8e06cf81b1978843ffd0b240bc717f6ac58d0cbc8cbf465f019801ace187303182746c6f64317e1ffe8aff1c468e265713a0fda0a9ba29b90f288fb7428e389187ffa164835761d7970e538901a9103f682a6e879447b327584b4d45468cdf42c1dbdc429b90a3805181e3f0fda1c450e0b07dbc14d914dc8ac60a9ba2c1c6f708f3a428c013b0148c095f07b32df9870e4b7d60635a3ffd5f62b8665c002169818dc059e1c1e05ae8b601d1b8243214d913ae0977052d0e1a1344a9a0d45239802998f8e14c97341001090cb7da1bb50e04c70902fb144cb2245d108ce0620a6c8cfe03488359c132c8a864292013d8700a18ba090c853647ffae04c663e0917459f0291c0b5cb1f64a5db324833b233b90cf28cbe0330019940d520d6e035f035380d680d7b5f390c6b4353235391a9e8cbe0330019880d520d6e06bb831e96e8e06146ef7382218d71a1e163619fd829b23ffd0cb40bc702c90dd253b32454a16ec8c7a4a7e8ca688dea31e908a40d6f435ca1980198e068a03428269882c4bec8204c58582d801a0d1ba80c5f86732339d0ce88ceb465f019800cc4066503530359c1aec0d7e06ab01ae97ce431ad18b40c3b061f0de5863d414d90b608c6b5be68dfbd197c06a906b7031e90a5c0a865058a349917fe066205bb230a9bbdc14d918d6869106b382a190c5c852e06150de7c63d414d918d69a0d4d12a1aa51aac852e065f019881aec06b810140c7a867fadf350cc00d7740510c6b462d030ec187c37975bcb0198818f486bc40510c6b47ffa33f90d00985d465f0198819cc0d6e06a7831e966d67d7a1b5c86d843600361c1c360722038c841582032414e14dc84a9159e054886a441056253d0cbf4330a19910cc00662033281ac80d700d5716588c468200a243914dc84a90242a22e90838092b3bf70b070fb905b046b721ae1197c06620348819841aacdde26f0416c20b608d6e435c232f80cc40ccf067f0346c0cc20d561bc401a001aac1a0d31530b7644b30265912f605050a9a84348340034781aac0b7644b30b4810a0a265a1aac0d6a0d06862e9a8e010010a6c8c6b44cb2105009e804f60204a2a190844052e0284a797863d414d90b608c6b47ffa1979197e86614332232f80cc0066203328359c1afc06b806ab868340c5c861406150538118f48b7642d30296cb4dc3559b8e43ffd15fe1e0149752439101743ff86e503efe1ffe8aff6e6d053642d8231ad1ffeacb1061f030ec16ec8c7a42cf01491690c16c16e4e31ae6e6a350647ff0dc683a0cdccc7dbc395c0e94d41a0e72dcba18d68fff46b3a58e06b541d59a83429b9146c051803d4a746c3d8cd4803f0c30f81876b2d60ed892f018a38fb78b60078052c8a8c5f43532453165cc35a8341a317e6a401d1a5914317e1ffe8b460b2202d79341a06a646a7a32f80cc40d6e06b50780d5972317e08029a1e0d0f8d1f423f6056c456ba13451554645e199ea02c0cd1053647ffa315c6cea36841b728dbd91cae072a4252b520829b23ffd0f0035204252829f80a800edf072b01d200ee40ed603b201da40edc0ed70747b6578200a16c508f436bc5b5f078291cb40e97040b8206816f60b7f1a8b024390c6c887e1ad18db186ae68d8706cb81b441c5607190825822e90c1885fe444f232581256c6be6ae006345b3c818d90e320e47060ba64d0306410056cf616c60a6c8fff43c00d481128c094702520150814fc05401af221219131e36a41b51a22ec0e500e96074f83a980eb40eba03b08da787554d7e073743edd0eac073907bd03bfdb4ecd7bc48bc1fa80fd8368c07cd0121918d68fff5af78d53022a4afb702cd02cd82f7a079e42d624511aa5410b839f83687454d01f51b1046d342ba8915d182f07801b36ad9f86bce85861aaab5678200a16c53c148a9e054fb12586c3837f80e02056215af0afe1b168d9a51ffeb66d43b2a2c1c164c3bee0a6c8fff5a902129476dc14d91ffeb63e1a902129414fc0540076f839580e900772076b01d900ed2076e076b83a3c0e54300a03b62454919cc8674465f0198819fc0d2f0330835586ab8076658df319b820023ffd168c055818b0a6ded0b588b1648dea10880c4211c20a6c8fff42550395c0e94077a03be03c1c1e1c0f1703b2a2c1c160c04a5077daab753cc63bfa08f435a80583814d96bb4352042a1029f80a8035e45af383edd0e72d87e6bded5320fd80f9a07e7a1d58090c8c6b47ffad8246c180f7a08a921668166c078202d621a9936208cbe032f31638635a31dc0c78454a0b608c6b46732339d0ce88cbe03300198819fc0d2f069f819841aac0eff1aae22f9c0be8c592088407290396039981cd40e7a073f81d1022a48ce6433a232f80cc40cfe0697819841aacd5721f6e8fff458f8fcf9af00d7710802881e6abf0401420803a69290ac69a0f288f9b68f3040142d8a3ffd0954095b02570395c1cb4074a074b81de80ef80f07078703c5c0f028efb458f8d6c41dd4899f437321ba10d8006c506db01b640e401103031a230dc6b6e91525ada2acfc673cca210cc40d470a438121111acd49a6b5c350305830efe829b229f822a4b5a5433a25fcd8b1c16186aaa07806acf053642a01d068537218d9160e04a9043f0d6100ad8b59005572d46c6ae0060c431a217f015d40626045d219152234367e121c86fa46fb21bf10d8006c2036281c880da00daf071f036a9abb424391bfe87004380a1c090d8006c206c381b140e4406d4036881b640e401526045d2d48c242c37dc0e020aae0ad90e3f43902361c0d8a06d1038c81c081174afe10c19053647ffad481128c04a5076da16580e74d5761cb6948663070f9b6ab531630bde9b34963807b493d6087104f5c35228200a14d91ffe881f02080d481094a074842cb2fcc87b781f448a94198462c6731662c6790a14dc89da092504d1870da38790e2086c006c3836381b3e06dc03632f8787ff0c51c7dfc14d9144e2e9b090aac4a98ecb14782d8a57591afe8d86436321b001b0e0d8e038f0391c0e20113f42f502f6c5c343ffd168c05580b19092b08d50e1b494a91298537232ec1f36d4120b08c586097c2dda0e329dea46c3811d18b1455887ffc29b90c6c854505478440d3dcc0db646dd218d118d486c006c7038bc0e48060c4c848c178ff98c58d90943f59a80cc81d9094c51c7df4cc21158c0bde03f483f69a7dcbf957abcd0600eac073903f403de81dfe34841a3a214d914dc8fff423d0d351163c0591158204a9c0f9c0e7607ef81ef8601e8a2a05838ac481f8c89df0d03a15240a320a3707b3a3d5d67b82f8c42760275c1e76b3fc0f490a6e5a6083abc0fdc07ce073b03f7c0f7c300717e922c1c143e0519051b8accc1ece8f5747e32cf7162541fb00fd40eae029b229b91ffe8f7b1a542263c147409de058381ce860060f9a1a0fad2b13ef22cb305a3014f9614421fc313a189b1a1eb141829b2d29514541e52228a0b0707ffa2d18692c0f9a07ffa7e9c16b686a646a7a32f80cc4065e06732cae9a47223680e74048647ffac00c683ea93c21d708ff466f219c1197c06620673035b81a9e12151a3f1fc782170d1ed15fc0f7b05372277c2bd6d07e0dcc94fe44390f9a03f634778537227798dfcd09515b634711a390bf4c76dcd08c3b5411e9a3741001104cd05a1ef607ea158087fcc596612f008a282c1c1ffeb4310c8b2c0210f288eae039d0626c45c011a9492201b0052781f9106db01c8855948b5e4b93819880d4c8d4e435421ac01acc0cbe0330019940cf40689069f035b80d7c0cee0687035dc1a4e343307a3ad0f01e74b1e12fd7053644eb04be45fe2afdf4368a289c1b0e19ec1ead10a9492331ed853723ffd14740519079523c7d168c31c70fc88161055949dd03f310b0707bdb4208537228ed85842ab856b445141d5c073a159007e2875701ce83cde1f8a108e15f216540f7b682b082a0ae50a6e5988a277c1dfe0f9a05372cc4d143e054902a202a380a320a3b051b81d59a02c2c1d9fe4cf641ef433fe03f1216080e740eae566707ec03f433fb8eff196799f621ce41eac8536439d01fa81d5c0edb47b32cf705f0484ec079d22c1c3bfc495e0e7207ec029b21ce80fd40eae076da3d991eacb3dc17732275c09d80f47479d22c1c838c14d914ec32f0242b042e039c8cf1c0fc48582031b2687c2506856c470daa5290aa806c0063d818981c6e071e061b063287ffa2bfc0fd00f7a03f501fb01db68431097821979197e86614663219913fe68cbe033001988198e0665023e023dc0cec0686068d81a440d280d370353035d819ec0690033a01a100d700d1a06ab848546736853647ab2257c148c32e62dd5040144872cd986726844603982397d65c8cd3a1eac848647ffa2c1c66fe8b3e02d50cdac122e893a444f811711b3e8da64360036381c360722071b0414c79d410050b6085b147ffa16b95a520b7645530174063e68d8706c301c041c3c0ad742b622e19157e0aab075704118243214d918d68fff459f1585829b23ffd0a72053c04eb813246696859e07ab216c513de94b8427822e1c5a5e871e439021b000d8a0e1b038102e19157c0b0715af040144872111599dc1005090c890e4635a3ffd0b5c85a202d301694122e8c7a424a21918111c33374223039790e5c8b070f26845a87ab227d913de8c2602782cbdc5a5e871e471f21b000d8406ea070d81c881c9c2df00376026a8257a77b21a0c068909792269815ec6b8e090c86a64354232f80cca0cdb067304bc91a4e32e4424c81144238c1ce81d5cbf4a14dc91451986acc2874d429b9601e8e5b451d02c1d80d4243914dc8fff595da2c7865f6848e048f03aa9163e0b2603a4228ed7e6429b965aa8a3b2bdf185a1fff06364717a1c650d800d870391038fcaebc10011adc86b857c4a32f80cc40461066f019d80cc27bf60a6c84ec65c10486429b2c7d95cd6bee20a6c8c6b45230c7d512be31f604fb214b8134e0c7a46471afd87bd816c50c6c8fff5961a18400c22064103a281f8118ce8b1f059301c790fe08ee6436007b78a8541fa5960c23ac208ccafd3d6839ba1f6e8fff458f82c98f57cc89c647c842e08a283f680eac0f7b03f4852840fd832ac07ffa3cac1e4c858065490a6e47ffa28e81f34073903f403edd0b00ca4a6490073905372ca61147430b443c803cb81cb60e9a03ba0ca5c7934ca483ca4c765640c1ff30793ab1b18fe4c99108f40f7a075701ce81f6e8eff157a81fa8650e3f3e0d70c74e0800848642d8231ad1ffe9b83092201f890ab031c7159d0a4f00b08325e1565259150cc406a646a7219a01a8e0cbe033001629162c8d3e06b701a700844086742a8820980aca85d218ec21fd87bd03b6d1dfe07ea07dba7de58ecc12190a6c85b047ffa1960242a8d6e46b7a32f80cc006a6069f835180d6419bc4dbda2c59237a88df024c818890ba480d6080085b0454d815380e680f6e07d3016d016dc31cd0f950f9a07dba1d580fd8073907bd01fa42f7a07e803f50c51c61682aee07bd81e5117be0fda075701ce83cde2c2743f12c5818dfc1fa81ef40eff1639b22197f6a7de58b1c3edd64208f9a03f601d580e723163432f21985197c06620353019d00d701a473503320b0a6d32075fdb07561906a3a18df6c1ce41f34bfb63c089abb02a08682d5f64c58d0cbc8661465f019880d4c0674035c0691cf0f43ffd0b0039ba3dce8bcf0f58272901c3696ef55b113f90a6d053645131cc2836881c641174860c444702fb82ba41005232084d24f3c226181c3c841146c3820e809700e4713ef259f83732373d0d800d87070d925295d30b868f1ca773839c48800200416c11ffc05c405bb2567c2f2c4855565410010b608a9b02a705668210840987ff0ace80aca85e546ad2ace035741a813eee1a861cee075807f501db93ff8ab5662c66a6e3da2c6a62c368d7f46c321b190d800d8706c7038bc0e3c0e47038811f88537252900a9892e1635b0c6a5639048586e7838fc2320b16509a52c1c08c82c5c826941d21256eac1c06d721b69232084d24360036381c36072162cb0a6e431b2c60c1cac220511cba96204dc48a8f054389ed4513817a61481013492f14150306352373d0c980d870322a1c6421e018260802890e45372b070232084d258b921114088c04a9022d2367d0da286c006c38386c1c7ec5960802ac1e18b2a1c790e4286c006c7035fc1b6c06da088181215627c12123ce416c60ab0457e3be210020db0121262943ffe628e2b3a18ab04ba90d4c8d4f465f019880d4006a2629f121546b7a1ae10cc0066206a301a841db6858402cb03f3d2488c526168c05580fe591f387ffa2c99571c29b91ffc09df0277079887eda5278627454de10ae467209a484d1425ca9538537232ec0f0004014537216c561ba8e6b075381ee40fa40faa03ec0103010360b7a05bf01e4913bc0a3a043fb11a831b215a91bfe8701438121b001b0e06c5039101c640e4064363bf28dff438021c050e048e06436001b081b0e06c506c7036ac1b6c0dc70378838ec0e4406d4037081bc00df00719036c81c800dd20c1748c82134912ecb0f845970440c090a89fa2b9f0636587581915194e0cab0a5aa18d118cc8b2a04fb813f0143494ed08f3090e4537218d918f60529030c875fd18d48b2a062b22858142e1d8b4cec054c87eb029b90b6286365866218400c220641032101d140ec405bc031f01e6513bc0a3a17b11d7f84872c29c616830c7424830af85372277c61620a6e585bac2e91d6c0ede459701100095214a40c7a9921843f86459165c3b6e1d340796159f07668537228ec14741d9a0ed48b2e5fff090e45372247c1cac8e5b4597027780880645a0a6cb031450f8289c0a223073075701ce814dc89df03ca2c2601eac887f0c4db0848487218d9147e0520029081ea10f60887f02d8a626c2d2819f108d4a18310d8006f10a6302e19172e0b9a2f4f19f103062305d0c6c989d1570246a50dd086c0036281c580e44072014a101915529a0c963aff0a6e431b219101cf60eb6063f019000f2c87ac43da2277860c28b2a0314064b80c6891fb0a4187208200a29b90b62887f156a0626c240096940cf881b991b9c8dcf4374a755d182e86c003610361c1b1c0dfb038b038a80da20e06181d82e190bfc8c4f02ed0131415ac8aaa057501045116c88ba4214815142874100514dc85b145bb8173015ac856243022216810ac7f3a0fd20eae05372c0601ef63019039d0277c14dcb01d18108accc5fa48f27451b8b12878f429b9147419164c9711fb85950c0216006c01a10fe645a163cc05660188b1e07bd829b9601e8e5b57f4021fc1474645a14dcafd2451d079485372277d7ebc39581daebf4a1f6e8b2a1f9f17320fa68491161443ffd1f362b33057f87e28487218d9147e0520073381d401f0cbf1a0802890e453721114088c2fe8025488b7845d21171111c089f290317bd35370a6e47ff01e2519763c6e14dc8ffe04ef8742853723ff813be1ff2113c22ea15d415b20b04687a0a6c8c6b4543261410a4c0452097a250d463d414d914ec0a7b55f90bde0583afba85839e2d86cfa1b450d800d8706bf9f5c8200a243914dc88be045f81d897dec2c1c14dc84a9043f0277c31ea054c4c90a53f86f743abd09522c70120d0a6e44ef9e0a852389178c1e17c1853721528152e17ea203308c62e050fff457fafac8487229b90a305af63df6aaf9467f233fd0d008681465f019800cc40cc70354835b80d7c0d7706a7835ac0b608c6b47ffabe4816ec8c2a1694818b90b5c8c3b23690c6b47ffab4e1187c05a50b6c862e83f60ba205f0854de1adc92365b790a6e44ed8495d727c45141ef60fd60537216c50c6c8fff57a8217040b8406100308819040e8a076202de018f80ffc8cbb17b701f81164c7876158c0bde05838bd8d163c17090c520bc280f40ac4c162507e6831921c791c7c8e3f436001b081b0e0d7f06db038a80da20719030625c9c24ae2ad8022e222e95c8e17fa0fd20a6e57a2a32ec1e3607da076383a385e8c2f0e0fc32c865d2704004243216c10b62af0d42ef0bc3d158c0bde02f6017a01e3607da076383a38170c8e1b470f21c410d800d8706c70367c0db806c6178b072e02e12099b44cd2259809640b7644bf010250cbc8661465f0198819bc06740240223fd08c209eb048ba1268f0e4bc4c1f9c85825e230adb164caeba87e724798ce943edd5e183ffe0f00bba2164c17bd559b053642d82291812be170c0f0e2bc041336aecf30090486429b27d1d3e2c0a5b048ba11845dd804ca467f233fd0d008681465f019800cc40cc7068b81a381a4c06712b3b0a060283027bd2b2c23ee0e740eae07cd8baf45dc2aea942c12b33829b216c15d968ac61767072e02e1218a4162501e715d868a4604af85c380a021e1c44cda2dd90b8abb1a1ffe87e2457faeba87ffa78f01f6c8aff175d2c4a8f282b0b10cc41a12090c853642d821ec90f38ac573df72e9f1753a2b1975ccbad07ffc3ffd5d582eb0458f0bac55c98859e059f2e9c958887e28b99078bc25d42b330fc50fff457f8b1303f143edd2f7aba861ffeaea2457f8160058983eda1f6e8fff45932abf87ffab095164cb07e0b54ba1a1adc86b8435d232f80cc40665066f01984f10c3ffd5d1c8ac6059305ef555fc1f85160e128215998b2643c623f3a1ffe8b27595f0fff56d58b58816bc8b1e02c881e000a6c928257020b80914de0f9b039d029b91d5c0fb7479d22c1c5c729a074eff0b9a50a92046c17358659c7a3c25dc08a44c0e0800848642d82245d29c00ce64673a19d119d48ceb465f019800cc40cc703328199819fc0cd60345034b81a7e0d7e06ab01a140d742dca3df71727045d2b91c22e43ffd4de48b1e05938b90894141005121c8897044d04264208cb8245c082e3316f98b840228a078007dba2c1c14dc8f9b039d03ab81ecc8519340f04004243214d918d68fff45378291c5a1605ae43532353d197c0662032f033980cfc0689069f01ac41adc06be033801a00122e8c7a4ad90102508c404b2047da541c0994846c024c850d4260c12191ffead8b0fa3a16b93e2c15635bdb053642920b7b8228a2e0345ef0fb783c0014d914dc8f9b039d03edd1d5c0f3a4583878b53bfc0549028c8659c1eccadf11e8f04864487ade3852d1f478391039396a1c17e56be41a991a9c8d4f465f019800cc4065e0347019c00d007c7608008486429b23ffd0b4c05ae4353235391a9e86a8465f019800cc40665032f0345c0d1c067003400349c150c849a0ac1823ed2b5878825a7009a605bb2577d3278096602e3025ec081288a602af011880af88570083304004243235bd0d7086ba4330019880cca0cf60330833ac122e846c047da4bd108c40450081304004243214d918d686a646a7a32f80cc4065e0673019e80cfc0689069f01ac41adc06be033801a00122e8c7a4298056c8081284620259023ed2a0e04ca423601264286413060a6c8c6b47ffa16980b4a2d0b4a70031e908c20a4706b7232f819bc0cfe068d9f1d824323ffd12be2d7116b9232f819cc06a9048bab5aca7bc5704bf94112408c210744faa2343d198e19e20b608d4e46a7a19800cc40d770340057b42e182dda0a6c8a4604af8b555197c0cfe034301a442fe484ca4543217e0251657aa090c85364635a197819cc067e068b81aa41adc0917463d214c0295e985d0f0d87cc42b64170c09830a6e431b23ffd0c8c059e0322a16b90c4c0c07029a01688657414d918d68fff42d72167818f48bff0310014b8653427d9299a8c260264018c9186e142a0a6c8c6b47ffa16a80b4a0c7a4292030ac17de192a185413e20af88afb568ba2ea8193e0b76462f2171462fc31ad1ffe8c7a4f34216781a9c8660069501a7015ce857245f78aa68243231ad1ffe85a6248505b04635a3ffd5962063042e902dd90b882cfc063d21678aad431ad0ca20c3b0ad9013c02a6a21aa0b609645556521a991a9c8662065f019800cd00cda069581a841a8e0d6e067701a701aee058416678b37818be8c5e42e285a605bb410010b608c6b47ffa30e80c3c2cb9063d22dd90c60859e05f7817180ae888264049053642d8231ad1ffeacc00dc6a30e80c3c0c7a45bb216780a4849220b6086a910ff2cbb82002118411fc97020211086a835001610875416c118d68c3a030f031e9184e2dda19bca1c10ce105b04ec60c6b8e5c2c5883382c5a8d2f8afb82d8012ea50fc04bc00d4c8d4e46a7a32f80cc00662033f035b80cd80cfa069501a700ce02c9309010fff457f8fce829b23ff80ee285161ff5053642d8268343c02aafb561e8c5f82d8a2f580bdc2e1a18d68fff45afa46b05af417b00c100c0e0607817a0c00c40650e448e4743600361c0dcc0e1e338b0ffe07ffa1dc5164e3fea1ffe8ec645938e8f8bde8fb7836d23638390c36b93db286c0070d9eb086db21b711b7486c006c3836381c5e0e1e30592c6044178259c365e2b3a080085b04204a25ad109c05ca159d0fff42c89f9a8d06ac49852305c3812be1e1c45bb2132914b60a060f8b0171436fa245e17f6044e440915eb3c6305b04635a5ba439700c5f4318230a80c280b7642eb018702daa31ea13ae2c3905bb21758b7cc10010b608c6b42d90309c171e05c9063d255ed09988c3b020104c185fd97aa82d822e3834049f5d0995293c3f350edb55660fb7857f0b07d158c2ae307cd8b04076dc2c1c7dbc3879238852920dcc8dcf437421b001b0e06c5070d81c880e320720087f05734304c2c1960645b780ad0855a55e704004537216c1228a0fb755fc212a812ae077e55d286aec3fe621f80aaba147057f48bdf15fc8f1a95f12ad0497546a6c0fc49abb0ff98afb13af205de0a4581e00574aaf8a0d529f771aad05b047ffa6aec3fe61ad405afa2d792ed08cbe06979acd8537212a41f6e8eff0d7084ba91a9e8662034c87edc29102bc715e52386d1c3c871043600361c1b1c0dae036e01b181fb69ef31f9f1fb707eda7bd87e7c1001080285b143912391d0d800d870373036181c3c2bb302b3247cd0aa205d00204a2e190840041155a107948200210050b6085b142ad0156408128b76420902e1c08228b8643ca213188c8414d914dc854a054b032ec2032860803912391d0d800d870373036181c3c15d415c083c680fc28fce4f0204ba90f3486a84bd32492c232099c50f3c019940f4299be07af21e991a4e0a4609fc07b695b6014d91f6c877e0d4d83c9d2f4c924b08c8267143cf0079c4cdf01ea91e8c8a4603d9229683bb48a864d101d798d5d85b0043f012ea4200214d90b608d4f4354219880cca0d2715a8a594912ae15574bd32492c232099c50f3c03bad337c0eee43bb2291827f03bbe0a6c8efa157d83c992f4c924b08c8267143cf00f374cdf01ea50f448a4609fc07b1825d17a687dba3bfcb29419806a3429b91476abde14dc854a30b30d2f434ca32f80cc40d4f07ffa160156bc29b913be2b2e14dd04d24cdf11909590215180a90054a054b840652e3e0e4743922361c1b1c0d8606dd0495d56c46878562067fa1074285509a1040142d8a1045297c75921ffe874845938ec787ffa3959164e3a3a0e742b0d56030a6e44ef8687892bc4514343e1a1e07570495c08028ad742b622afc91ec3ffd1dbe85910fdd0fff476da16447e7c22f8117e241a33ea66e60a6c8a2b3eb71d2a3df71a0d3b331e064597192e853721658fb8410010b60840945bb275e4d3ec3ff855d691451fdd114507ff01e201f0e0fab053723ff809dcab8608f42ade2a6f1a9b0f3104d24c3e04d188a2aada877b03c3c0f18ab361fac0fda55ab0b0633a50ce606b71a8187bdaacd8378a1bc90d8006c2037301b042c3648020f0007e803f4aac7833a0353c0d707f1e080085b0556022a6c0a9c0f6e07d31bb0875703de814dc85b05524a32bc0a8c054802a502a5c197610194b8f81c891c8e872443600361c1b1c06e606c3038781b742a8c0b990aa150b720e7f03ea01fe9552c07e450faaaa74549e3cba178e17644338a331c0d34056854c20569829b22c1833a4961b07972723509d809d7079f2a9c43d2c14d90a2c17f04ff2a1f681d1c1d6144e50400429b216c12e6417df15328a9b50e580ef7020202da80efc8b060ce92586c0ee8a9614dd3a13b01dd68bfb022705c5908a874ae44129a0b0ebc81f681d1c0fce43cd22c18ea4c2b6c43f02a5a10fb27960407a05de03ed03a380f3497a841b3040042d82255812ae072c077b83c69549c04cc03ba287d53ac25ea20bbc0bc703ba2586c2496865a52a429d8077f812190a6c85b04635a3ffd53da8be605f3817d01cfe07d405b302dac18de063803fd219680a2c1732150785d9134149a18066fa19c10ce28672465f019800cc40cc7033281ac40d1c0d2a03528357c1a9e069a035b02d7d16bc856842b4a317d0c608b0f0312230bd530807e442d0279bc124e298c1e5d040045e383cb93cde07e4507c0336c19cc0d3e14fc8a7f90cc40670034c815990ab41a3f2edf048647ffa34e81a9e1a560ae30400424323ffd158e0551057d2102508a00424048ba23fd167c570a0a6ca9e354f4a14587edc14d91ffea9e5432d0fdb8bef875e47edca73852cc8536453f814582fe08e8e0f3783f3925d49abb35a9053642d8231ad1ffe85de14e70a70d0e580e7f14e38e8e829b216c118d68fff477b81f500fb4865a028b05cc83b525ef253041fe5077f83ffd537229640b9905d91341491db0ce10400429b216c118d68fff45b302dac0c7007fa47ad219682dd21709137925cc818be86304bb2268293c5e0cdf465f02d790cc00d1f0358847b00d1c0d2a02b4215a5161e062454c303cb944328539029e0a6310aa20409446d82138141e84f4099904004553a5b80105e04cc428289ef94c20a5a03f2410010aa271560a6c85b04635a3ffd13cc296e42dc82d9818de07fa432d014582e641764466fa19c90cc0066506af81ad8c36c3bfc52cea96803f123f6d357680f6160ca58e2fe029640b99220994b105368ea91d61853b29598200214d90b60840405b501dd10eec89d7374f053647ffa19600cb20a7b02a0a20e82628b86839d03e6c529c8bdf527f2934527f05b1460ba42a4c3fc18d91c368e1e43600361c1c5e0e47083f060c82d8a18d9194e7baa44340794477f9a9b87ffa339919d68cbe033281a980d74121516bd0a6e42d8a18d914741e6f11cba96204ee68a8f054389ed45138178a0bd30a40852080645452b8326c0c981d7f548981349133e961b443b017701afe8b86436001be80e220556173f090e42d8a1b991b9e86c006c3835fc1b6c0716036881c642c3604914304aa19022d418d918f6a3f20e3c8720436001b141afe06e82efd05b15464a1b991b9c8dcf437421b000d840d870362835fc1b3406ea070701c200dd80de7038e01b440e320e170b0d8161408b4a8e1546b072f45c341005121c86094603826a809bc052c4246022ad10ac0429519f05b147ffa16a421e08b9702cc21898ebfc18d91ffe85a90653832a8496c43fa0a6c85b1431b23ffd0b5204d244cfa586d086c0d7f4360a1b110d8006c2036281c281c5e0e37037f01c241c1e15c5533f015840b0a059845c32189818cc8b970304a32a80b1c88d61452023fd144e3d5a19bc8670465f0198819cc0d6e06a781fa8f0f410055108872247232391d0d8006c206c381b281b3e06e606f301c281c5e071e06cd836181c3c27ff0b0d8116909a2924b021527bb8487229b90b62863653ef0a04d0d800d7f06db036f81b8e0716071d8586c50948c7b052b0295c1936064c0248aa18d1b9e86e846c381b140da207190390011690c129d7f4455187f82d8a13453cf019be142a238f91c7e86c206c3836580da207190fb501825176c263a080285b14ebfa31a90bb8098e462b210a810ae0b1a094506364322aa1182496a0ee0b62863646e72373d0dd086c206c381b141c540719039028088268a79e0337c282c471f238fd0d840d8706cb038a80da207190fb50a008296a18260b62a82045bb82ed8397a871c471d21b081b0e071807158a008304c10050b62863645c3226390b9c0b9a0215075fd08b48ca706d3276e8304c16c50c6c86ca06cf81b980e140714071781c784ffe06455401018250c040ca705c321738633416c5173409b60bfd090e4537216c50c6c8fff42d4831ec14ac0a57064d819300c129d7f4635217640b308b86458d02c6c097427e24360a36190d840d8706df838b80db816f60c0904014b0d810453ed413460802890e4537218d91c36870e470f21c410d8006c206c3836381b3e06e606f3038bc1c6e071e06cd838b80db806c60b0d8116909a2842a133f040ec4f768c7b052b8326c09228609445506048487214b13cba048c0304a1398455c29b90c6c8a4f029489e851c368e1e4bc521b001b0e04b9027e01c501c5e071e0723817f83afe86454653860982d8a9e35097204fc025c02e194f2887224723a1b001b0e06e606c32272831b219154f0006250b0d831992b6698ce1ffe85a90bd309e002c3604d243732373d0dd086c006c381b141b6c95221ffe85a906bfa1b051b0c86c003610361c1bdc070a038f0393c0db889ee14dc85b1431b23ffd0b5226e24b0da10d810ec045906bfa1b051b0c86c4436321b000d840d870362836381b4e0dbb037001b981bae0ddf06f701c280e280e2f071b81c780dc80e27071701b701bac0e4706ef01c400a9895c542cc29c8d4e7c853402988191509e406190ebfa13f9189c52120b6289aa1399213384dce04b605c3231384bd48c6642ed018648e1416c50c6c899f44dd09ca116ee05dc0bcfa3199192c17fa0b628b8644c7218680c5075fe14dc85b1431b211a44e24099f533f02e194e3012e00bf8898e8537218d90a6804e50322a17e8304c243914dc85b1431b225784dd8853402988299c0c8a84914497a2cec192e0c9a0ebfa18250bb2103b137783d591dfe053642d8231ad314826f242a0878ad17cc0bea0af00f3e87ffa2d7d2e6478be0a6c8a2702888f4e82d8a26a84dce097652d00b8682d8a18d925c00b9a0be506458200a29b90b62863652cf89af50a8a17274ed8836d91b6e86dc436001b081b0e06e60717838dc0e3c06e407170361809a284d24925879e030f819be133f02639170c840a0970017382988864546539d7f8487229b94b96261f532289a790dcc8dce46e7a1ba10d8006c206c381b141b340db6038b01c880da806de038601b440df00719070b81c8008b4854c449f897a04bb412460b628fff42d4813454cc686c006bf836681b8e0e0e038401c580e441e780cdf016144cee045a436821b451b4c86c206c3836380e18071c071f838d84cfc098e45c32544d22f416c50c6c8b7705db01770397aa34d0c1304014487229b90b628fff42d4810a81156898e449f81280093c05dc05dd015310b1c06f846c3838581c7e773e0802890e4537218d91b3e0dee071b81c7808b4854c449f810a809c808ab46cda1b391b3c86c206c381b140d820e46037281bd8082299be04c7229ad09740c7b397b090e4537216c5097004b905c3298cd0d800d9f0373037b808b484d14ce2a1531127e04c604c3a2388200a3ffd0b520d7f071301c8830f819c54208a373d0dd08d87036281b441c2e0720022d263b510ac25ea0b3104014487229b90b62863647ffa16a409a497840373237391b9e86e8436001b081b0e06c506cd036d80ddc0e26038b01c880da806de06fb01c300e240e2a036881be00e320e170390011690a98893f0248a97a01156a5da4205010a810ac18ed42ab016614bd40b86430d04b80173e9e8c0c8b19d706271d7f8537216c50c6c8fff42d4814d0139c06454304a32580bf41d7f4635292f45c3410050b62863647ffa16a41156840a0234824bd0b428c97064d04b803afe90f40c130a6e4a73096ec09a486e646e72373d0d8006c206c381ba80dd806d1037c026e92f9c116a0b6284b604b782e194b588d7f46c321b001b0e06e606eb838dc1bac0e470805a5a189030492d0dcc8dce481981b000d8406ea039101bb00e3809aa09769cbd8200a29b91c36870e470f21c412f1486c003610361c1b1c0d9f0373037b81b3606dc0363013452e4e045a42a6210a809c87d9208028a6e44578116008ac2556470da1c391c3e87104bc521b000d8406c506c7020e80d940d9f037001b981bbe0dee038a038bc1bd60e2e06ef01b1809a2841144c301310098c04f212ab815314ac089b70304a5f2830242439113ca3f44246024ac09721d8b0535a17f8be541368fb54243914dc8fff42d4893ad44f22547454381258149e089e425c01349450c1b9a1c9c89fa4a84a42d425b035fd2a6c134a0802890e4537216c51ffe85a9128c235fd0d828d86436221b000d840d87036281b981bdc070a038f01b581bd6070907238383c09a284d242a6263b50b0a083a025c81661113c8b86424603138098c04c504c382ee808f01d680b1d04014487229b9338a86e646e72373d0dd086c003610361c0d8a0d8f06db01ba81bb406ee06f501c880de00e2a039301be00e320e170390013500a98a4f20208a22790918092b0497091bd0c0a2479425c9cd58200a243914dc84b8020e022582fba27ee0802890e4537216c50c6c8fff42d488fb44810242d125aa102810740896026921b991b9e86e843600361c0d8a0db606fd838380e100716039101be00e320e170390012450b0a054c4a768128414ce0a6a0322a4b80170ca4bc0304a32583afe8c6a4627059882d8a3ffd0b52150348a5817640b1c16620802890e4537218d90822a49d436001b280dcc0dee0a622227909a284d24f3c015310c0a0cab0497013183faa06044322a55487174243914dc85b1431b2363c1b6c06ea06ed037a80e2c0722026a091010918092e122f237391b9e86e843610361c0d8a0e2a039301be00e320e1703900153148de8605123ca2e5c0bf41d7f432a064582d8a18d9170c85fe4263031ec192c04e90ebfa313c535c16c50c6c8fff42d481825195610fe4322a16610c9c861805c322ed8180c05da0535a23bc42dc29b90b6286364268a13493cf004c605c321738173424410322a912c0c128cab06538153118cc9b7c0df10a6e431b21c650e348d870362838fc0df21d7f432a054c8aa492e08487229b90c6c889e4248a36591b2e86c206c3837381bde07180371013493cf0054c44bb229a825c019160802890e4537216c50c6c88970925a2268082286e646e72373d0d8006c206c38363c1b6c06ea038b01c880dd806f8038c812450a9894ed05350299c0c8a89aa05fd04b801376860945c3248180bb4216e08028a6e42d8a35fd0d8286c0036101b800dcc0dee0717838b809a284d242a6220e847e889b704b784658304c16c50c6c89764a6222ddc195604e50c09040144872125847c48d7f436001b280dcc04d2426d020e844f48f710d8006ca03730492c4764227a0802890e4537218d91ffe85a906db036f80e2c07220248a8f05112e124b4a730295808228dcf4374219151b0e06c5038c8385c258e85984477111791d9022791b2c8d97436621b081b0e06c506e701c600dc406f40269279e03f9e14b2080285b1431b23ffd0b52083a041d813491b9c8dcf437421b081b0e06c506f381c480e320e170390078b00a588609487c219300b309d7f45cf90fc8200a243914dca2e0117608c7946de8a8f024b08dd4313611a94360036d80922a37a022e2229c0822883a044b813491b9c8dcf43610361c1bce07190f16060c83682757d0d8404dc06f39e2c8b0da21d81afe9dfe044f21b003654243914dc863647ffa16a44698961b443b022b81afe86c146c3277f80d8006c206c381b281bdc070a071781c781bd60e47044f215310c188c174ae2a12301956059848a4a19150c500c9618cd040142d8a626c235286c006cd036d80ddc06f106f501c580e441727027888cc51b0e06e206e78492c09a284d2441d025d908228b9a02150757c22e41005121c8a6e431b21b440df00719022e215310c188c174854824fc195611494455a18110854042939732310118c8586c2352987645f30d7f46c321b001b0e0d9f06f701b70445a17274487090e453722a3c45f2961b421b035fd0d828d864eff01b000d840d8706cf837981c5e0d9b0723822dd0c1890a90f1621230455c626c117486d04368a36993abe86c206c3836380dc20dcf071b0492cf1ac29b944f222de1171a2a3c149e2271443b0626d122c894545768876338707104fe6989d8200a243914dc863647ffa16a4452222bb4360037b80e140e2f038f046a50c188c174b0da1068115c06c146c3277f822ba889e42a621b081b0e05984246032ac1bd60e4708a4a19150c50730e0802890e4537218d91ffe85a906bf836681b6c0dea070701c201c3407220b0d85c9c0b0a19c546e7a1ba11b0e06c5036881be00e320e170390011710a98860c460ba42a431da893f065581661229288ab42d4018a011de08560b1d0a6e47ffa16a4150e0a4f02940227910ec189b08d4a67150d800dcf4374236d80e440e4e06c381b140df00e170390063b53de416620d948d96436001b081afe0e1b06e70586cce2c29b91ffe85a91128a2a3c150e05280294888a10d800d9f06f701c280e280e2f038f022e90c188c174b0da17f90d828d8648aea12e40d840d8702cc25e281c9e06dc07239ef28487229b9446a848c0254089250e209fcd2d7722434360035fc2c3608ba510e99c585372367c1bdc0e2f08d4a22dd0a988c174b0da10d8139c06c14455a1b086cdc88a10d800d9f06f7088b43bf684360c4e91a98487229b9129c054c449f88b78200a24391afe0db6070d810452c360491445386715116c9dfc1b9f06e6491d0dcf8ddc0f2e8200268601336899a4e47219c5198e069a02b4215a5109c6c0e18d68c7a4a66835b9197c682a34149764465f06eb033842f7cf37c183135ec9d48422a1d3b82190217c204c2e985bb415d1167c059e048ba803c63d433f943821a023c8e3ffe08008486429b23ffd43c8880e04078117809140eb7075f83b191d1e8754432d014582c485e660a6c8c6b47ffa87410c740e8607fda1dc90cb405160bb62359d1ad486b6465f019880cca0ce606a7819c8b94414d91ffea197077d01f280fc2876c439b01f781f740f37432d014582e6416c043790cbe0331033981adc0d4f357f04004635a3ffd25d486a646a72353d197c066003310336c19cc0696069f035b80cd80d2a034e0357c0ce016e2024027e684040157b420101120105c17740bbc815d10b3c0c7a4ff1a1870193e055e0afd07390200212190a6c85b04635a3ffd3fd8211e4204012a812ac04ac04ad01cb01d2c0779077b81e140808040505b502dbc1e3487644775a19680a2c16c0109024ba90d4c8d4e46a7a32f80cc00662066d833981a7c06b106b7019b01a1c068e06af835dc0ce006990240223fd427a85de10ab81195121e05250224813610bf20c7a4ff1a30ec1874239a090c85364537231ad148c0461027c280a0122e862c063d2126808d820b14777a2ff80c020a2f03bb213080a621feb0c132586c0d8006e609a304864635a18c118be856950982185008c2212d463d25928122e8ade424505364617a149900ec12190a6c8c6b45230185008c204d8463d25928122e8adf064f8126457dc14d9422a1dd20a6c8fff508a03b7c1dce8ed60d5d819682ca44baa09d86fe20800853642d823ffd420e8a9b02a701f650acc865a028b01a692ecc5d860a6c85b04635a3ffd41b28be605f3817d00ff48f3e432d014582e6404005076a32f819bc172b447fa339d0cc00d3f1077010252ede69520aa26bee08008cdb0673034f841c6040942a881120347e9afc2efb048647ffa156815f48af7449b8245d08920b3e0d298b5f8200214d90b609abb101e81e85415a853e053f814e014ee156105138803425d486a646a72353d35a88cbe0330019881adc0d0e06af835dc417285b202fc02e3823e6a07e09b305b047ffa2dd9185c05d202e8882c50b3c77d218d68fff463d21694bfcc10010a6c85b04f2d081f114ec0a7b02a0848553c5614cd06b7235bd0d7086b9465f019800cc40cc7066f019f00d0c0d2f0d0521a280d0a08ff504202dd90ab20ba702e8815990aa21cbf4204a25a808920424026b227184d3c10010b6085b202fc047cd3bb2855a022404098243216c118d68fff4b9907f4025d486a646a72353d35a88cbe03300198819b60ce6069f01ac41adc06be033601a701abe0d77033801a64090088ff4b71081310b64055002fc047cd2ede855a0224011802ef2203042ba2245d0af2059e024d011b018f48c47194d040042d8231ad1ffe8b764617015640ba2056642a881025392404240efa045342bf414d91ffe865a028b075e42c48173f2e9b172216ed05b042ea015640aca856e15f5055002fc0ae6861501850ef8432f80cc40d6e06a79e6787ffa16780bf206140c9504004204a55ec084423fa0bf005f90ef81fe38243231ad0c608c5f4617a31b80bf204d842248245d08ca08fe446d011b03124327c093215fa0a6c8fff432f21985197c066203530359c0ce806b805afa2d793ffa11cf47fda1458bb64697c3f2410010eb0078207cf8691d1f7486a642190217ca5d419790cc28cbe033101a980ce806b8357f0f9f3fbd06c146c321b081b0e0ddb06eb154a829b2289cb0cc16c118be8c5e4bb601714617c1d600f0407f107f501fd9348e8fba4b768fc78afa8fff82d8a1b800e4a097642e7064e8fa69fc6897009768298971086c701b18b0dc16c1156c056842e9058a8da18fff820023ffd2e641761047fa12013f34846e067321025197c082e0353015990b102d7a0b608fff45a30156016bc86a646a7a32f80cc406a0035101a6423e685840dbda17482b4414d914ec0a7b053f81504242a94cd06b721ae9197c0665066f033ac11fe9f5109010400429b2144411bc0b16447f2211cfbd410010a6c8fff432c029d814f60a7f02a084855299a0d6e46b7a32f80cc00cde0353033d8337891bd446d04bd111fc845004138409832f21985197c06620353019d00d706a061b0e0d862bad1ed10f6c87b25151e7b761b1c06c62bad04014487210280854045a424b089e8200a24390822883a022d224fc455c16942d7413804d3c1b60f48416c1341a156b4f01a317d133485c939e3053642248149424a41001090c987e0c37091787ffa33790ce08cbe033103398da6410010a6c9eb64c2e853343e628cbe066f0346c0d221f1d454321188242a840946b7a25ec0cc004ca4aefa1a4013ce682208008536468f835b8242a1e1c454321a491a4c8660033101a380ce01f1d4231023d80812897b02652279c507c100111f688db0204a12c80994850413df040042d82339919ce8674465f019800cc40cde067f0346c0d200661034607bed2b0618044bf922e9c0ba404b20204a236c11f689e70a1308fb4b81171382d82266d133498a944b31eaa82cb06b9d3dbe542a0b2c7a4214dc85b1431b22a3c0a521e854322a18980c040c66430d0b868d0f19fd853721c791c7e86c006c3836d80df0587230501c7a1afe575214dc85450881a588c952436b90db486c006c70386c0e440721227f1ec43d9315d646bfa36190d8c86c006c3836381c5e5722250a04844475844a4227a44fe3d721aed0aea235fd1b0c915d03600361c0c12871e072395cd8388236380d8c575230ba14cd31530fff459302c7c0e747abe239016c60b629ea645eb82f3c3d4a2e1a0cc884be03328355c5bb47a651c368e1e438821b001b0e0d8e06d701b700d8c0edb47e7a440cf48479fc1f9e92a4076da440c3d1e87224360036b82ba8544a227e95d4250b08ab08b50a6e42d8a18d918f60a6602ff213c8a744243914dc863642a6214a00a525bf61afe8d8643600361c1f9e871e0723913f8200a16c509a284d244c382618915c31a90c6885dc24990b060ea91dc687ffa2d180ab00b5e484b857c890a831ad1ffe8b5f4b2e0b5e820023ffd164c085f021914f58964069082d8a1b980e2853421ffe8b26029b23ffd0b021e044d5d8150434161ad425d5068c068f14bc833006aa86cfa36990d800d8e070d838d883246b5034148b5f45af232f8bb4410010b609a0b0ae80266d308e266a1ffe8b2602c01bed8200a2439088a0446116d05b14b0d81349236652fa25d49a5f0353276d46a7c787c537446a831b414d914ec0a7b090aa53341adc86ba465f0199419bc0ceb2dc50462081309df340f0afe350317bd36ed1db90a6d053642d822918295e9e124c2e825e830d885c516ed05364a590257c148c04f00543213e12b2a1a4a14dc8a3b0597021f8c8b429b91476689a3bea3ffe1aac0d6a3bff16c00b0b06834318436192b9259961b0e1b4608029108121d040142d8a2a78153e2b5a0b026c0a0a6c852602fc864a821817cc82d8231ad0d520d6e3af717180a6d070515d7090e4717a38d90d800d8e06db03698245e1246117496ee0e0b040042d8219841aac0409425a0b768eb885368200216c119bc067c03430120109b2841605c7096a83310d4782cc063486cfa36990d800d8e070d81c881c6c1d61246519cb0b0d876f90d800d9f0717867492a9048ca1b6c07220ce925f0c9194363871b42a19299a06914693232f80cc40ce6033816e2853721c890e4886c006c7037b81b7417270a990c6b4ec2a5ba4177c0c5f4318276640c380614063d235b90d708cbe0331033780cc25b8a0b608c6b4673219d119d68cbe0331019941ace0d56035d0317d0c6086143af90a6e4294818644ff429b9290a04a9090305b04e5c05ba43af20b76461506308537232ec17be319a18540c7a430e0b7682d821784177c2dda0a6c8512028a03dad24001eba14b41d1b4e89035a922a4066224a9083f12ed1d574eb097a08487218d90cac04a114d704014215010a0268416c50bd2754e1b3e8da64360036381c6c0e1b0391040640b628c1643062176017b42e1a1c368e1e438821b001b0e0d8e06cf81b700d8c161b33a51cd344539d3b8537215180a90054a054b840652e3e0e47445d2361c1b0c586e08028e2f438c238d90d8006c206c7035fc1b6c0e07038283698082299d2456d020dc5774742c537431ad19fc8681465f0331c1adc0d6b03182317d18760c3e063d2309cc0ec29b9398218da0b608c6b43182317d18540614061d830f8c2c419886ab416c119cc8674465f019881ace0d5639eb054602a401528152e171f116f040042d8212a81cae074a03bd01df01e0e0f0e078b9cf08200216c112ae077803c10555d2b0e454a0c608c5f4615030f85bb417585bb4454919cc86744675232f80cc40cc7067f034bc0cc20d560d058266d13349cc705bb27268c07429b90b628ffe02e001d001d760fef47fb232ec13be72be0c3414022f961532121c8a6e4717a1c610d8006c206db01ba80dd8049144d5014a84df41001308a16c21aac1a0b30c7061918cd0a46150d065c065b0645866b83378aadc18d90c8a8c3603128c6686278a1b8354a35591aae8cbe03310199419bc0674033216e28537216c50c6c8beb02fb03218190e0770460b212a414766d360b628d7f436321b001b1c0e2f038802e1917ae0bf60c19040042d821a040d34099a44cda2eb8105e2b3e090c84804b711767892285368d0e04008243214d90b608c6b47ffa71150b7005b902f9031dc1cfe0eb7075d01f081fcc07f805b3031bc0ff49019451582f1c0e4486c006eb871500fc89c5a4697a1a610d32869a469b232f80cc0066206638199419cc0d5f06930353c1ad6068205afa2d790c60899b459f030bd09ec61060800856942b42154434be055a081304004583060f01dbe97320d0c05d911336899a4338a2578198e172d034d06bb8c00410010b609c0b0e08070b51536054e073501d441d4c07b807cf81f401f4e0faf07cba159920328b06034d260f0198e0ed6433897618e14a1d600f041b10348f040042d82708d0e92040405b51ba78200212190b609a9b4403812201d8c8bc70de786f6d1a5e869a469b232f8198e06650354835ac0d0460220a6c8a2b03ec83b181e346a6e0a6c9c04451581fd80fb20ec6078d1ae08200216c137f68a9b02a703e7c0fb2856645e3962f8dfc21d600f046c0a08009bf10df9a1d2408086e9e35c09bec1d8d05b045b5058901d8c6b820eac6ee20b608c6b47ffa2f1c30a80b5f45af216782d100b764354a3559197c066206b381ae02356317e0b60856942b422a9d0d288d2a465f019800d520cff05bb22eb84cd416c11ffe9bc343310353c16be9bc00318235ad198e0681034d1a0f82d821a000d32683e0b608c6b42e40323c0ad285a0434c21980352c10010b609ba8454d815381f3e0fa607d7015991a5e8699465f0198819cc0d6e06a79a81877f9b8e829b23c6914560bc70ab0233f919fe86804341232f80cc006620332833981adc0d2a06a7834d8357e6b9a0d800d8706bf836d80da215d433a507ec35c31b80090d040045e3818c1303a099a46b5a2138198e069a0ad10a6e44ef82c18da7433980d441b78122f046136f30d871c7f0fff42ac16908c97848087ffa2368c3ec14d91ffe8a2a0d8806cec36b20b5f45af247b036ce9b2e465f033f8366897e52e5704004d55810252e5691d4465f0337d0ce286a903300331c34160d2a03409ab8829b229d814f612154c2e835b90d708cbe0331034bc1aac6cd2343c6b9636825a2e1adc0d4f36870fff4354a3559197c0662035301ae016be9b4016bd18281c5f04864635a3ffd168e05a42395065e4332232f80cca0cfe06978355c0b609a0b0d09026690ad08bae16ed04004243214d918d68fff467301aa41adc1a0b090a82d7d16bc9b1c048ba2cfc124e0c7a43291b148200212190a6c8c6b4487812702c9486490543261741a4c9a421337040043532353d197c0662032f01aa40d0006990d05815a535e4099b441784098d70268f0348e86a64b759ad484af95e089d7869c8200233781a6e048044158ae685fd811382fb817c40c190400434001a641334884e0ad10e2f438ca1b001b0e0722071f8165889fc2a9c2b4c29b9147668ca0a6c8a5a30e907ea35371abb0d0586b5035b48ce64d6b9aab8d5fa6b291adc8551065f034bc2b4c16c10d4c8d4f465f019880cbc06990b91015a50aa02dda08009abf46b721ae1197c0662067f01a501a5e06610d5c04098243231ad1ffe92152c190d564b0b21988a82410010a6c85b042b4a15a1156e084e04cd2265d14fe05ca05bb25858553c10010b608ce6433a232f80cc40cfe0697819841aac04094d05815a50ad08ab704271a348200269bc348e1a890d4986a0519cc9a900ce9040046b721ae1197c06620697819841aac04094d05983f8d3d06a051adc86b8465f019881a5e0d5634ff0fff490a91d68d05869f10aa415a60b609a0b341905b04673219d1197c0662069783558341605694b6f015485bb410010b6086a646a7a32f80cc4065e035481a643416056942b425b780ab40b7642a90409824323ffd0cbc8661465f019880d4c067405afa2d79167c49ee08482bea090c8fff435323539197c06600673034f80d380afa4573a1140875c121918d68fff42cd02cd85ad420bc0cc406990ad317740bbc926a827c896b8243231ad1ffe859a059b01fc416b4980534170b7642e509978537212a42ba8183c0b45848c91c368e1e43600361c1b3e06dc33a50b2e340b053647ffa1968341a8a864a5d86a98aa78dff8363240dcce5c23fd09008425020b04098340a1a09198e06650338834d8bb1c16c119fc0d2f04cda17282b4c4b9c2d845b785bb468102d8433781a5e5d8e317e16c2322c992e24af1253322d0bc602f00b7682d8212c4133685c4135d18340ce92367d1b4c86c006c70386c0e440e3624650fdb459502cb80fd867aa1c5e871943600361c1c360dcf08fd99c58a66848551adc86ba465f0199419bc0ceb077f81001090c8edb4240223fd1f9e846e046d18808bf7041184950468831b218640c62064543010bbb8200a24392e4e122f045d21171307c12461afe8d8643600361c1c5e0e47246511904c3e04d2836011a98200a15500974191715ad04014a4685b187ffa2bfc168c2d6a080084864537264e10a9207390cd4a117809120eb7075f83b19242a8a3b06b725c48747c121914dc8c6b4cd0228f80ef007c003e2863603e4429b933388f1a451d19328537266310f840f8e03e4a5334242a8a3b028c828dc1adc876a43d821ea1197c0cde317b195b03f5029b932ca8519051d028dc1ecc87ec0c2e85334242a8d6e46b7a1ae50d748cbe03300331c0cca0cde034301a280d0a0ceb0c4b065980e90076643b4262a531bc09a60767264f02cca0ecf492b90718c5e8f5687fd83b9d299a121546b721ae9197c0665066f033acc45c29b91476148b451b014601d1c0ec707fd81fe81ebc87b64c2e85334242a98a946b7235bd0d728cbe03300331c0d0c068a034286378312209a603d0a5fd4327810710f4d05b044bb861d10ba2577e1fb699224c9701ce8c99c17f087cc3ab892bc1e140f14185d2ac1159609f305b146bfa1b19304886c006c7038bc0e3c0710060ba31a9323018d21ef6645a0b628c6a431a263e10e028d87038c8305d0c1885d92b87085a082306364c842386d1c3c86c006c3838bc0e3c0e47060ba183118d48634464b10f982d8a63a50d8007220c7ea38fd0e408d87036281c640e04463618d48634487f063e1297a305e0b62856c4c710ad78200a1c810e42916f4362836380e0406da22c305b1431b231a931c018d20b628dff038f015b115ae8c6a431a22e6c176e2e1a0c340619221d05b044af852c82fe489a702e215e0851d01e4114dc85b0451d81464146e076947afa3d3d317218bd466f2337d0ce28cbe03300331c1a3e06a9034701a042afe18a945bb21748174e142208008480447fa1188b89c16c10cbc8cbf4332232f80cc00665067f0346c0d200d570abf82dd9097c099a42e905088200226691336897b02590409834323439197c0660032f0339819be5b8a1c3c98782d770d7f436321b001b1c071023530a6e451d828dc1cac96e21cbf18244b3282fb80f42895f0a59156782002121914dc96e2047fa12011ebc8a2e03db2236c08d81723081305d90c0908da11ff05a4162f040142d8a12e00972480a1b0e06dc2e4f06c006db172784bb84e2829b231ad0d2406b40c288a86823012358617863084cda12c4080085b044cda26690960097a025e185e833081a001aac099b4258985c8c0a0b768a55853682d8260545bb41694653460f080cc2dd918f48d56433106b882d821a99301a353e0ca2317e090c8536435321aa1197c066506730349c2510245e0964180e16ed05ca04b382b3d109c1026122e849c150d055a0ad1044c0453841183912391d0d800d8706d7036182ba810df21850db648b801b711b748d8706c7038780e48609e0e4848ca121c8db6084c17538aa895d4882b1232837503768aa5435fd0d8c86c006c7038bc0e2010560c1905b0467f21a05197c0cc70354835ac2ed82dda302210021aae84094332866484cda26690960097e08130cbe033101aa40d000d6a05bb226690bac317e2dd61a9a0b608ffe2b4317e5122f17650b6304004204a12c0082c0f3e079f85e643d0c31ad1adc06be06530c7a878d83b1c929c1988330c3ff8ad842998322c55842db81e6a0802841c041d09ff88fd924b8723a361c1b0c125308b2117e881b0d56853723ffd0b2415f2451b07a98354a5cc06ab45f2c279424390c6c844e0583018311c5e8718436001b081b6c07050b93a167016742bbe0a9889c7135508660813053209230a6e431b237bc0e30054c46558609845ba38d91b1c369a2096968b06c383878829c16007ffc5d9119be86704338a19c90cc006620663819941abe0d4f034d01ad816be856943182323c0b9030be160c044e15df161b2497178409fd07224723a1b001b0e06e606c3177e8923099f82d8a37380e30099f45db06098aa084d282d82120119bc86714339232f8198e0665035481a680d6c0b7645df015a11756317e1c3687104360036380dcc06c62efd0ddf437821b000d840d7f06e70586c269416c118d68be602fa0ae6824323ffd168c05a60b9191df82432120111fe8460024c8917820025cc82e8023fe0b608c6b460d8183862f459507ffc2498232c331c338c5d685c345d840ad097440ad30fff4697a1a65197c066206730353cb944386d1c3c86c006c3838bc1c8e1019182d0a6e437701bc40a1c8a1e451704f182d823ffd16ec86a946ab232f80cc4067402c0172b82002120111fe882e0213040987ffa16042e6417224697a1a650d348cbe03310331c19cc0d4f03389728832f21985197c0662033a172b822702fec4dfc3ffd19bc06a60b608b5f8487229b9129c04a809230460122f040047ffa1604b15429b91b3e86d2436001b140e4406f92def09d702760f368200a1b242e1a5bd211b61026197c0cde090106ea06ed15088b84970c820d0441829b213b012be541e19fc8681465f0331c0cbc0ce6033896e2829b23ffd148e0b3e044784948248a19150c4c0b4f195d04004b6c0536880c854c8248a22a8251410050d920dd70220a20d84dfc1b006cfc1b0836841a992ca48cbe0d5304f013df0d67435b232f80cca065e0673019c80900957111ff040044170aa787ffa1600b2d414d90a2c0a2b0ecd061418f5099a426621058b61410010a6c8d6e435c21ae9197c06620332833780cf80cfe0330833ac090088ff44cd21331082c15710276096b88ea0b5e87ffa359d2cb235aa090892c321310401470da1c410d800d8e06cf81b980d8c08ba422e213452460134a0dcc8dcf4374a1b001b0e0d8e06cd036d81bf60722036881be01c0c1019045d21171182e860c4857841e884642ffc653411d8292e12120c3c0fff45a3015702c54386d0e2086c006c7130585a3058a82d8a18d917d605f60c1510d4219d043e043f876c8b43058bcb2d414d90b608fff428a059a016be8b5e459f016782ce8056845d581d582c948cbe06af0359c185e316e18d68d2f434c21a69197c06600663835b81abe0d6b063d230bcb2dc353d0cc406992cb50d7f46c321b190d800d8706c7038bc1c8e071020a7059e229b065018b705590ad10cbe03310353c16be8b5e459f01678b25410010b6086a646a7a32f80cc4065e034c962d8243231ad1ffe8ce606b711548b188fff8635a3ffd0d528d56465f019880d4c06b82c690c6b47ffa34bd0d328cbe0331035b81a9e0b5f45af21678872c2d7d23802d7a18d696021fff162605bb22ef80ad08569455b81544204c15400bc215a60aa0582214dc8e1b470f21b001b0e0dee036e0440c2a641005086c57ba0a6c8f5e428b07688243231ad1ffe86a946ab232f80cc406a6033a01ae016be8b5e459f016788aa414d918d68fff432d017840ad28d2f434ca1a69197c06620663835b81a9e0d6b05afa2d7918be859e235715f2459301648773c3ffd0fc28b270ed915d91f6f087608230fff42cf15b4857f8fff82002578120e889a74224811200d0895944331025ec9334562029b43ff819fc0d5a02652266912cc17921ffe8b261db710fd0c650401421e15508200a21ac885c3ffd0b243ede178c561a14dc8a3b18d50a6e431b228ec879c361929ce40660e3c0e470388029b9147447e2172e2e1a29d219c2090c8c6b47ffa1a981aec05ae42d281698122e8ceb433281ae818f48c2b0c9506c00e3d0450046b94d4867f035682a0e05e41337048642d82333819cc06a9048ba2dd908a008d7055d825f8427c2dd90bc886a9465f0d5a829b2291c08c20a86447da27bd140e13c219be86600d1d0536433481a181a36044a4523026b92afe89a7427821a110cc41a32148c26ba2a6433fa12cc266e0b3c14f6122f09660abfa1329140c13c20b608966027c217144cdc12190b608fff4232a2cf8092405744553217200b8c18c208008486423101184081288d7122f05b04a98899b87ffa4a4c7e74269c4d743ffd0e548b270e8d0461122f059e0c95155d0a6d040042d82255caabc28ac14543b9e08ca12020a6c86140292064a8200216c112ac04ca0ee91019246506c21c8d06c01aff086f082306c0070d923c85372241d0a92120a09a813a2250e1c620e488d8e1b750ffe03fa21e590be03eee20168a6e437321ba1242086c003628253c1afe0db6036c951287ff0fd7836006e6820021050104e13ea197c339a2a0e05e216ed0fff478d22c9c3b243ffd0fec8b270edd0fff43eca2c9c76b418d918d48634430c90fd86ffa1c090d8006c506bf836d80db211032a250d7f46c321b001b0e0dae036e0440c24244b802d0c1005121c84844242a11d011d6049142330411838f24428942c13504e7c16c113368ba7099506b8242b0a6e451d0134921fc92920dd106c01c3705b0425f017440a10862e427a099682d305ae82980c7a8204a19790cc28cbe033101a980d70121525d5090e4537224ec127c153222882d7e173413fa1b0e391e0e3c8720436001b141afe0e1b29ab0486429b231ad0cc28662033a01ae0122e8c7a4523814b8a66c1ba0925c121919cc067a097a091782ff22e6826941b086e7414d90cbc8661465f019880d2206b8294b04c50627850c82d8a1b800dcc0e2f026921825173425da24681c6609e013e2197c1a4608128cbe0cbd0d1b06af018584fb4301c0c04263a22981a9a0a6c8977052d014d9148c095f0265233f90d008cbe0331035b81a4c1215150d0e1b48d321b008cac3ff81fae8bdf0f290ffe0a4d01e6117bc3c9a1ffc0bdf02f88fbf8200a16c51b5c86d9436001b141afe06e808c821349098804c524570a6e451d814703cd410f83ca410f8775410f872dc10f874d412e45c341b140dd0480208008486429b216c118d68fff432f0333819b60ce6033d019f80d120d3e035481ab00d620d6e035f050891a9c86a843300199419dc0d0e034e0357c1aee0d270a190511c122e8525024a2513818f485a5052f81804194c8a8642bf227191756084e028102dd90980840942fc13da82d8217e409b285744325227b80b9430ba0800853642d8231ad1ffe85a6052f04bd1286a0c7a4293017e409b285744417817280812842625c705b0430085094653412190b608c6b47ffa1678167c128b08e7831e9122e8601065324bd10afc89c642c493078243231ad1ffe92ea4a09a2d180b5c859e059f04a2c18f48917430083299161c4bd208008486429b231ad1ffe93cf4932216980b4a11cf048ba31e9252005f909ed01025097813f74593010c00ab413424427a198008e4869202880296854344e3925e013e7434e234e91a76869e433001988198e0665034901ac00cf00d7a034412ff82d8215d115ce93a002bc01929109e85c8047b02a9909288d2b43310cef8200212c009b28d0f43442331c0cca0678034f01251105c15d208008486429b231ad1ffe9372452f029bc0a700a5a052f84a2c122e8c46063d216b90bf2138302ba22b9d0af0057a09c584e39275c84020230020a811cc0494447da33b90cc0337e080085b047ff01025272e13a003252172016ec8aa645d7a34a9179c86601ab705b0435e235e90cc40cc706958343c154c85ca09b305b04270025fc135e8b764687a1720198e0d7a0c95134242ca21980352410010b60856402a80154416ec840944bf8baf8200216c11a748d3b434f21988198e0665067d819e01af40688024a2192909b285c904f7134d8200212190a6c85b04635a3ffd26260917459f014940b5c85a5063d217e4266e1342433001a480d480a8642ca24d311a748d3b434f21988198e0665067d819e01af40688024a2192909b285c904f5010584b5410010b6085744573a15400aa2057a05bb2102512fe271a0cd80cee068701a701aee0494426ca15d10c94841804f70464829b24c8409288cee4677a19e10cf2866003310331c0cca069203580343c1a760d7b0543213650ae8864a451382e58617414d90b6088fa023001184150c86924330033e81a1c0d77026ca19290b9225aa0b608c6b47ffa169825e885ae42cf031e90c020ca644e3215f9141c0bae188f06e603631200829b23ffd0b4c0a5e257d053647ffa2cf824f48525047d04948243214d914bc0538093d091787ffa169849d434180d124ab60800885e02188409853722fe814ac26fa1ffe8b5e42d312e682f1129187ffa2d7d238a2d7a18d692de1fff0d870df105b145bb92dc8968046d096cc18d918f605fa252d05b047ffa4b40242a05ae4353232f81a7c06a9259305b046b7a1ae10cc00662069f8355824ca15fa0cc035be0c6c90fe0304a2fe88fa41005090a84844233023a8208c4acc49d416c5137c9053430282fdc25582e1a0802890e445f022fc483c33d919ee866006638341c1a2c09a609c306364304a2fe80c8a8625195d0fff4757a16443a4436d91b7486c006c701c780e4844fe0b62856c456ba2afc157c118705c32173030641810304c1b0011d64412164e3b6a0d8a1c82177e2dda090c85364635a14940a4c46e20a6c8a5e052f91bd82928a86836101c9832741c85223244ca0b0449fe1ffe8edb45938fdb82d8a15b115ae8554249305a6122f0449029b216c118d68fff429282cf8150c8494452f8118418f485f90325213650b9230ba0b608c6b45f3817d057dc1984204c18005bb414d90b608c6b47ffa16b90b3c0c7a43008297c138c907d065321758623c100510ee086e08230d26150d110d08030722038c905387ff01ab81ad405e618b705ce170d1190490304d2855f0b8685f78309c325448cc38cc293832543ffd168c3f3e122e8ceb42d2819940d7431ea155410461bfe870143600361c0e44071924650cbe19bd046e08130d870e030d871b9f060c48718c17841d122c8537212a0113622ea08541046170c84ba0823040042d8231ad1ffe8b5f435323539197c066006b7034381a54069c06bb831e909b285744325220bc0b922a9a0a6c8c6b47ffa19600cb231ea121c86e6437421b000d8a0db6036c8440c092284740909040142d8a25bc12dc0b86426304118200a464109a484c4025c04118200a21ec087210460c6c8c6a48ae843c8304c43c0322c16c11ffc06990357015a10acc85c60bcb0d2f434d232f8198e0ce6033891d48200a41590e208d8e043b821b80d8c10460a6c847e424021444473432f80cc40ce606b70353c16be91cf16bd04864240223fd124c0936122f04864635a3ffd0b4c05a5048ba2cfc63d42f5c179e2e1a1b0c10460b4a46f61b0e06dc220705fe0c1306c01b6d0fff42d202d1c090c8c6b47ffa2cf80b3c0917463d233ad0cca1aea0b3c31ea14dc85b144ef0464109a48c17425d119686478194063d4326c296416c50dcc0e2f23370401470da1c410d800d8e06d701b980d8c0485426921078208c1831182e9190426922e68176c2e1a08028dae03730121110ae0a6e44ef04d182548a6e856ba15b1182e860c42ed017305c3410051c5e871943600361c1afe0db6036c01c048b9c10050e448e47439221b001b0e0d8e06d7037fc1b0c0dba02b621045220645960d8038be0802871e439021c850d8006c506c7035fc0e0406da212b083e090b0401436c01c040908842c15af0fff45a30af786bfa36190d8c86c006c3836380e3c0e47038810fe848ba2d3863d412190a6c8fff44a38129048bc169463d432f86b7416c50bb4158614dc8606083d029ac2a64277c537419886a7c1005121c88cf0467110882d8a445031b41005121c87224723a1c910d800d8706c7036b81b0c0dba223d0401448721c790e4286c006c7035fc1b6c06da223d040144872386d1c3c871043600361c1b1c0dae036e01b18090884854208a11d087fc1b003914363811d6424a14dc8a6a05a784a28635218d10c4c0c4e0322a18605c3443b0322c10e010f41046087410460d800db6220704914208a1b711b0e361a1b5c1212121c8a6e42530253c248c1198248c43ec31b41898322c31385c3418d121f00ca70c8b05b14635218d10c3005d9170d0c6a487803258322c16c518d4863445cb818945c342cf848bc31ad1ffe86a206b701629168e31ea197c1a9a0b62863645fb017f0826c1005121c8722439221b001b1c0d9f06dd0117111748429215b0401471b2429d1b1c042906d3045c8200a24391c5e8719471b21b001b0e0d8e06bf836d80db00da6216d0401448721c891c8e872443600361c1b1c0d9f06d7036181b74045c445d21045083808960240a1278248c243911d408a70240a24ac248c1918322c183120f4305e121c8e2f438ca38d90d800d8706c7036d80db00da60240a11711174892b04538491847384918353232f869f41045090a883e0ad906da0909090e44750229c090288ce09230a6e431b242110c0406454455a326c0a6415320b628b8642e6015b115ac8b2b0ac505fc0c8b0536452d025dc4e3416c50c6c8c06060382e190bf419160a6c8a4604af84d98200a417d1b0e0d86070f041911c6c8d8e06d30117111748454044b841182d8a1831182e8bf706030b86848721b440db8045c445d222a8113412460a6c89d7207d05b142f6017a05c3416c50c6c860c460ba2fdc17f40b86430106458487229b90da206dc037c01c6408b888ba43062226809b80491449f854c829b2296812ee1386080285b144b7025bc801c36383884198833a416640fe44066121c8a6e431b21b991b9c8dcf436001b081b0e0db606ed01c880dd806d1037c040542032054c4533814d009228645444d02fe808b489c7137d0a6e431b232dc19741916121c8a6e431b214a814ac0a870248a191511540c0709d5040142d8a134909a2896e04b782618130e0b864208a1c411b1c1b1a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13588 17683 == pos 8 ||| neg 39 ||| pos 42 ||| neg 72 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 39 ||| pos 42 ||| neg 72 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13588 17683 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 39 ||| pos 42 ||| neg 72 ||| pos 103 ||| pos 106)) (b8 : f 8 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b72 : f 72 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 79, 84, 145, 206, 212] := by
    by_contra hno
    have : (pos 8 ||| neg 39 ||| pos 42 ||| neg 72 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b42 b72 b103 b106

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 20342374506501) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 21442020368391))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 79791760605869319544422404))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076))) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 87420906365063) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528357404677))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 101716168335497)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416622097)) (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802102669479)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 97926681115943860034904130))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 1630279)) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 114912455614661) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412305)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301)))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134705007206597)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 132507192107217))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113038991888536552793096246))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))) (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4522399) (.fork (leaf 4424097) (leaf 4456865)))))) (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4440499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4555187) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4424121) (.fork (leaf 4456889) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4538835) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4522455) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4473319) (leaf 4506087)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 11543601196))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d2911948774c2ba63ca90ed982ecc10660a33045987bcc2ea21f510bec87f643a421f4112144f2a6100217890a8e82c243a1229c90b94822cc14920833041885bcc2fb20b69059082a024653173304d98a7225a5308010a8e87ecc18e61dd3041985ccc13661cf30fe985d443ea20b090e8485f643fb21f210560890a616d20a809c14c30042c8215e105d585eac15d52fc99f64824742d961ecb0419828cc3b6614b314e44b7262aaa09090584876943ee129c98aaa831943c0a21489f64c555418ca1e0519648ba24559339e10ed94cb262f120b090e8487b242e520a489264c5e243ec609ed0f768832614921d6d0e714bd262aaa1f630fa98234c2daa1ed50e718f52629561eab0ee9878cc2e6609b305398852616121d090bc485d443ea20b2905648292264931fbd0ade8257278930c0110c082b84500124498bc487d8c3f6614ab05248738c2ada1543112849e2658a20a8c9dc4c7a445713091105244ce2613da0a4891c4c5e4c2ba93d898ee9820cc3f662589845985b2c5313091d1744878724313096b12808ea225d1317890ba88d2243ea13a8985d5831ac2f560a6b04a38531c53c13489845485724149138898b03893c461130a6b0a4d88a827e130c010f8d8526c2f560a6b048d831ac46130b890558859025a1317ab0f8d4d42614921ce30539878cc3d55310986348555242131ced0e664f82678121d891178823c43e3623c10bd58251c53c13c09848d85c6c2f56156b0fa385d1c53c1300986008747457620ba10eac8978413e93bf18fda827d47be215cd0f864f7c611c61fed1fb04d7c63aaa1d1d0f828aec412721e83048c881c25de31e131b78c764c39c526f18e8e857d43bea157512f048bc63f121d8905c4823c4638124f1860087e24180e1607048385eac14d6156b048d8526c12d61d8905c4852c4156235718a64823c42c8139718e8e8556c3b0e347090b8c3004180e09070bd5855ac1236155b04b582e2412722c718be08590268e309830f418aec412721edd1038c5cf412b93fb186008246c2ab61d890ad08aec63aaa1f050f1c48ec62f560a6b048d82eec293615f51150876843b1121b18afa877d43d060983059e85b7412b92ab186008761c2f0e17ab053582eac3e361d1b0fdd8e8c261630c0106038581c120e17ab0535855ac12360bbb0a4d825ac74612d31860087d1c298e0ac70bd5829ac2ad6091b05dd831ac15363a318efa8590445422fd09118c3004128e0b470ba385eac3cd6156b05d5821ec2e36344097e8c7f04171137d186008746c3f762bd18ec4876842be923d18ec385e1c2f560a6b060387d1c3a8e30a098e8c73b42fe921d185d5831ac12d617ab0535855ac128e14c704838c28279a30bab0635825ac2f560a6b0ab58c346128e14c704838be425ea3156d04b689d46149215ed0e714ad463ec60c4b0a5585fd45aa31eed0e714d54639e214c892a8c30043f121d870bc385eac14d60bab0f8d8746c7a213a518ee9852aa54a30a330f954c9462f5217ec9128c2a34123a2c518aa585f4c1595245184aa822d270a30c010fc4872c411623a609fc8c29ac29352f918e8e8af8411c52791860087e243e8e14c7056385eac14d6156b048d831ac15363d1098c8c30043f1209470ba385eac2ad60bab0f8d85c6c7a2122918e8e85d8c16c61f230a518e44412b92891860087e24180e1607048385eac14d6156b048d8526c12d63d118ec482e242c821cf112504e4463a3a08e304ee8530c18261f470bd58246c17761d890ee6827d2442317ab0fa34f0462de209750ec48a1042be938118ab585bc4408130118eaa879543bda1fa897f0c74742ec60b630b618c08257c3176305b187c8c29462de186098530c12b925e18bda8257273c3083304594a7863a3a08e30bb182d8c398616c31370cad0418253ae184718730c39260b4c9170c828411c53ce18fb082b842c8134e18bd587c6c454138e18e8e85d8c16c616c314604fd863c9a154d0449823b24ec315c305a685db42d2614c9052a822d25ac315d50aca829224ac309f50ae68793252c30c010fc48762417121cf10a5882ac474c314c90b208526c44c30a6b06354f18618021f890e8e87fb41236151b058d85eac10d61e6b05d582dac3ef61dfb043d8590415621fb504fa879d412ba0add0f6e82d3418421e2904764da863e8e23c10bd5873c46543091b0ec448a863f121d550534859a4299124a18f988532271431fb504fa4a2862d4617ec9850ccb0411c520a18ec385e1c2f560a6b0fa38751c5643176305b18730c70413d2184718301c2c0e17ab05358761c128e14c7064185d8c16c61cc31e604e88611c61d870bc385eac14d60c070fa38751c618138218f918304a504314a30e5e4c0862946095c9010c730c3bfa176304a385eac11b609db19e0c2ce43bf123c18fc487d1c158e17ab0ab58246c1536334098e0c52c4299121c18fc48761c2f0e17ab053587c6c3a3633409960c2d8c59823cc185298304a59831d1d0bb182d8c298628c18e9e82572618317631060cbd047e831f1306094bd063a3a176305b182b745683172304ae4cd06299214b105c44f50615da1ce296a0c72f412b935418afe825724a8315550ac8830142ea2080d162085cca5c831dd30b994d9062f56091a9320c5bb414913a4184c18a9064f021e829920c2e84154922418a788532278831ccb1620c774c189534418b2082e243f821df49420c2c6c60831e6b043d481062e361d889fc0c55542d2a1699057c49e063a3a08e30b018780c12ba09fd06094b6062aaa08150574876e27303160304ae4a6062aaa08051a40486063a3a087d0ede825726d031d1d04718260c3d0615fd0efe8f20612ba2c8185018304a690315550b4a85a643ef12881840085e243ffe091f04af879fc72012701840085e24151e0b8f1c8048c0618021d1d060c82864700125018ab58241a72030a81052487f4c4203083306394f8063aaa08e3056987b4c18253a0186008747412721e39060c828642cb21e591c00c2574500316410483855ac12d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d90e5e489d63c7e3c7584c7857bc6f6934758f3582d1a48eb152f1c3ac270c2d6217630fa28fed62a8e2fb58435878ea6f6b2da519728ce54772a22911bca822346a4a36a1182a8583416063ab498dac5af4173921b58bc4855543ec616150f0a8d422756b1555063487cfc2aaa14d305328fcd42f9d24b58b5c8e2d63e6617d30ff94c2d610d61ec70f494fcd62b223334979ac5e242aaa1f630b7287b942ba933358bc4855542cce0a570b4f85ddc127e0b3f0fa7858fc13de3fc516ea824443c220a490aca827b45b8a161d1fea8774c131608cb0aea8785416d93fd584008574c12e6084b062582a0439520bf50b9087fd25bab17890aaa8fc9416a217330f99852cc3ba617d305198212c189615cb0f3987fcc17161ecb05fa8cd54103a09ed18aa829242b8e161505e485eac3fa2091b05c44cd562a3a161d1612830343fea28a50b1e8a5563dd20b9c98aac5e242aaa1f630471853b413da1eed05248738c2c2a0a130aea8304c2d2a0b5304d1829ba60ab3c111ecc8a5846c820baa9bcac7cfc3a5a0c3e9dcac5d1c7022319099cacc424432a1d370596830fa6b2b29950b9682cb42b7d2995859b874b4136d2195954a89a527d2b172d0e9b4ba563e2609b105a649a563a6e172d0f9f4aa567512262517f08f664128e160d058185eac3e8e15c70b1f8bc527e2b176d0f494bc563a6e09ef0b338555418ca0a57168a48c56153215d89e8ac22442a512d158ab082cfc722925158b7482a02722b17cf0bc4855542a3a1f630ac885d442e661f330a598774c2fa60a330fd98312c29561ff305c587b2c7bca09ed1fa2829242efa14fd0e678cf962c2a09110adc4f7962f1215550fb18db946432161d0b4f88796584a1d6d0a898b5826dcb151d0fb187df411fa0c0c9972c30043f121d1d0ae8877442fa21e490aa488594142e172d05968775c3cae2fe104a38551c2f56086b057d8ac142f6a095d0a51879d4105921658e8e8238c3fda0b89048d8546c2e3617ab0435855ac15f617fb0fbd877ec2e8e22910eeb874b43cae3df10bda825743cea17cd04168594c2fd92da5860087e24554a15d104ab878b42a5a092d0f2b8285c3bae3c0905c44aa96458a092d051f48a9610020aab1f92820cc3c221fd305404a2963ec615130489876e27e4b08010a5582aac3ba608330b9987f4c16a21f5105488cb126a4b0c0105dd821ec2f561e6b05d587c6c16363625917888c224c4b0bbb043d85eac3cd61f4705a38a782584b1f6304258312c29560bf50e718200c18193fc5840087ecc18e61dd3041985ccc3fa617511ee2c318465892dc584008732c3d961dd305198574c10960c4b0a5982fd42ea21ff504908cb163cc20a809162c28fc3c5a152d0e9b87cfc187e28c59d448f0245a8a0c009fa2c7d8c11c614ed0f768738c14260c1311a2c7c8c16a53d45982082d1a5a8b3e0911844d51665d22a450beb4e516180214e105b085902428b173304598774c10661fb30ed98cb22548b3ce106004c9162f121f6304b6855b4770a0a49168287ecc3b261dd304d9874ac16120c8d05314ee162f121f630b94857b43a121ce31ac2ce94413652585840085e24399616cb0f658774c10660a330ae987ecc3b6614b30e8482c242e520a49041882b247f512885859f824fc4e09208591508fc1645e229609782c7d1c2f0e36809382c799c2cae25049582c7dec3bf63df09182c577412b93d05845e825725a0b17891d4c87d8a4a0b09ed144c8eee44732169f1302830fa5c0b2bb11df4824e24c0b0c010bc4855543ec6098f19cc85ddc115a1eed173c829243f660c730ee9820cc2a6617330465874ac3fa60b6d05098784c6af21e410b20825d471f20bbb063d85eac2ad60afb0fad8aec412b215a10537830b4174a0c2305314e3e63a3a08e31804827d42ab617b50bd5825742e0e1f470eac8304c140616a30e5e4d5e610021555054085a443aa217510b02854425cf317890aaa87d8c39921ec90eb68738c295631190ee98581439aa0c0504d987d3c2f9e0b091d008d0643a6d3bb98bc4855542a3a1d1d0fb18247439960acb0b6587b2c3ba617d30419828cc2ba61fb30b258572c2a5614ab0fc58552c13561db30b95852cc14921cc919cc85d344f32098f0b4f85ddc3dda1ce305098245451b239d91224830fc115a2c3904ae85f74173a09430e89875743cc6086305d282c8a58730801060085e242aaa17b504fa825d42c821e41048c82a04127216911a0c875442ea21d37056487354161139d98400854742b6a32d9061f8550c3a261e8d046e85304176932d98e8e82234115a1db504fa8557471b31e7504ae4a36618021f890eaa8747411c60bbb0fdd831ec2f560a6b0ab587c6c3cf60afb0fa38571c2f0e1f5b0a648304c576209390f2a8fe6412ba1edd048c8320c2c820a5304ba85684185a0a2d045685c327f3316a3050182d4a6f3309150e8949e661002151d0b5a82c3267331ced051f48e6612da39989eccc22b43bea0c0104568f262733317890fb1855b443330a49053987bb43c661eab0e714ea6612da156d1a844ca663c660a72914cc77d4793326f1164cc7ed42c8134998ee9826ca49331e7105404e26614d61fba944cc75543ff21d050b8287c14161e1d0f0adb8b4642e661dd30fd98d7a25a3317510fa882a4412221e1113804c46629561eab0ee9878cc2e660a7317444e86612ba2a19848c85902643315550fb187d4c11a61ce29a0cc7e242ab6175b0bd5879ac3e360b1b11508532439e21d889df4c30043a3a0a19060c8f7a612ba1d590b204d7a62e6614b30ee9828cc29561ecb1264824725dd30c0115d8824e412b216190b204cba6180216e104708590259d31f890eaa8238c3fda1de505f2825243a920969045a4dda611c6176310e8883041905336984d68862246d308010fa885d442e82152105404e5a618021d550ac182f9c3dae1e0f0b8f85d7c16fe0aff05ff8293c3d7e08e50b7082384135a21890b204c1a62e6609b310a44fea6150215210ea84dea6100215550a8e831943c0a) (ReplayFast.packedGroup 6 0x1f630fe9820cc18e60aab05248738c182a099510514e68e3f121d550ed885924185217c912284da8e2eb62e049351c5e243f660973175e829224547094105a84f28e17fa1edd049c4d28e2966358305198234c171615d49051c55542ba61fd30ee9820cc13160aab13814cc8e18020a070483821ac2ad615db04b58e08c2c8131238ff68260c17ba17b50a864d88e102a26c29311c5b0c2bfa17631d3e8320a44471eeb052d82b6c3e222a829211ce2642f0d3823860082fe43d4215f89011c77ac13b6085105fc4df0e2aaa081505748e70c2bb133c392a18b70c2fce387c96e1c54fc418535c38610831342a5139c38e7982bcc3ba617d30b058742c6d870a850fc249b0e100215550b4a88e0c18c21e61115282a04643215d30aea8774c131520c38f338cbf27e870a8117a1c774c2ba53743850a857524e8708a306094ed0e2ea22b438aec8cd0e116608330b794f50e3a260acb0be9826aa4a871d55059a8799c760531438e8e85d8c16c629e10b6187d1c12ba17ab045e8556c57613c4394ee8257258871e03050182b624887155505228542c3a161dd30be9852ac2b16270293c1c7c342a993b838e8e8857412b933838b0187362470715550b4c85a54590535838aaa87d8c2e6614b30ee9828cc29560b8b190c8738c132a15d49541c747418f216790f6e8526259071555040a82ba42bb228838e7985bcc3ba608330a558762c4e0732190aea4ec0e3a3a08e31c3e8997445421f1b0a4d82a6c2f560a6b0ab58761c2c0e0ac714f0873f415fa0c829501c7ffc2bfe09e70a8f853fc4cba3003197e8c7f44541300386008755411c61f350e6985b4c18261f470a6382b1c2f560a6b0ab58246c18d60a9b1b124c7f629360a9b0535855ac2c0e2f6c937ec301c42e217ab1fd84cbf649e228c4917ec7ffc49fa0c4f0f3e87a3a49fb1fff04be875f417bd30fd8fc48762417120af10a78852c47e1214c895bec30043a3a091b058d85eac3cd60bab0bad8aec41272217d84ac8556474312e7d8a7282d94175d267d85358581a74fb2bdd0ea34a9f63aaa14e50fb28793a78fb1f890471877942fca24749c3ec747411c608430f5b899742ec52fbd8f3585d6c5dd127bd8a8e8200c3f260a0d057c823344b792dbd8ad285a542ba925bd8be2824f43a4529bd8b8287c143a1d21bd8aad825ac5dd12ebd84f6872a26d7b080105308258415012abd8eaa87cd46d423e009e5eca2f4111608330505492f63de2393c9c5ecd4f43aa928bd94c08dcf42a721f0b0be9857ca6e7b15550b4c85a543f892b3d8eaa8268c18aa33dc9e9ec2eec69c235249a9ec77f4112a16789c9ec755413460c550a52822d43a2a16849b1ec55843a122ac90ba84a8f615021e990fbc488f611c60c070b038f4842f560a6b04a38531c16c617630f918fd026fbb1ebd18da49f7610d6151a9deec746c57bb0a6b0bc34cf767f320c2d0552825d429b135dd8e8e85e7453b939dd8b8c8731253bb08e30571827f465993edd86008761c2f0e17ab053582eac3f7638a10b204f3763a3a0b63172e85d8a49bb354106414e37618020b890ec487cc47ebb0af10b204bd7671c21e829baec7fb42f6a16c30bb18251c2a8e17ab0435879ec3ef61dfb0f86823b42c99215d8bda82dd413e92e5d8b618728c12b9265d86008251c2e8e17ab0ab582eac3e36171b11508d89270bb0c010fc4857443ba215889fcec75c439512f9d8514876c26f3b1f890ff687aa417d92b9d8ec385e1c2f560a6b0fa38751c53c1259d98ce85cdc2e5a0c7e98cec54b4125a09b69f4ec30043a3a26f10efa857d42f6a1fb504ae82cf43d061d870bc385eac14d60bab0fa38751c2c8229e104ab824b43bad2b1d852b8d7b47bda1e3f0f33857bc2cae0c3f0596874b43a6e1f3f1d0e88a84772a22909d0ec7c6c153617ab0ab58251c158e2f909a0ec74743bea15f504ba879d45562095d0b6e8260a6fdb1d670f168559a77db1cbf0f16876fa67db0bef0f1685fba7bdb0c3f0f16828fa6bdb088d1a7a8799c3c7e16570b4f85ddc167e09ef0af78fc343a6e376d051f824b43e7e28c5115087c6c153617ab0ab58251c5edb0ac714f04ddb62aaa388d0f9f8534c14ca296d0b068243418d215911fe28b9b252db1d1d0efa857d42f6a38d89736c30042f121f890eaa8747411c61fed12268da84449a3f05048d8546c3a3617ab0435829ac175608eb0ef58566c15f617fb04c382dac3ef61dfb0b4387aec2f0e334d1816827d42f6a1fb504ae85904725a22cd1196829243a5214c9052885e842e7a08bd0641830b42fda0ae30ea982ff43e2a08b49196c5e243ada15c916128b90416a1392d8bc487e243a3a08e30a76827b4185a0a49045e874f42d461cc90bd08320c182614c90ed4877f46669302d860085e243f121d1d047187fb412ea17750f3a831442c82095d05588f334169a1e6d1166827b414921cc90a64823b460221c931966c240c190522cd96e285872799b1f890eaa8747411c60add0aee8570c19060c2106098554c602208b50b1485322669b0c010bc487e2439e216f10a648590439921eb10fda8292413ea09ed0ae68b7143c9a324d8f3685872449b1f1b1f848b1362f5616f119504913618021d550e8e88a8414d216690f8d8226c293617ab0435829ac1236177b0afd853ac17d616fb0635855ec14a2348d0b2085bc412ea17a10ac4827d4109a17b51e82820b2691b0ab11df885622711b28c517f088a84411b2d0904a34fc362f121f890aaa875543a3a1f630471821a42e5a152d063287cfc147e3a8917f08f664128e160d0bd587c6c3e8e15c70ac8855847f8a17510b99852cc3ba60a330425852ac17161ecb05fa8c86465ea14ed0f76827b439c60a49050987324182614c90f2a8fe647e8a095d0bfe85ed44a820c7504fa4cbd62f1215550fb1887942c3934f585dd821ec2f561e6b0f8d82d1c3cce3b750a968f5d43a6d3b75851f8bf843e7e3e951ebac78fc2cae15ef11508d49272eb1d550ffc874142e0a1f05059a85cd42faa09350f33889d264eb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb0f8d85c1c3e8e17a1115088214397a1f9110e08546c2d4614c90641821ac182614b105498724c13d61e9b0efe8f45251771d55047187fb412360a870ec38a7ac2b1220850ec48320c17fa084d044d829a415c6086b0b7d87fec2fda17cc971dc7e243aaa1fed0a9a874d417aa0c351ab587e446bb617ab048d87a242962084d0a648226c2936086b053585bec3ff60c6b10f98a2842f9935db8f8d8236c13b60afb0bfd85c1c3e8e15f9104d82ce24db71d550e8e8238c177617bb043d8f0cc2f56086b0f35854d43a6a0bd5061a8259417561deb0f8d8566c3cb608db04ed82bec180e16470fa38571c16d61ec7058d8916c12ea16f117b587e446ad6301104ae8304c13fa2932922dc30043f1216410fda82ac43d121cf10428853247b360b391e9585c4418413d9b84fc8ce0c4045359b8eaa87d947865399b8eaa87d9463163c3315d8824e43cb22a9b1e0d830fa55371d1d048c8257471120c3e964dc576c3bb6086b05358231c110e3daa904dc30043f121d1d047187fb42f6a095d0b01872f42ff216a30b5087e44182617ed0a64877f42f9a176d064187e34616a0b86950dc738c3d261eed19264f06e1802388918048ce2a48371d1d0f3a85dd42b9a095d14e5857742a9937eb8fc48747413ea17b5042682574105a17cd0b01822f4175217f894f5c238c12361d871042856241906089b054d821343bfa086b0ab585bec158e2dab04164e3ae29920ac70ab582a6a41d70c831dee87a225ed71f8905dd821ec2f561e6b0f8d82c6c299214b10f444d5ae2eb216031af94e5ae3f1208e306038281c2c0e17ab0435829ac3dd6091b052d82b6c177616fb0a4d8531c3d1209f50a5885ed4109a14c90f88852642f9a1e790ef68e2aa47571e591ed5c72f45b5716a306094d6ae2a3a1f630b4885d442e661dd306258572c29560b9d0e71859d43dda1ffd05064f2ae10021f510b1082d4249570c831c55c77f4182528ab8e8e8308416d6176b0435829ac2f761edb04fa879e43cea35409e95c747411c60b1904ae879d42c063edd0641877f41772362b86098808c3bda3f989515c2c6471b209f49115c7e243a3a08e30a4c85e742bfa15dd1e4585ff43c060c130f49879b42eda14c91111873c42df21fa90a76828347882161c94e5c747411c6095d1e45857f46f1631229365c570c18253acb855887ed418421e8904fa85c442b9a3df09265c30043aaa3d3d1c448aaf452962f4b8bd58246c2ef615fb10428a584293616690535831ac2af6348d0b204a52e18021d1d047182eac3e361f470b2088a84410a1fb512a88546c13ea086b0f3a8741c12ba0b190afe82f741906378b8ae188f4a4f170b890ec4852c46aa1338b8b2088e2e17560c6b0bd5829ac1236149b10424a62e3cb2095c98c5c75542ab6175b1a0c85eac3cd6166905d587c6c163635d29e45c747417560c6b04b585eac14d6156b0ec38531c120e3e01126e49c2e2fb6153b0b4287c9266171c91052448c2e2aaa1f6305aa828542c4a1e230e714a42e2f5609da9885c5eac2ab5210b8aad85eac2a752e0b840082a043ac215d30ee9824ca64172c0b05ce4882e14923c0b8ee987eca5817151d058e857a43d7a17430eec8311418c615c5062c4dfce2a3a33f31df9c9b4c63e52bf397a1899ca67e71f5119a187f627be70c8304fe8f1826be717a10bfc873ac14d61dda98f9c7af4173921f386008799c2cae0c3f0fda859042de21e891179c213410593cf3840085e242da21d170b8b8725c15d22fb29079c293c60e629b297b9c55543e9e098f0f978d88c14dd3373848785cb417ad3d738bbf85cb43e6d3573846f85cb43c6d3973860087f0410421cc490b9c238c2ec60b6305618e0824ce73dc504004e9ce3aaa1e670b2b874dc16ca38891af64d1ce3d0a1f449239c924c16a1387384a782ba4139d3073954985b3a40e71d2f057485d3a5f6708010bc48555415a21ed1044b85c5c392e16971b9e8205450c6178494d9c28bc62c616990bb74face1002178917998774c2e661cf30e658587451660a810fe9820cc18e633889459c200418c215d90e9085d425e6708010bc4854742ba61fb30ae582a0414920b9d06308724417323b429499c7e2411c60c130ed18570c3d26176d0a64873c43d12178d04164f0ce1776087b0bd5879ac17561f1b058d88a846ba53fd385d5831ac2f560a6b048d8526c45421d8891e9c780c18253dd38ac7874b43c9d35d3860087e243b120b890e7885bc429921f310b204db4e167209f89369cbd4c2a393ad3840a8ab4e6b060b509969c54743ffe15610ba8822cc106616f3041587f642bb20a3d04de4bd4e3fb20a3d0aec49d4e155632189da9c74742bea0af516a985ed473012d53860082284394217f89ca9c55843a6d29538bd58301a62a715d30fe98f94e3ba608330e65831cc74a70aab1529cc8647b26091c9129c55542daa3d49190c4d14e100217890e6587b2c3ba60a330ae987ecc29660a810524858443ea133938b20825d415e93d939264878725b27221104a34d64e2f560bba92c9c774c2956321894c9c52cc428a0a330f65878725d271dfd0f494da4e2aaa1e050b028743a55270a4f0574856ba45271f890eaa82aa42b5208b49249cb90410153893860087e243a3a08e30ff682b8c1406095305298554c12ba2e1318f18e84c299208ed0f428593413e21f0d1920830b25c271d1d0b6e8777462453a13860087e243aaa1d1d0ff68c78c299208ed0b2682d343e1a1db10af8830b412ea09a10a8687ea4130616350f6e85d125bc71d1d047185b0c39863c8094f1c23b4169931e38fc48755475c60b4d061485f2411693ae38fc4875543f920929045a4f38e11861f849671c238c2ec60b631c708730c14a6160706098bd8e14d614c69bb1c55542c0a0c0504a74ad8e3f12154d17ce859327ac7094705a385eac3cd60bab06038da8a62c715550a8e87d8c3b060b830fc1828bc2ede15af0b6785a54134a0815041287e1450c7170b0ee98542a40c71ecb048e4fe8e3c221f4e97d1c5e242aaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x289f8fc4874743fda0b3905fe82fe415ba085105a68592411d9231f8f9c8d47c5a3f33990f0e4d47e159616cb0f6585f4c10660a3305b985bcc29663c6f0ba882a64292217f8910fc20042f121d1d0aa68793415ba1e6d048e8732c159616cb0f658272c3ba617d30419828cc3c661fb30e9982acc16e61db30b79852cc2f1623af0ba887d441022149114b78bcd47ede28ef04c74d3be1002151d05b48965a51df08010f008a7243a6d3f6f9ab78276c2bb617ab043582a1c560a0bfd0e6487ce42a21356f8bfc82fe415322e6e94b7c5554131e216f853283194136d2e6f92cb8b1bc2f5608db059c87ce4131e3c6f97d78547258df151d0afd82a1c7be20bfd0e6487ce4775e2faf8bec857643eba1fe89dd7cd5143a2e1731058448ebe486e15549ed7c30043f121d550b1a854d4515e0c0705038781c2f56086b0f35857ec2bb61d7b16a987c342c821ec10f2687f247be128af86008a4bc3e1a2bcf055d85aec2f56086b0ef58276c2ff615c70efd8b54c65ee1ec10b204a4be18021d1d0f3d825ec16f617ab0435855ac2c7615db0ffd8771c14762d531bce8590416a609c10f6082d14398a1e85056e87a8c12b92bcf8600855543a3a3b4f0f2182b7412ba3a4f0f608e0a439422d530eed829ac110e1cbd0611890dc2f1215550fb18c53c131e16e50f728227c14ca15d505318762c4e9f08330b954ed3e18021fed0aa68593463c61ec104768e0a42bf6290b16a94c53e3a3a1e43056e82574749e378f0f9f4e93e3f121d1d0ff6879343f922b05043587e6c2bb61ffb0ee3825a46f3a16a91fbb4de3e10020c010bc4855543fa21ec11c14872845aa61ddb05358221c397a0c2304c78299414c61d2b0b95822ac3ba608330f1987ecc116616cb0bd985d443c3a091d058482044182e2e889387c30043f121d1d0ff682eac3f560c6b0b35825ac2f56086b0535879ac2ad6081b055d85dec2bf6084705f58576c3ff61dc70a4d875ec120e2d530f868cbdc3d82382914fb826c443ee14c904768de742d52164d05a985fe415ba3d0494fbc7474596e2b6290fbc75543fda1d6504d8822d411da15450b264cbde3f121d1d0ff68f7c42a9a1649056e82fb410a2095d1fbbc2d4c117a17f89bbbc75543a3a08e30ff6827843ec22a450f7082eac3f560c6b0b35825ac2f56086b0535879ac2ad6091b0f9d82aec2ef615fb05438211c128e0beb04ad8576c2df61f070ee38526c29b614c70ebd8241c45423e0113c087a0c2c1a08f5199b87c346e6e20b7060985954696e08ed0a588eb8c2a9a0b65165bc2b742f8534b78e8e859343c9a0add0b5885f0a416f08e30e4987c4c2c9937378eaa853946ed13b378aaa87814171d33378aaa875543a3a08e3136b8304c2caa2c971a0b87a9412ca0a890a728ec1c2f3a3f990be1853b4169a1e6d1c1b890de3c0a098e9c1bc58fc406d28378540827a42bb120378aaa831a453ae17890aaa87d8c2dca1ee5044f8534c2c3a35d78aea8272c3c66178a94ebc55547dae21d78a6987cfa7daf3f570a7387d5c7e2d26d78fc4875543a3a08e304fe8724c3e261dfd04ae82d34167214b1193d8e21a7eaf08010bc4875543a3a08e3060985954592e34170f5282594151214e51d8385f742f3a3f990b5185f0c29da1cbd05a682a643cda161d0e6582b2c2d961ecb0ee985f4c10660a330fb98572c3a1616f30b95852cc2ea2081112cb85a7c432d25978400854743ad215d90adb4865e100217890a8e8fc5c15a21d170b6b874042bae320b0e4b4b25e3f121d5505b285ac4116a0989058a8d5427e2f17890fc4875543a3a341704b282a24760e179d1fcc85f0c29da1ded05a6853243cda1cc90b0e8732c3d961dd3051987ecc29660a4904c885d42682f1d550e8e822d45fce0add0afe8c78c39292fe78e8e8257417fa17b91c434af9e3a3a1f470a6385eac14d60bbb0b038c79a73cf16911a294a79e4cfa14c698f3c25743cea0af49f73c5eac17552ee78e508228413f126e785b68587275cf17610b204ab9e3aaa08e30f8d87d1c4542208506098746c2caa0a6b0f5d822d27ecf156b05634bd9e3aea356a9bb3c75542b1215350f444ad9e180215550eaa82cfc131e1f2f053289b6c514e0c0705038581c3c0e09071c4485eac10d60a6b0f35855ac2a6a0bd5061a825943ad6091b0b4d85dec2bf608470b7d8791c29b61d7b04b589a9c2c8209750b78827d472d621f3059c8cc8c3c0616030ed149a9e3f6a0ab104fa87a2463f63bf10ae6855343c9a176d0be14a29e18021d550e8e8238c52da227b1e7d854d43a6a0bd5061a8259414de23470bd582eac3bd61f1b0acd8796c11b609db0fa38571c2c821e410fda82ac413ea1e7504ae873642aba2f470f018740c18260a130ae18a71c10d6151b122d87a243ed615cd0f35853ec2a9929c78fc4855543ef61d0705a68553417ba1e6d0bb6857343d9a1ce9058c853243f521f4f1f5985244102a091115694bd1e2ff215f9042882ce439e215fd107548d1e18021d1d0eb58246c2d360a5b0bbd857ec2a0e1d870b6388c1c190634470b2087ed413ea1e7518fd82572688f17890fc48238c3f560c6b0435829ac17d6095b0aed85bec3b8e149b0a6d8531c760e1e751c4382ce43bfa1fb906098fe6429da1ded0a6487324296215290f3688b342c3a099111058732a710f1f890e8e857e417f208bd042882ea439e20c2c9d83cf22c39b23307859c857e2460f0c010fc48747411c61e030b018740c12ba17b504fa831d463f616410fd5831ac10d60a6b0ecd8526c298e0c1305098570c3d260bdd0f3685db43e3214c91115874a439e214910b488be8c3f5226730a768d14c2c3931fb8fc48747415621e890ae68f7c42a9a1e4d0aee878a46b853cfb860087554557a2f4b060087e243aaa1d1d047182eac3e361f470b2088a84410a1fb50558895442a361d1b04fa821ac14d61e750fbd87aec12ba3df30f0189d841825327b852a8532244f70c010fc48747411c6168104ba85bc413ea17b504ae8580c2eb22e3b155e8a2ec2f56) (ReplayFast.packedGroup 6 0x96b05fe8b54c182616410f9c879044d2a098f0aaa87814cfc217771a8f8787429da0b5306118268c39b217f90a4885d446dfe08b2ba28c7554bf2258510f9c87454af215851847182ff4150e17ab046d87d1c2b8e0b391b1557e46180208e30e508b26c5aa5579186008238c70521e4104e085b04e9220c130463821ac2bb616fb0f8389a54131e15550f0299f842eee351f048e8787429da1d373348872f42ff20c230a4885d44952208b31a4f87f9acd231d1d054c822f4185a1fb1270852a46100217890ba88d8f4296616d105198a64c17162f34ba48c55542d466a110bd585a6c2c76098f0f0299f84fe2226950bbb99442fe231f890eaa8576c3bb60bdb0435829ac3cd6089b0fed8786c3df608870be3872f47f320b590ef687a14299217f1227082d12ca231d371a8f8787429da3f9905e3829ac3df608870616872f43f620a992708c74242b660bb30be9828cc16e61ef31e375a8463f12155505d587c6c13b615c71fcc853b43bda14c90e6489a543c3a0acb0b6585f4c10660ab30ed985bccdfc235450f2785994775d6fe18aaa87814cfc234ef1a8f59f8642de1554a3f0c30043f121d550e8e8238c2ef608fb0e7d85eac14d6156b05d58286c3e361e5b046d8276c2fb60afb060385c1c3e8e15c704cd87a1c127668e10609859545aa6164104e087b042d822aff0afe8745412ba16a31fcc872f43bda0b590a6487a142fe20b450a6291386105a153505c6854a2d1c31f890eaa8747411c609fd054987c4c3bfa095d306082f54aec31f95052a945028ec316030f018740c86c2177b0bd58301c3e8e2780a1b0c30043a3a08e32f30827f439261f1304ae82d34180e09070f6085eac2ad60bbb04b582bd415421640af30c30043f121d550e8e8238c3fda0c130fa38231c298e1cc715f385eac10d60a6b0f3587b7415ba15fd0b1d82eec2bf60beb0aed831ac10761cdb057a8cba416720aa11b49859043c821ec105a6879b411da1649049482144c74214c50e62879943d0963a1840085e242aaa151d0fb19cc846ae6337335909ec84102a7ca1309082ba4d9421ee5054a827e4153215d90e7982bcc2de61dd30be9820cc13e61ff304598b6043d7217510bf090a8629fa1d38be50cd514b943172d0f275b28610021555309082ba42baa098b0ac58762c17161dd30be9820cc146615d30ff985bcc29662d81145985d442fc20a5705405ec863d9e172d0feb5ac86106e172d05d75cc861002178904c7824742d961ecb04e5820cc14661e330ed985bcc2966178b0ba882044c24234ef2f10584862aaa17a50632820dabc4308010bc48bcd45d7e0ad105848305a8c43259d31208747411c60ae304fe8724c15261f130efe9190412ba16030f41823d4d04232e905d5969042cd56821860087554998241c10fea87e5414aa53c1105b82d343e1a1ec104bd8e0a410d61ca10f838791c17461cbca9e0c30043f12177b047d85eac14d60bab0f8d85c1c2c8e099b0a6482e8c397a17590b2087b042d821528a0e0c7e243aaa6cc10bbd87dec2f56086b046d8276c2e7616bb059c8b54c17f220230afc85aa416b21ce5045a5b306c9820c00a660c3004fa8260c13260c82dc169a1f0d0f60825ec7052086b0aed8b54ac1830c010bbd873ec2f56156b05d58236c13b617db049d82ce45aa615f90b2082d6413821ec121a0c7a1429897d418fc48755417aa1f95052a9f9042ef61cfb0bd5855ac3e3617db049d94506299261418f42826c43e897e418fc4882dc169a1f0d04d8855ec7f2214c8a320c301c3c0e5a418bd5879ac2ef61d7b0f86882dac4830c01047195c0418261f4704638531c398e0ac70bd5821ac14d61e6b0ab58206c2c760abb05dd85dec2bf60a87042382fac2bb61dbb0f838791c18d6083b0abd8581c39b60a9b197487c349d0245810b018740c15ea0aa105ba516063f121d550f419b20411ea1dd505ea87e5414aa1e8505d19ea0429914e8186008747453ee1ec1165b85532f5030c010e8e826c42a9a0b45056e8270412ba38290e50872f2d9030c0116a9859043c821ec111d78a27c7be21e4d0aa68263c3e7215fd0f368eb8c2f86091d0f528261467fd57018600875543a3a1e030b2a87a0c11ea270f19748fcfc2ef61f7b047d873ec2f56086b0535855ac3bd61e5b046d8276c2fb617fb060385c1c2b8e173b0b5d852ec3d0e093b16a9859043c8209c10f6088ebc131e3b7f04c28abfc3e7215fd0e8a82574b00208b505a28de743d0a1ea305a9560063aaa1d1d0f52879943d0a14c50f218d7fc2ff208bd05a9853b43c3a33ff8b658d47c106616f31a774d7fe3f121491042882ea42ea20b5304598308c6dff08330b958298c3e7d2aff8fc4875543a3a0b3905fe857e417f220230bce82b7439b20ba90f3282d4c3a4a08c49dbfc7e243aaa1d1d153f85e742bfa0b390afc82fe440461cd905d4859242d520b530e4a8789411692a7f8fc48747412ba0bfd103f8de7416a608bd0bfc85aa410a1207f8fc4875543fda35bf0e5e82d4c16b20bed05d4873947d7e0bf89adfc75543a3a08bd0f51857e439ca3ebf8bdc822d25d7f08010e6585b2c3d961dd30419828cc2ba61fb30ed9852cc539217510f1b882fe2d220a809f9fc30043a3a28df136f85a043d822a3f0f868553415ba17c304238291c2f560a6b0ef58276c2ff60c070ae382fec65ed2a3f8fc487fb43cf6097b0abd85eac10d60a6b059d82aec2bf60a87042382fac2bb61ffb0ee38536c513e15fd0be182d3411da16491d7182fb410a21ce505a9878942ff126df9c148b54c13b615db0bd5821ac1036084704bd87c3453ed28df860087e243a3a08e30ff6826147b5e2f9f0f60826c470521ca10a50822845aa609db0aed8776c17b617ab0435829ac3cd615fb044d825ec140e088705cd823b429921f0d0fd4859342ca60add16a04be7e180215550eaa8887c3e1a1e7b04bd855ec2f56086b053582aec2bf60a8705f58576c29b62d530b2087904513e1d15045a87a94486e249e9a4fc9d3c14c5249f84c785ddc463d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42e93a34827a42c6264190fa885d442c2209912ee4829242a5a1fb30439831cc3ba617d30419826cc39e6150b0f5982f2c3c1226d30aec87f643ee27be905ce590662a3a17330f99822cc3ba617d3041987dcc2b961d0b0ed985bcc3c1226d30aec87f64173a0c593df4c2d74138a0c44b5f4c30043aaa08e30bb28270c2ec609470bd58276c180e1f4713c09c7a470521ca104508b54c404241e8b8f4c300413821ec13f74507a62caa0c12bf74c75543fda176504e185d8c2a8e086b0f1d87dec3bf61cc51d7082d34162a08ecb174c599c85d3177704f78295c100217890fc4855543aaa151d0e8e824fc167e1d3704c79d1a4150215d30fe9830cc2c661dd30419828cc3c66173304d9873cc2a16098b0e65831cc1556090b0be587d442ea229c9190c852441322152d0524828fc399215c9060a830c41222161d0aea878243e9e14ed054a9eaa43f6215fd05ce85f7412ba0a070b03888f410d60a6b0a9a8766c29361fa90a645d1a62aaa151d0b4885d447f8a17330f99822cc29661dd30be9820cc146609730b058212c189615cb0a558742c2de61f4b05c587b2c17ea321932d485754f5520b9d05cc859d42fb21fdd0406596a62f1215550fb18535416aa0a15060a82924392266a90e71857b43c3a1ca90438855c43e5966a98b5b821c45d797aa98af490aa42bb216c505425caa63aaa08e519b48cba28553151d0af487e1416ba1fd8a654c20042f121f630e718828c29561eab05408774c3c66173305398cc2c2ea17f298aaa8875c2c7e4d28a794c20042f121631061891ca615020871052456ca62a3a3bf30fec52ca610021789054085cc4164216c90564856e478dd4d298fc4875543a3a08e30f06918842e9a47610f41823d4c0127d092b64857f43bfa63490b2a82954182614c70563829ac2ad61607054d82574299217dd0e6489a54131e08010aaa87814cfc21777241485804394e63893990520a6a05273c90f97540a6132e14ef051b8bcd413161d8b05c58774c10660a330ae9876cc29666bc9858488da43a1173c9ace485d443ea25dc92d449cc82bb9308010bc4878042e821d37058482644441609b2ace4c20042f1217330a598774c14661fb30f65824743c3a7e890f008ce22ad933693134a9f3228d9317330f998774c2fa609f30ff9874e43d7162c9861385cb43fcd7cc9840085e24131e67e10bbb923243fc217270e5387d44716a2d80a464c7cbc9e923fa30fa887ccc2fa61ff316c087d3a9e9317890a8e87d8ce6427e890b4e94d242dca1ee536508753aa6930a57378458d2618021f890e8e8238c3e7215fd0efe9b12413b615db0eed82f6c2f56086b0535879ac16760abb044d8281c118e08870be38257418265f910b518fe6470521cbd0ef687b0416b214c925c48739475c56c4986008b54c70521e410f6089a54d092098eac24c30c4149168498aaa8747411c61e0533f09cc842eee1e6d25c485eac180e1f4704ae8304c2fba16a331c4994429713177b042385f0c16996389840085e242a3a7e890f8087f8429ce15e70ff387d442e6608b30ee9820cc2b9616f305ce857a46fe57e89840096a24132e14ef051b8bcd49522098b0b488fd0ab513093f040085e242a3a6f09064082b442dae1d01060b8575c161209b30ad982ecc2f661dd30be9828cc3c661f730ae58742c3de608ab19055bc265d7e1e1d0e9b8bf24428a1fb306398774c106609b30fe9874241612169f11b45f42611c608e1197482eac3f560c6b04b585eac10d60a6b0ab587cec15760beb0aed87c1c29b614c70483998243bfa23ab1e45598263f121d550e8e82ce4a8120bf90afc821442d521e59061c8592412ba08b504fe87252a8131d550e8e8238c2caa0a5506098214413fa298b0efc580263f121d55047182614d8e216d919748759417561fab0635859ac12d617ab0435829ac3cd6156b0aad858ec1576177b0aed8526c29b614c7061d8241cfde21655052a8304c29921c93174a5fbc6100217890fc4855542a3a1d1d0fb1909c43cb20839052c8257479161e850aae82b74167208c518f185d1417f21fd10a6487f9429221d2939b88cdccf64216050ba885ccc3e661dd30be9827cc16e61ff32db885794182242a0adb8c56e43d723fa30bf45cdc63e9e1777040085e242aaa151d0fb1858142ea217330f99822cc3ba617d3041985acc13e60b730ff9876cccce217e90edc87ae43fc215e52150599c610020a010b00878047f462dc90adc828dc296e1d38a138c28e42bf20819059c5b1c618021f890eaa8747411c647e13358827f439260a930f89877f4416e0b4d0f60826c470521ca10a5082284fd6214c9052a8b54c13b615db0eed82f6c2f56086b0535879ac14b6163b0fed8281c110e0b9b044c82574397a15a304e687a143f5215350ba25fac611361c9b0435879ac2bb61cdb19e059ac618021f890eaa8238caa621ec104d88e0a4294208a13a588595414aa38eb06095d2c63f121d550e8e8238c5aa65f9104ed8576c3bb60bdb0bd5821ac14d61e6b0b1d8226c3fb60a07046387bec173614c904ae8304c3bda30110f6e82b74185a16350a9a8268c3d0a1744aa98c7e243aaa1d1d0ff69cb44169a1e6d20e89b0c44d2a44310f208e0a45aa609db0aed85eac10d6163b055d857ec3fb60a0704768257412523ae30f6e8799486816c31afc88e0a43c8226952218590c6b94217d6a218c20042f121555048e8732c159616cb0f658272c3ba617d30419828cc3c6615d30559876cc2966178b3ee887814cfc217510bbb82044bc417dd1840085e242aaa1d2705478745c2b6e17d70f2782a042cca16910584947463aa20ac90b98507463aaa08e30eea82f543f2a1655060987d1c298e17ab0535858ec10763472b968c30043aaa1d1d04718790c15ba6b510eea82f543f2a1655060987d1c118e14c70bd5821ac14d6163b05438576c10760bfd0f4282d1413820bb91c148728411421df8b5a8c30043a3a08e33a2882574180e0a070b038241c2f56086b0535855ac150e095b0aed8771c298e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ca5846d8276c6da554a5b05296292c94b17db0a9d85a14114958a58aaa8281415d226d2b852c5324292a0c12b052c73cc3de61dd305198574c9e4b1fb305d99f492ae4b14c9060987c8c3bda0b52ad92c74ac11561dd30f198574c3f6617b33e92c2c249e521d08b692c55542cca0a650beb554963aaa0b1504d887312f24b08010aaa852ac15561eab0ee9820cc3c6609b30eb9873cc3fa60a730584874242fb20bd9046093ca4140a1fe8b912ccb243c3952258b318798c14467c258aa18738ab84b1d891c6e88902984b1ffd0fc95d09639da0a750a6659096180e09070bd5855ac437968258e8e8238c39fa0afd05415809617560c6b04b585eac14d6156b0ec38531c120e3680a3e2c564c18057bc58bc487d8c3f6614ab13a85cf162c766ec505e187312878b310b05d55f7162cc615d30ee9874aa9b8b15d30fe9957163ba608330b998732c18e62988b4e2c7554180e16070bd5829ac1576149b2f62c8a8411696ec58e8e8556c2c760a3905a28796414b2095d0f428781c3cd60c3aa962d2a642a7562c5ab8c85552858b1e050aaa5f31639b217f8ae62c7ffc39e61fcb0aec85f642bd209bca262c31cc149178c5977383002b18b0c010f6085704169970c586008738475cd60c58eaa853942ec57f458eaa8238c29ca30c0a7a2d77e4ef0a31093dc290fe418021d550e8e8570429ea16dd0fba9a514118e14c72c02821ac14d608350a818576c18d62d530b205a51618023e012722859041756096b0bd5855ac3b0e6af8a722c3004394214a10450949144f026e050b038967414d66244a922d50143d0562458eaa8238c3fda14db0eed8201cf5b216030f0189e0418260a070efe821ac167216fb0f23827e43f2a0a550ed185fb41859778598849ee142cce163f32c25ee16548a0bab0635825ac2f560a6b0ab58761c298e09071f0089e043d061e0d33425961614ae5ff90f0691a1465d20bab0635825ac2f560a6b0ab58761c298e090713c087a0ccd0b14f5318251a16180217890aaa854743a3a098f049f85a7c2eee09ef059f874dcc60a1e0506328570429ea16dd0fba8894caeb238292c0287d442ea20a210e5082284f372099132828d14c3e7e091d0f0e857246f525dc920ac8df72c60b7fd9257c50c162aaa14d30f6a826dc113e0bff0b7f8894aca0b1d55370287a0c3b0e17871d1085eac14d60bd504ed8301c3f763b52b702c755411c61e0313c08304c180e0a070b0387c4c3bfa17ab0435829ac128e15db0a6d85d8c16720bd504fc550163b0e17ab046d8276cf5b158058e8e87d1c298e17ab05358761c2c0e39810f4157fe618021d55041a8f8042a0608c70a63821ac14d615db06358b54c2c8215c121fcdff643c1a4af8aefcce514fdf20c6b3afccbd8c7c0155f98faa853543daa79f9990c8828c29561eab38fcc774c3c6609b305399c5e2fdf3090d1ca282eac18d6096b0bd5829ac2ad61d870a639abe6120e2a40a57cc58fc2cce1555219c9b9e43daa1cd50f028295c89f24b78aa7cc732c8af216caa27cc7554b6f2359523bc8cba411ca0bab0635825ac744217ab0535855aceef309470a638241ca0f147798ac782cb42fad5b7984f097ee47ba54b79849f85a7c2eee09ef059f830fc131e4f3904f08732c2d961d3722bcc774c106615d30fd9876cce2f308010bc482c243a120a310f1891ca2dcf379b904f08cba417560c6b04b585eac14d6156b0ec38251c298e0907283c8d65414ae1555049f85a7c2eee09ef059f830fc3e7e1d370a6985994d67150798eaa823946ed140798fa187fa2ff7335ab054057ee63aaa2a450a7282eac18d6096b1d1085eac14d6156b04a38531c120e3736b1dcc301c2c0e17ab05358251c298e2172badcc2b7412b955b98eaa8a91429ca3cd0bcdcc20042aaa093f052b85a7c2eee09ef059f830fc131e67390e9b8a91417560c6b04b585eac14d6156b0ec38251c298e09071b9b87cfc29a61d2d053293ce4399616cb0f658774c10660a330ae98572c2de614b32d9487d44be7317510fa0882fa9e73091d0f0e827b4473167398aaa82cb418ca2253359cd5d649673175104c885a4468a66038a19cc30043f121d550ff685d4c13a608350f1a87cd43da63e010a8187d1c118e14c7056385eac10d60a6b0ab585a6c2bf615db063582a6c3eda2d5315228cba42c8235950f2087b042d8215290a64874a4475e098f33f085ddca052093f052b82cfc187e2ebf301cc247447321e1cbfecc2234a4b21d870bc385eac14d60bab046d8276c180e1f470ea38a914728a32e913c08f80462121e0d3d6c8e0a43c82163f0aaa99b64134e0a770a77828dc111e51590f0293b6429a6172d281453b66113e62e935f4824bacdb31667052b97362f5b30c010eaa8238c394208a116a9877e42caa38ab059c57366a2b21d370bc4855542d3e093f0bbb82cfc131e1e053dac8894caeb21f510ba89ad64132216910ae48d14c123957598a598a64c14662062bdacc9a542e5a7158b5acc20042f12175104c8829243f660c730ee9820cc2a661cf30fe982f2c6af21f412ee496ca44d2a7159b5f49ac62a2b31ea514f08a5ba82b308010bc48572c179617cb0ee9820cc3c6617330639858cc2ea20a490e4882a02a4b337773c2c82434728a0c6b04b5829ac2ad614c704838f8045481785986008755462124e99041a87b4c7c0215030f8187d1c118e14c70e6385eac10d60a6b0f3582eec2ef615fb054382fac2bb60c6b0abd8581c39b60af516a98cba470521ec10fc487474513e15fd15f3825743e1a14bd1ef885fe42c920850a74cc5554fe521fa339549afa43c1a2437358c5aa6615f64a998bd58251ae5331d91043889a8ac5331555309085f5c3f4a170eb64cc73cc3f9626d304de87f62c9331ded0f0188d12f1330b9d04de8572c3ba61fcab84cc5554182a0c310aea878242f0a1ec5054253c662b6617d30e8555c66102a1eb8b38cc292439c615152d8cc2e542ba96b198bc4855542a3a1667049f858fc14ae169f0bbb827bc167e1d3704c787cbc18ca) (ReplayFast.packedGroup 6 0x1f470ae38751c911a0c7f0ef6822b413461df118088acf416a61ef93ad255a3610622498b346c7834c6c9468d8fec87ba495195a8d8ef6877c456794a8d8400854743fb217d90b74826643d324e0cb646c7f4c2de60bcb0fec87ba4cc19448d847187d1ce11a630d060952236135a29e0b846c7e243a3a08e30f8d8796c11b609db0fa38571c29920b3906098780c70460bf90e6c82ea4117a0b52b186c780c8b2a17ab0ec387a0c43020a070b03821ac14d615db0a6d82ce4ec19490d84008300439d216e9046282a042b620a210b2053836ec2a0b9cbb06c780c2bf1560d944185552cc1b151d270a82e72f41b0a5b0b1d8226439894a0d840085e242aaa151d0fb187ffc111a4975208a975d483ea1d690bb48589c2c2e0b012ef28d3bc18121cf3057985bcc3de61dd30be9820cc146616b30fd9825cc29561ff30b158762c2d961f2b0b318798c2a861ce30b118788c17261d930bb8857543c3a1615052487bf43952095104dc507d614ae5ef4bf7ac7d8478915ef58b4f93bd2ddeb27dd0f1d53bd6100217890a8e98bd4df2a17d923ca878f43fc2081124da8598ac5eb08010bc4854743ec6451505ce87f642fb215cb0ee582f2c15d21dd30be9820cc13661d2b04798302c155616630f319d1542a860c8d0e7182c24172615930f119fa5410220c110a80873e418b15d758a8e856743b3a15e70b6b82a748a2a4a150fec82ba4fd2949758400854743ec65435203a856743b0617830af385b5c3e3a0a9d2032914543a560b2b0b9587f642fb21dd30be9820cc2ba61fb30e9982dcc2a9608b30ec585b2c9aaa7d550ab682a042a221d210aa8501d6100217890a8e9d6d419020ad104e887804dd6a0b2b0f9585f4c14660b730fc58552c3de61fd92f5a8263439ba0bb4badac20042f1276b50ff0820442c026eb524dac5cac10667814a8dac55543ec61ce30bca8dd0abd6b0b43203c5bad63cc60b43256a5dad62a3a6bd5295a8774c39e61d2b0bec8598c3c7a4154a95ac7d8c2ba61fb30b258572c29567935225a8798c986a7c24a25ac20042a3a0b2b0b9587cac2fa608330519874cc2a9608b30b6587bcc143a1fd90bec9f4d415020b990e9082e7416861cdd0ec6951942aa17d35840087d8c11821cc10b4687634161a15431ea05e4d6100217890aaa854743ec6156d04b68292439c60b95261a82cac2e561f2b0be9820cc14660a8b0ec587bcc2baa1fd90bec854542bd209e9350a82e72986b1663051190552a86b15550fb18283c69de1cf3057985bcc3de61dd30be9820cc146614ab05458762c2d961f2b0b318798c2a861f4335aa5af56100217890aaa854743ec614b50b5a8757c1202089d256a874ac1656172b0f958774c2fa60833051987ecc29560b730aa58762c3de61fd90ff487d0c131a0a8d0f6482e1412da6c54a56ac55543ec616630f318550c3e8660d50ff487f6439e60af30b798774c2fa608330a5582a2c3b1616cb35aa583562aaa1f630eb982dcc2ee61dd30be9820cc2956158b056585a2cd6ab1ce305c98764c2baa0a1d0ab685452faab080104608730413194d55840085e242aaa0a1d0f4682a3429821fe90a9882e14149214a90aea505562f1215550a8e87d8c3cc6745505a18550c3e86156d05ce8572c17961dd304198322c13160c73055599c62d8ab0a492d8c8738ae8ab151d0fb18598c3cc60b430aa182e742b960bcb0ee9820cc39960aab1b7882872df2b1ef325ca828cc2a861f2b0f3151e562a3a17d9270a878f4fb894b958fb1873cc3de61dd30519852ac3e561ce305118598aeb2b1f890f8d88904eb494595846d8276c660d599585d5825ac2f56156b0ec38241c43020982bf4ac20042f1215550a8e87d8c8a2a1fd90bec85ba48e2a1dd304c58732c3a5640650b318798c173a15430ee582f2c2f9617d30419878cc2ae60c730555858cc39c60a8105c98764c16421d210aea8287439521dc9052451c562a3a1f630ae582e743b061783203282cac2fa60ab30fc58552c176a0a8d04c6855b4166145158a8e873cc3de61dd305198572c3e56406505ce5045616861ee90f3192d943fb14e15a30a82002ec2b17cb0540878cc2c6546158fec85f642dd26a1585cc82a02942b151d23f28774c13661d2b203282e74179617cb0419878ccafc964158a8e87ffcf1317815845985542b02b0c0b0a7c5a0562f12155505e987f4c2fa608330605831cc14921e910aca82be2afcb0c730b199c5e28fcb151d0ae987ecc2b96717905ce85ecc80ca1e3304555f796e74a1d1caef2c20042a3a1d6905b4829dc2dee1df7050782f5c121e08f705ec873cc2de61ef30ee9820cc146616cb05d987cac16121e6305188550c191a7bc5050e5cb962f1215550fd98202c149215950f48873e299cb1db7058b8d512a9cb1fff364c593963af209b8a272d9f84da4a1e4eac72c747411c608430b2187d12a1cb15550f0296ca281cb26731a295fd96298e0a6b06358a9146fa22d30abb2cdf44556167659a4c85c2a8ecb363d0ac88225ab6cb15910ba85ad9610aa14c8a5b2ca9443de573658f069e5943ea16365bcb285d4286cb08e305d5831ac2f560a6b0ec38531c59020c82a2b2c536c2e7179658b99852cc3ba60a330fd987b2c6bd21e1ca0b2c761c2f0e17ab053582eac3e361d1b38628fc128ccb1789048485ca45b916a658a56888f294cb161105245c99610020b093e3285d043aa17c658bc482c243a120831059482922a8cb178905648544288cb08010bc482c243a127d250a9094742a0cb091d27d28787280cb151d0fb18760c17060a62a7d2c55b412da7bc4abd2c2644149167a58ab6899028f4b15d30fe98774c10660c7318345ce9612ba53a586038581c2f560a6b0ec38531c7c021682bad2c75542fb6153b055285a943cca1684b4d2c574c3fa61dd30419831cc9d4941a58fc4875543e36327b335253a9613661ccb391282472cd4b0c0105d58236c13b66aa58b2082ce4704572a5846d8276c16720bf8a152c20c414917ca58b3882a02b94b1dd33652c26cc1611))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x824b87ec200416121d090b189f292fefb151d0ae982f4c2c661dd30be9878cc39e6150b0f8585f2c85520b9d0ecc85f64107a0824bebec24fcacf95d7d8fff9e5f4137a1fcb06158774c14664f24bcbec20042fb21fd90acc827a41501517d8bf987fcc3ba617d30ae987ecc2b667d24bb3ec774c1015567d840085e243aaa687d0e6882b442da208270acb8755c2dae15d7190c826b429561dd304d985424182e787d8a72916746785687da0ae87e84ae7a08170ff38527c3efe1dd7048782ffc643220a30e5582aac2fa6083305a58792c3a1a43bd0ad6996f2877b535d04c1966f4eb7a26730f275d6f63aaa1f6532dec26dc8b7b0801043099572b37b1d1d385e826dc6d7a1e4f225e9f2f42f560c070fa39afb46d0217bb063d821ac2ad6165b0fad824e43c7235f10f6e972b439317cbd86008556c17761e390efa857d417422c98a25ec2eac12d617ab0ab58241c72e170bd9c448f4f4d7da296d0afa8ff4c18fe0c750fd888422ae7b08e304d69f8f42ece08e70bab87bdc16fe1ee329ae8828c3d060983249e914f42f566bdd133985e3a8a7b0bab06038e3847a8a6beca49ec755429ca08e5045b8daf42f1d7e3d840085e24b87a0be10408830443f8e15a70af394d74643214ab0e558774c2fa617f3060598272b87b1f890eaa8238ccbba0ba705cb859dc2e3e1d4904f18828ca6ba6fdd0a72823942c6e36bd06475bf76efba267306475df763d06098335ee85eac17560c0728f65af7618021d1d0aad82eec150e09390f1c857d43dba173d05d088c0417f965dd860098774fa9a1e83167190a743b020b8139ce587763aaa151d0fb1853942aca08e50bb2913743b3a1d8305c187e0c2d6e0a4f0ad785dbc6d7a15d305e98774c2fa6150b0f8587e143db20824a26ec20042a3a32191051852ac39561eab0ee985f4c3c6609b30a85824ac2ae60a7325ae875a43ed2149d1e7185eda96bb435d133985f5aa6bb1d871f7392c7286bb08011b5e87c3c2e1e455d0a84859c4cabb1661054051576100217890504858c418620a810524858845d79415d860087e243aaa4b9d0ae885f44169217490fe38245c3dae1e490eeb8c864414609ad0a5587aac3ba61e3304d9829ccd0ba14e50bb28285cfa4a0a96b42ec238c3fda7d4d0f418260c59c609470aa385eac10d60c070fa387dec3bf62de304a68724c11d94b9d859f9e672e73b33693ea687a0c59c6094705a385eac3cd615bb0603821ecfcd9459d99b48a912f33b32192b068828c29561cab055585aac3d561dd30be9820cc14661e330b99826cc18160b4b0f2582f2c17e60a730e868799cb139429d8e8e8251c168e17ab0f35856ec180e087b0afa8a5b4f4d9589d840085e24ba3a1fe1040885542c13b08e30f418260c2ffa16fd0e7c90134114e17270f01877f42bfa6b1dac028304a963b1d870bc385eac14d6431d860387eecd7d95d1db30e904743e7d4d1d840085e243aaa7d250e8482c24175e1e650477859c418e2611da15282a02823b1d550a72823942eca34ef3b0ec74dcfa4a1f2eb30ed79b43a521e3f3bf68301c120e17ab0ab582eec3b0e094704b587a0cc83a09ad0af78b38ac83b0c010a4f95fb49fda1df50afa8e2243f6a09b70b208742412ea0a71063f53fb6548a4c2cbbf6d2fb43e7d57ed8456856b418fe09b72df6c29c43a116bed914c8300297db09ad2ef687a0ca3da38e1254c82eaabbdb17873ea6829ac3a8e0b631e6e8bf8418461faf0bf7875c42dda0acca8f6c7e243a3a08e30f418260c71c209470aa38751c168e17ab0435829ac3cd61f1b0bed854ec397615bb0f3d82bec2ff609870fa38306c2cb61e3b0fbd85a1c10b61ebb043d9f9b465d2394515228b3a45bc6368113c08532496da0ae30aa982ff42dba31e2a5b6c30043a3a08e30ff68304c2fda09030e49827f43a7a173d059e963142c8208990a5095494185a16850f868729495597e6dab3687472bcdb17890524873243c7e5a6cab36c57d44de23d993d36c2cf416e95a6db95687cfc135a15ef2936c7e243aaa1d1d04718cda4fa9a1e8304c18b38c128e15470ea382d1c2f56086b0535879ac3e3617db0e5d879ec15f60c0704c387d1c1836165b0f1d87dec3d76087b0a648da044f022de306098240c6bba0a930e49874f42e7a0b3d114982bd42bea1fb539548a91411324ead045a9d6943d5246aca756c7e243aaa08550bd491ab63d0a0c2d0ba287c34955b39a304a65cab611c61de3057195cb4a95a1f3eae56c30043a3a16190f0c8f7a2a95b1d1d04d69f534e5521e8304c18280c59c6094705a385eac3cd60c07043d825742dba1df4ab96c30043f121d550e8e87fb469de7e4d3a16858d43e7e09ad3ea687a0c13061e0305018b38c128e154705a385eac10d61e6b0f8d85f6c180e1f47060d878ec3ef61dfb043d8532445422de304ae8da04c49a08ed0b6e87b743d0a0b4d0efa85d143d821db0a616c78348609742dade6854e43e7e1f8904d69f5343d0617fd0f018b38c128e17ab0f8d8301c3e8e14c91b4098934129e154f0b4c823e2b79b1f89047187ce4d91a79cd0f9f826b466d27d4d0f418554c59c674cd04a3917365a1214c8bce6c20042a3a1d1d047187d1c298e17ab05358761c128e16070f418260c2ffa0a530f018280c12ba155d056e82e74a9ca1563051e85ba42c5e0a8105c882be2e99b1d550e8e935343e7e09ad31269f5343d060a0316718251c2a8e1d470bd5821ac14d617db0603878ec11761ebb0f428b78c12ba08b50aae87254921a54e4bea6ce884573a23d129d2535362a3a1e03318687a0c15321d870aec85eac3eba448d05ce90e34107a7424bf26c793c135a3369332685f5c99ca33c2b326c20042f121d090584820c415920a810a9085542c49b08a305b18251c2a8e1d470bd5821ac14d61e5b0a9d82bec2b8e16870bc396a341306375d05fe50136100217890ff0830442b714f8d8a8e852ac15561dd30419873cc17966c8d0bec87f64114e099914aa50e363b0e17870bd5829ac2b361e5b0a9d82bec180e) (ReplayFast.packedGroup 6 0x16ed10645a74e2ec6094d0aa3821ac3ef561d38eaa85394d5a57ed3857498b12bda717890ae987f4c3ba608330b99831cc3ea23b890ba85ab4e3d5a2f90a569c5e243ea217510b0895e9285a7083313a95f34e2f122f510fb15b34e2f121f630fd6821b4183964d38b998964cf2c978d385d69dd4c548a0bab0635825ac2f560a6b0ab58251c298e09072d815dd4e89064882aba9c20042a3a098b0ac58762c3ba617d304198202c3fe616f328299614c150264150f4c9e14aaaa70bad20a95954e3a120b0905908230415016953854882a0292a737dd0a8e5c54ed1fa151ca8a9d560cf5863944a0a9ca914ab057e538fc48755415461ef10f5682d8c128e1d470ba385eac14d6156b0f8d87aec2e3622a104c4822d411626b64a629dab8cfa9a1e831b408b64c59c578538fee823e2b0a7151d0f7487f643aba1eb8a829c5ba43c2216b8a029c5e2439da1e0d060e8db942ada57a4abc9dc64c2b7e090f05ff8828c643214ab0f558774c3c66173304d98732c14e6717904db85ab418fe1ced0f06830742ea2099116825c64e155a0bad059f9da4a832708010584874243c622498a749ccba4fe2576938bc48828c643214ab0f558774c3c6609b305399524c11ee0bd70e7b82c243a120a71051882922a92708010bc4874dc16121d0938bc822fc3ce20a71308e5824e2f920bb0a049c78443b717f1395d8972b412716f138600885f43a397713840085e243aaa51e326899b84c15a208490fab85b5c2bae32190a72852acb94a0c16a689c5e243aaa0c490a738579c12ce1fe7190c853942eca14ab06138729c3ba6093136525b84e2f121d550fb19284c13ca0a77060f8747cbdfa089ea509c75548426090f04729ae8a84271d550a8e9278cc026171d0e4e85bfc157e14b70ab2823942eca156f0fc79cf8c2d5d60138eaa85474bbc61565047285d94bb864a630f8e82a743d7e16b70527856bce7c70931305282c24bafa2f4304d95778e17fe09b710518c86429561eab0ee9878cc13660a73268e5278e3aaa14e50f9f5478e83c61f3eb0f1cf0cc683941e3ba619eb0cb38668e335719358c39a21fc70ecb8235c3dae4ae2b571d160c11c54ae3b171874dc3c1a2f48b171c595c548942e38f069f58af9c709830ec385e1c47a217ab053594e943e8e1d472d815638e2bba1498b471c20042f120be104138249c3b4e0ae705f38828c643214ab0f558774c3c6617330539878343ea217510b488264486c74a6505405f58e3ea21e110488932a29ac72a4519749c98c128e1d470bd5829ac3e8e17870f418260c4f021e0d04f78599cccc60b3f049f8bd243a6d6663840085e242da21d1723b28305a94c720a335e15c98e2ec60b630f218308cf3861d870bc388f44744217ab053587d1c3f762f912d819e40ca7467fa304d3829dccb457fa3840085e2491466ba332d187f84102214e70af38d60c2aa16ba38efb8283cac1a34eea9d1c20042f120ad10b6887b442d2e1c9706128a18c108965a38bc487d8ca54615d30ee9826cc9d4609e5060f8747c111e092f3fbe85eba9d4748a3235185adc296e20a2a351c742412e20c710fdf82efc5f4614aea951c200418021d1d37119f7943e7a0af50ae08590414420a813c919c28c9e4648a38ab79770ae1470b370b5b852dc6a8a08370e98827a448854f23ad91856bc2d5e08af190c878c48b855b238a8e87d8c2c6270fd04d9856cc3ba617d30a558742c108a0a450fc1827a43f1e3218bc91c5e243ec609e50ef7828dc125e17af0f189c3f4bc474f1904225b88e10020c010e8e8557413ba0af50550859043c820a812a118223c146e092f0bd7856642ce270fd33b285892a84750230fc78293c2e1e17d70f878c8646b0a70fca811c54749f861c9d0a5b855bcb78616aea7e1c5474bb866bc3054e85adc2b5e5bc3b052975f2d78732190a5587aac3ba61e3304d9829ccec395dc38f1785dbc2cde0c3704988c8648b87358505845e70e82861d1cace1c2b942b4e0ba70acb82e5c2cee161f0b8f82fbc643220a31522852ac3d5671f90b1b5eb0e3a3a0bab04b5966542f56156b0ec38251c120e1e830bb19790c16c574c38fc48747411c6558305728779417ca17e50ad382e9c2b2e0b970b3b8587c2e3e09e30ef182fbc643220a30a55872ac15561eab0ee985f4c10661e3304d987c2c3c160a7338bc858dcdc867a830e8e85d8c16c64c830fdd829ac2f0e41438f418260cbc871d3d3adc5b90e18021d1d06038281c120e17ab0435855ac2ab6163b05dd8211c128e1d3b0f23825ac3bea15f50bb182d8c13ba1f3d06118208c130a0c853ec18323c8f061faf3bc18590417421da10f925de0e1802082133c1c72c416894783840083004158a08250bd18566412ea0a810f2085902fb070c0115d8824e42c320ba10b205560e11c64e8322c1c301c2c0e17ab05358761c128e14c730c1c7a0c1306176305b187c4c79814e838e8e94c0c2f561f4731419ea0e3a8e0b470535879ac2f0e087b10d858a0e2ec60b6318509320c48461e82a641c74743bea75030afa5920ede060c00a241c3004180e160711d88c2c291070c01298185eac3e361f47115096c0cde070b470ba3888c43cd6156b043d85c6c57a15b038e8e8238c2ec6650305b154c0e3a3a0bbb04a3877d42bea176305b19d40e13ba1f3d04ae5940e3d860ac313705e40e3a3a08e304518728c5bc171038a8e82ba4470654e50e9c87574c5896e038eaa87ffc111a41fd04ff87b9c13ce1cd7056b8203c123e151f04af825fc11fe1dff190c8828c135a14ab0f558774c3c6609b305399d7f4bffa14e50bb282adcfa4a09aeaffec7ffc66d247fd152282adc3c1a3068a3fec7ffc54060ab73e92826bc1386176304a382d1c2f561e6b0603821ecd7d975fd8fff87e84b3fa2a0322de82adab3fb1d550fff8539411ca0ab71b5e8313a83fb169f04f79f5f2bdfb08e50447875542a3a14e50ab285d94146e17af04979fdf4e1fa09b30ad982ecc3ba617d3051985c2c2b961d0b0f7990aa4f2fa0b9d347ec20f4147a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d38ba75c547492a65b2922798598c2fb214dd2f59523ae100217892df695a34149140eb8400855548456560d1051955ac3ba609b30a858262cb4d615d50b188c86415021cab0acc85f4c2bb25cc50f8587614e2a5556b8400855542e1614ab190c90bcc2baa158b0ec585f4c10661d0b0ed9969ac2c6216090540856642bb21d850fe2569ae10021e090b3882a0413d215d904e285e12f8d708010a8e87ecc10e60c730ee985f4c106609b30e798542c3e161fd30f0592eacf55264152a72828f4107a09e90540859c43c121d85051256eae182a0a153ed552eae2a3a1fd90bec9e5f42bd2702abed5c7d8c11c61cf30b798774c106614ab3de285b2c39c6161d04c9879b45d260c12b0d5d934cb6c941ab8609877f4d1955eab8ba2856c411314eab911e8bf82ed5708010aaa82cb4a9f25cab0a6a824743c3a69a527d28774c806677d30540572ae2aaa1f633855824743c3a096d27d28ee143ba62d0504c588e22e15715550faa9e7e2c15716032325916542b620b591a3953caef78a26e6bb95d30ac2aa9572b840087d442ea21e1134a956cae3aaa09470ea385eac14d61f1b0f5d97b12fa571d550fea88a84d38a3a1cba95c74742ec60b630f618c082f257091b0b8d85eac2ad60c070fa385d1c5f21412bb86282eac18d6096b0bd5829ac2ad61d873bbc518ae772a1d890b788a2444f222f90b915c20042d320a91141b508aeac1a20a33cbe570ae15461ef10a52530ae2e6614b30ee9828cc29560b8b1381560ae64921d1cb415c55543d2a7fcab815c58cc3b321e330be582e72ff971cf30b798774c106608b30ba887d442d2242cabde5c24442ea21f29052452f2e2ea21e91168c54f2e69461554b1e5c55542b4a17a50f175772eec1a0c12b6e5c7e243aaa1e55062a94502cb9714c9324c8304af39715ed0b0e5672e3aaa08e304e19fb2c116a4ecb0b8a88f4afd971f890eaa87754aec14ecb8fc48755411c608b5058a85c54ae495acb8600874743c7209390f2c85964743142cb840085e242ba61fb321b15332e2ec60b63045e88c12c9971f63048e8787412da2d50b465c75543ec60a13044a8a86ac1970c010e8e9d92c2f560c0713128c50c2a8e0b470435879ac3ef616870bad824e460121edd0b2082ff42f821fb51d705352e18023d2113128ae7462860c830aa382d1cda16086b0f3585ed42d861d070bad82f7460122a18bb25c251cb6161cc30bb15192e3aaa66a520d2877543f2a6140b925dd02c2ca2624ba0c5878fcd8962a450e6f5b12eef164c5335719f5344c4a09830f418e384128e15470bd5821ac3e8e1f7b0efd85a1c5bc65d8b0e6f5de2e3f121d490f7790e2c2f560c0728f687e1c3cd60c5b04dd8b3a28717179b055d8b3a2bb170c010fc48747411c61fed267985924a4da0ae305fe823b42dba375d2c628ce4a8317768b39859560c39bd6e8b86048cf0a9d1715ef19e15da2e11c608130af18277c18021d550e8e94d743d06453d0bd582eec128e53030efa857d42ec60b6305038781c3f6a0b3d04e1821ac3cd616410e9d8561c3c8e0c3b05d08768412ea09030bd185a143f2a1f24ad85c74742ab60a871e515cc2e3f1208e305f285f943a921de32c855b42e3a3a38e104ae82d1c2e7a1e6b0bad878e2b2170c010e8e87bbcd81651ed0f418301c140e17ab043582eec128e1d3b0f23877d42bea0b630fda82cf42c82097505d087684bfe57c0b8f0582c2c6d856c0bbea692c743ddd740b85d5825ac2f56156b0ec38251c120e2f5ca405c2eac12d617ab0ab58251c120e2fe0aff9c7c942f456ff38e65909cc2d9577f3bef987552afe715550faa85354643220a30a5587aac3ba61e3304d9829ccfa497df384429454abbe71f890471831b42cda0aaf04e19a74a8be71d550b829314ab3e71d550e8e8238c108616430fce876bc8de617633e79874542a8e089904358596a8de71d1d04718210c3b5e58e51fda85d8aa5e715d905bc8554285e74a730aaa5f3ce138617631fda8231299e76ae315ce947b2a9e71d550a729554a89e70bcb0b95943cab1e71d550f34856b49ae614d0a879d254c3cc560f386359d7e4c0497f738600856b49ae614d1046882c4496e609a10b5085e445ed615f4a5b9c30043f121d550b209e5ccc04a09a90e9a8ff4a9ae717eb0ff585eac14d60bab218e5e5ce18023a610fc45a5ce18021d1d0f5a826d43de9617385e59254cd9197e738b44824943e896e738b58992ca9ce708010a8e87f4c17960a810ef482e72b4e70a390b2287c9294e715d510518262c3b1642738ee9820cc3f661db33e92531ce13820898ba39c54743ec61fb30639829cc3ba608330f19874ac17961eab0b318798c3a866db2b7d9c75542e2a0ac30fa255ece2f560a6b0aad831ace18a1e38b5d9c7e243aaa08b50a5298ece162a2240a1d9c755413a6097d0ab15b6ce2e861ce3051182e72ab6708210e4c596ce3f1208e30ea985ea412a969b38e8e85a0c1306153d063e8257283671d553e598238abd671e3d05ce5bace12da3d43050e5dace3eb20aa4ab59cf02c399566b38bc487d8c15da16ed1a845aace3ada0bc8a559c20542ba972b384d9873cc2fb26b330fec5f2ce2da61cd306095b2ce3aaa08b50fa2854943d0964b3915085a2289670a6b0a6d82ce2b16715cb05e585f2c3ba608330f19826cc18e616333e925bcce2ada0bc8a799c55543ec61ce305b682654182a15d4ad99cde642aa96b33b2a98200296676a9905b15ccce2fa61d0b0bc258cce18021f890eaa876b4138616b110c485d8c128e15470ba385eac10d6156b0f8d879ec3c761f7b0b8d88a84131214f10f7882bc429921f0d0b2082c5472e6154ca519c30c4c0657233840085e24c8661dd30ae987ecc15020a490b48827b47fa964338bc4854cc2e6635790ba887f4c132208332262580cebc460b08a019c20042e6609b30fa885d04161177d3840085ccc136617510a9087422b7a717890ae482b243d1973d38ae987f4c3ba608330e6582aac123a7cd30f0e5d74e123a1e1d0bc487d8c15da) (ReplayFast.packedGroup 6 0x8110a738579c3fce0c270e938534c2ac215510b99822cc3ba608330ae592eeadc8f5247322385e5c29de0c5f0eaf82a3c3c6e1dcf0ab09c91e3c1a61aaa923c20042a3a0b69053b856dc17ae156112cb87834e1b56447bfc38575c136e16ff05ff8227c3c9e15610f069011e8f4a477abfc3c555429a64f86b7c3c73a417b94f8784f79ee1c182e1d170ab092e1af70f098f0e9b85584c70d4b87aec385f5c3a2e63878f0690e1e9b8a6b3b233d5761e3c1a666326e29e0ecd676457b26ed901ec88f55987b8c38238ad30f149f0b96858dae30f1e03358e5461ebbb66172b0c3c574c186620a30ee9828cc39e6150b2a728242cf5514687857593dec2dd55a878600859043c8209c10f60937ecc5327d070f069cc1c3a4e08010bc4855542a3a73070b8087f8410220a110a738579c2e4e1ca70453875444a822383040a82ba4ee5617791be18cfcc16ba32d2b983c5474a20e63078f4e826748af57d07840085e242aaa0ad10b6887b442e2e1c970e8b87824102a0ae93999856caa20f17890aaa87d8c800e640705278743c2e1e15b725e5820542e661f333b958774c2fa615950eca87ecc29561e7305248738c12220c3135595901e2a3a480732fd8227440e671faa403c54743e3a16cf15499c7ea800f08010ee782c3c176e094f05178273c70e6501b3a3482a042ba60c330ee9828cc1366150b04c5990cc12167098a6fdd8ee4ea5609c3326d597ee1002151d31ed947ec3ad2149d38fdc564465a551fb840082a042a3a0a910f4c85d442e6608b30ee9820cc109615cb0b7982fd42bb217d90fae82e743fba2540be7dc285c165a1e56b67dc2eac18d6096b19b485eac14d6156b18689f5ead1f7155526e285b548f4a737ab07dde0ec9bb64a7b333d820ccb4f54f7b8bd5879ac180e0b4717f051dee5e924b7abdbdc555429a6172d25bddacecb675737b8feb85adca035637b85dd8a54c4c497d7ba6bd82cdc2a5a08bea6bdc2cb43c5a1736aabdc255c3c5a1e56a2bdda5ec3aa9797bb70195e4cee25697b8e8285c14a2f5717ba93d85e22a2f7151d0fb185df43efa14fd341d5b9ee89ca5b3b0beb969ec136d667b8639896228cf715550b3296ceab4f7155505329d3aa94f71d2b1ec485caaa4f717330a598774c14661fb30f6582474cf4a1e1caa3dc2ae42ba9647bba1d8200288f70801227296cec136e64d339b297ce4a1c9607b8e9082a0280f71555052790eec2d6d6fbbb81d95acce3b577bb8aaa856fc2b1e08bf05329fb6c10664bbb8b7985cace9d553bbbb9d9e7ac117d43bb863296ceafb77093f2eddc799c2cae4dbb8f1f962ec131e080132699cd942ea2169104c882a0468a642cb256985d043e821e1d279c8774c10e60c3f0e768ce6439e617d3045687acc8cca1d372a5d932ec3e7e55b92745532ee2aaa0a652872552ee3aaa1ea50a7296ca43e7d58bb8eaa82cfc81761ea50fb296cec3a6d40bb8af79cceafe77773b259c57ceea9e60bad3d6153cee135a724abb9dc5ccc29661dd3051987b2ca0c95b3babac9af22d67709b31ec4876cae67717770e6f984ec13c264d30ba887d441002169104c882a0468a63fa30f0e93ce4187e33990ad69cbaac277080132699cd942ea2169104c882a0485963453256985d043ba61e1d0439826cc39da17d30f598b7243a6d5c3bb3f5830fad8771d550f5693baae87717513e7587d42c8770c510fd4510eea796572abc1dc572cab8a0bcab41dc733cafb6082eb81dc5e243ea27fdb15c4500ee95a620bebfedc20042ea21f510e4887844150157db8aaa97b4cae5617330f998774c2fa672e50ff98cf92c7b715d30ee985cccb6c95ddb8419822cc2ea14ddb8e798f6242de555db8f5690baacbb709392e56878e2f3b71fb30a558a94ad3b708e30a568ac82e3b7091d0f0e825b42ada66b2bf6dc31cc2d960aab3ae953b6e3fa6210139e955b6e2ab2095cb36dd31cc180146db84d9876cc3ba608330a5585b2c64325064b16dc7ecc14e61dd30f198732c3d5632190f0e5536eabf21554b26dc551c5f6a1cc4bc6dc556c3c7158db94a98556ad1b71d550a4a8fc52e1b708010bc4873cc2de61ef30ee9820cc14661fb30b6582eccd9a6635b39ad82c2415a232c8b9adc5554fab61e1cb1adc5554123a7d5bb6698534c2bae4304a6adc30041136149b0e4d821ac14d61e6b0aed831ac39b66aa4a8adc581c89663322a0adc57ac13363d14af2dc2f0c3b860bfca72dd996c3e8e57b30a635996e3f121d55047193a6c13c270c50bb08738417561fab0635859ac2f56086b0535879ac3dd6169b052d8556c15760a7b0bbd874ec29360c3b0ebd828e44542439b0eea8315410aa0c130a6485db429621529044887fb42a1a60f2a1cdc7554116a659b34cd88c0410f2089521b25966e3f121d55058a88904b4e5699b8e8e85a1439321f250aee8777419121ef10b8489e0a9d370c010eaa874743c72155b0ead82d6c2eb617ab0435829ac3cd60bab0f8d879ec180e0b6b0f4d87dec3d76167b0bc382c6c454230fd0ad6872b43e1a471b045a9246c9436095d0f0c824647eba270aa38dc30043f121d55047187fb43baa0c55042a8304c2992176d0a58992cc2a520af10b2082f043a9a1f130a869a6ca92371d550e8e822d49436095d370d9b9cc4e156e1b860087e2429e20af10444853242c821629043a8308294371f890eaa8238c9836270b3252853c43d4670a4a60dc755411c61715058a8304c3d467594ac0dc26b4e552336930659352aa03715550fa98234c3eaa14d50b6a9dcacfac577ebb93291194150167eb8ed692baa8fd71d550fca9e312b7d715550faa853542daa1ed5190c8828c29561eab0ee9878cc13660a730e84923ac161179eb8b99852cc3ba60a330fd9852ac3d9675d2a0f5c5a54bdd57eeb84d8854a2bdd720a322de5bbae165a1536a775d04acedd7792b2315858d4fa5546eb84838e2242ad6096b386252bae82566e8ab975ce2246316238b170250baef256462abe75c7844417d5ceb8ee9990cad9d74ad30540533ae2af2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d96a6fbc7834cbee0c3eaafbda6948ef565f78596953e49e7179f78b069949c2c5a0b2d0a96830fc39be090d040092e9ce8d20a3f317b85f3cceee1cf30b798774c106615d30fd9822ccd9d562f7840085e242b223fc50ba885ccc3e6608b30a598774c2fa6083305198574c2c161d0b0ed982e2c3d960a81197a827a413da7099052459dde3f121d550471825e4ea6e6fb706038281c2c0e6a650bd5821ac14d6153505ea830d42aca169b05dd8251c2d8e0beb04ad8576c3b8e149b0a63829bca4ee0c830f018304c14261cc3346d87a4c29921e6d0e94908daa4ef1f89047185bf43bfa4f450e818304c3e46649904b185324a0ee09f504ba879d410a27cc4a83bc7ed4149a0c4d199187ee42a516fb78600875542a3a1d1d245b92adc2dfa15fd27a28740c12ba17dd0a51879d4173a15e90aec82a64504217070f838221c190e17ab0435829ac3cd60bbb04a387eac3bb609fb04fa8bf8412c61fb50fc682f542c82082d0b5085fe2956f151d0e8e8238c19061e030b018304c12ba1f470aae85ed42d8617ab05ce8541cdf0e26d2a45bc20042a3a1d1d0efe8730c1906160304ae855742f6a0b9d1369873a413d20bdd054082c1c2ba61fd305358774c106609c70e6582aacd19575378eaa8238c3b0e0b870bc388b842f56086b0535830d42aca0c070b8387d1c3d8e1d4705379f0dc18260a130efe8730cfeae1e930ba8879b413224237bfeb9bb5af86f151d0e8e87c8c3c0609630b61825742fba1e7505ce872f42bd22314b81bc5cb4b32d503784718276c3e8e5dcabfebc20042f1215550fb182d54182a77970b0e8732c2d961dd304198574c3f661f7304058312c2a5614ab0ad5876cc2de60a490e719ca641502163104f4878244da615d9063882ca44f7a0c58b76bc5e24d9ae40eb0b0e9f1acb0921ccb056585b2c3ba617d304198574c3a161db30b79969aad9af15550fb1827b43dda779717d18738c18620c150a558774c13661cf30a85969aafeaf1f63047185ccc29661dd30519852ac3d961ce304c9906aad6af1d5504e185d942ec553578fc48238c3e361f470ae39972adaaf1d5504729caa4b0363d6327555155e7ac63a012c6d8c50ad2af0b3f052b8599c82ad5157853182d742cc54157a3cb89a542f1215550eaa8799c3e7e1e0d34d295d64f64e7b7b048e9e76c3c3a160506028774c29da1f4f0be7854cc13660b090fe887b246af216310f97875943a2a081939e285eac17560c0719748a212ef2f17890fb1827b443314797934a916f42ba61fd30ee9820cc39960c7305558783454a55d978f418260c2bfa1dfd2cc35565e3c1a7996b2cbc5554c5924a96bccbc9a54d32d5997ac599f29ad32f15550f029ea5cc68e6b3b333d929ec9bb64dc53c1d820ccdcf556978aaa855843c0a15d8bd4bc579c2dae589705ff52a5e3c0a6346b94bc5e243f6657a5135150a5e3a3a17bd0b3e82572d92f1f63048e8bbc43c3954978aaa87814127e0b3f32935625e2e5a4386b44bc7ffc802e6f170635829ac298e60171f00874fade2f0c010fc48755411c62a451c4488934171236a1048d8546c2f56086b0bed854ec15f61e9b0f1d87decc02e0835310b9e85c18260c5304299285c179a16f10e7887bc42c8214c90f4282d143e8a1dc105c69fbaaf42f08e3058985c4c16994a1784718314c10a60c2cb10bc30043a3a08e30bda87ed412ba16410b789405c3d0a1f450ee187e3418260c530be65405e2b4676b2b00bd379ca8cd40178f3a95f9c548a388905c49bbd4eecd57e78e8e82eac12d6238b0bd5855ac3eea091b0bbd8241c1312095d0ae682f0c2a994de7a7739a19cc8ce2a450fb082b84175659951e2485eacc1e60bbb05439796c15ea17b53d0653b9e18021d5531b38e22447160b891e9e8da844302091b0a8d8746c13ea17ab0435829ac3f6a17db057d85fec3c761ebb0b20822d42de270e78fc48238c3fda4b6706098770cd966325106165dd9e18021d1d0f3a825d412ba164105e18e77296cf08e30ea98794c185963678eaa8747411c62a450fb08278439ea08f505d587eac18d6166b04b585eac10d60a6b0f35855ac1236163b055d8256c3e0e149b0a63830ec120e0989164b87bc43d0a1f450ee182f0c1826095d0b2a8554c3ca63274aa33c7ffc3a7d64679c4488e2c7a7a21811ecc5a19e13c241652375855f447163d3d34129afb2bf4f0c010b2d85b6c2cf20a790ee0852628f4f091b3c9585eac180e582aa5d3c20042b960bcb0be58774c10661e330b99831cc2c6655a7a01d85d42cb4f15550e7982bcc2de6682b0ee985f4c1066560d0a6585b2c182a0a15279553a9e2f121555040a9b23415d208330fec8cfcc11660c733de595832c54f08bd0e6c50a9e3a5a4a0cbe53d254ce14d5ca7840a9529415d242f305ce857643d2a16c53e3582d7494660a48b853c54743ec65b252c598598c3cc617430ea182e743c7a0a233c928738af64f0801056585b2c4b0a54f90be9820ccc5b60ab30ed99dfaada4f151d0fae9614c99d615d8b293c5834f07677c6bc93c30043a3a5027049c878e460127a270bd582eac3cb65acb37898590415b208210a5e827d2f44f1d55048d85dec2bf60b891150859a414d2149b3cb9829ac2af6348cba13c5ac4a04e7f1305d5831ac2f560a6b048d8526c9f8d50278aad85d6c2f561e6b0f8d82c6c9f8f22a105c45df1e3d3e1f770bbb9471c838e1cdf2f63999ec9bb64a7b21c399a349e8e16910419874dc68a65a7b0f0e93ce4131e33990abe827842d5a399aa8e3d071cd98e1cdea0e3c75543a0a5ec7b92385f3add8f1607184489bf2ed8f155b05ad85d6c2f560a6b0f358301c3e8e178705a38c284fe8a0c82be63c7554ab7276eab663c75543eee1f3f26e29acec13a61e7d26dd5631e2b963e5305e55231e3aaa14e52f9d5431e2aaa173304c595394a8f61550b7a3c588c39c54f4784c899a32ee8f1e0d279c55d1e12da154313c482872f68f0b4305ce56d1e2bb21f790a5c822e4ee561550b1a3c20042f1215550b8087c043fc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b5f2aef8efb4e6c955df855187bc496661fccbcefda77cf1a61cdeb4efc5cbc175a521f219787834883e14af0f169a27addbf1ccb0f658774c146615d30a599c0eaf5bf2e7d0eaa56b7e3aaa1fff06078274c2a1d52df860087e2418820a410ae887744863e0988ba6fd807c3eee78deb26fdc27c15ed44df856189d0af1bf1e9f37af87cfad1bf15550faa853548cbd50df8aaa87d4c11a61f550a6a9e5eadebf1d550a728274c3c7e4b5eb3afc5554b8be161529af56d7e2d625df2b5afc7834a0354b5f8f339557ae6bf705f234654d7ebabe1dd30e799257c8d195d5f840085e243f66080b32af5557e2bde7d9eb2afc29243d2215510f08872e45479495f8400854742fe67a9f04cc87a6413b264150540875743c2264e50aa85197e6432560d1051852ac39564f8d0ee985f4c2fe60c0b2ecf5717e2aaa15d52b068828c1316468d0ee98202cd33d585f8fd790e7ce13e17eeb82fc20042f12151d29cf82a0415221e990aa88576412221ee90a5c82924c82a08730fee85f4cb029539f8b7487844a5e5439f8551945bafb3f5b1f0e6f5767e1002151d3b4f826643d3209d9320a82a043aba4092b4cfc20042aaa15d53b4f9dcacaea61e990ebc82a043c221550bb4fc2004b68e15d9054889452f53f729f0aec82a443dd250c6b94fc20042aaa151d0e798262c8d1a15d90aea87ba42dd21615320a82a043fba6814b44fd4eec9b8a572ab84fc7834aedd509f860387d1cb605409f8fa38531c2f560a6b04a38581cd6ae752b056f878b42dbd5b1f8f3e82eb42a7e631f04eb9647ac63f16572d0f50c7e1236171b0bd5855ac180e1f470ba396c0aca3f1d551c3a828d4d0b9591f860087e243a3a08e30421876bcc18a09470ba385eac2ad60bab0f8d85c6c548a22a132b75687e865e521f3c0f9f07ce83d521f8eaa9f31c166a6caebe0fd23bcf1a66caf1ef69949ae83f14af0f0695dbc883f432f04575e07e2aaa1f53046987d5429aa772b21715807e3aaa1fff0aff8279c15ae0c0f0a8f8557c12fe14ff04d7877fc17be176505d6997bcadde32190555820ccd91a0abd3c69957be2c1a501ab2f7c30043f121d550f9a906cc3e8e14c7056385eac14d6156b048d831ac15362a4532b755bbe91de72ef3db79ebbe120e4b6f3577c55ac12d62a44b977c7ffcf1a66caf0b0685efcd1de16bf0f169d3be9db671db38bd8732c3ba61fb3381d5a3be8b3a2a02a477c75543faa1635059a88a84d38a5b2b054d9edbc7ece5b02abb7c78b49db6717b323d5edbe3a3a0bbd053e8257296df0c010fc48301c2c0e09070bd5829ac2ad6091b0a4d825accadf1d8905c4822c439623570b4b7c55542f4a7e6eb8b7c2eb4b75d516fb027970aac2df0bad15229920afcdf1e0d2237579bea8de1d54b737c55543eaa32192b06852ac155616ab2c5287f643ba608330519990542fe6150b0f0582fcc855271030542551be13a648c6b237dd73cb1e5446f8aaa8205415d24ea730c3991ec2e661f3304599dcac3ba617d304198582c3a1616f32c529eaa4c8295baf8eaa8747411c61cfd057e8535c3dfe09d30a7299abc11054daf8b169376cf0764a7b333d820ccb4f61d3705d6856b42d5a53bb0adf831fc2ea271db27a38e79aed5f09b704d682cdacd5f1d870bc385eac14d60bab0f8d8a91445425764b157c75543a6a1f353fb28f802d95f55b92aed532be3ad6091b0bbd857ec759544af847182eac18d617ab05358761c298e24aab057c8984548940af84ae8580c51755f2f8eaa9949c2c5a6b2f259787cfc7bda09d32d97c5394f98d6b2fb19792cbe974e5d2f24a993a9ac65f1f3f2197c755413a6787cae97c5e24974e49532517820cc166608b3063987a2c3b1616cb055585d443ea24ad30ac885a44132215112165857243ba6161d0e7987bb4975651b4a517c20043fa616f3261787f643a86174304f49fee2985f151d0b7985cac3fb217d90631857a4bd65682f8eaa8238c7a7a2abd1c448913461fa36a1048d8546c3a3617ab0435829ac11b617db0a9d8261c3d7617870b9c892f4182608950efe8d774bf4d75cf8e889fdcaab9f153f32e7c54743ec6218106038581c120e17ab0535855ac123608470b638526c298e096b1f009933c3b060b830b5b82ffc18c622a115229833c3a561f2b0bb78774c146615d30f799e5f2c99f764f0fe19153c136e15bf11508a9143c1a5f4eb067c7e243aaa09652e1257d3e2aaa1d55275387b3ca69e35d3061a8259411de4bab341596eacac19534f8400831fc3c5a4ddb29dd937143fb217d90ba8827a4c0f5454fa15382cdc45422a450f0692e9cfc9e08bf04969deeafc9f1d551ae982594e49e166ebb27c22343a6e1d5515228e22412ca1e0d05379c93ecb4e4baaa927c2cfcc49f703726279519af89f2fe114f39a76ad89f1e0d2afb5313e3aaa5f8f0e8285c14d09e404f2c27dc91c129d684f8596878342f9e7469317b5813ea58a0b62a027d8294a2fa638eafc7c57bc2a7e173f3bc7c78fccf1d578faa7c9dd1acf1f1d552dc78274cab2d5b8fb9c78737c3cfa1f3eb9c7d565c3eee7c8eb1c7c55542a3a081505749629485e6458f0fec95c3cc829458f8bc48555481d67c6b0f4a829241862728f0aec873cc15e616f30f798774c2fa6083305198582c3a161d8b05d99c262e51f16c50ee285e149e321e08be47c799c2cae748eb647c5554182a6f32ba47c7a7cffee15550a8e99c3cb16660a528be87d3cc81e0815057495294158a42f30fec82e74ae1f0b5d260759c3e2c5a0b2d388785e242aaa1d550fa7830fc102a0ae939258559414de2383207587a54f8d60a49061887834e8d2641929075c43e2aaa151d0b0687d3ce8d24ea7040a82ba4c5ee520f0b99990648d921dd30618858c43aba2f32a907c5d443ea20991048890b2c7f465ceaa607df02cda4e08330ef95903e2f1215550a8e829bc3e9e5ca725d55c03e3aaa156505b19e40c2ec57ff7bcfb8737c3aaa4df70446826b48be615650f06957dc2a5a0a6f051f92e9ce8d265a7317b85f3cea6e) (ReplayFast.packedGroup 6 0x7d832ad969886b7d6709ee310c75543a3a08e36e108210c18861f9d0b718593c3e0a08e521d98551c3a8e086b053585a1c2f0e0bfd04c16f0864542616eee10c7e258042982146108232590418c218eaaafb042bdef8210f1fb108413c21d36e210d560c175a1d36fc10c2c5c2f1e48c70beb660863aaa14e5047285f5b90431f890eaa87d24144e0b2705d687c1413c25582e010c555418129dc10f5285b543f4a1da54de08595c3cceb7c0fbe0c842c3949b7c18eaaafb057782162d05969c92c17de9ec10ac76ef063c1a68fb309d66f063aaa08e70bab85e3c155e096f0f82bb705bb820aad05519eb0c16c632e917de82d1bbb83709f0edf677063c7ecdc0f6e0d3cec397dadc18f069c76b9b830c010fc487555938215d10be882d243c920b170f828239553821e573e7d9536cd89da9c184d69a17393836b5f4760a8704d89db1c18eaa82394ab067ac31974687062c5a1e670eaab7b057d831f0504c777b06131e9ec18eaa82394ab066cfb197463b063aaa0ba7064787c1411ca165121c585eac175632e93627858b4165a730b05f76ab062db2da010af7a0b042ea654670eaa8274c136e67e12acb60b062aaa1fff48608543c29be1f7f0eff826dc3dfe17ff33f0820fcab2e1f53046987d5429aa32190555820ccd91a0abd7860957bc4d2a797af860c75543a0a77df0b17643063aaaef410f5285d943a6e1f2f0aaa82055ae02524ef7a0c78fc18021f890aaa87ffdda820c410ae882f442fa20ad704c08285c18ca9041062b82a5c3cfad3413e7d8795d668354db2bc774d06135a09c33e799ad5c2a8e086b0b2d87dec113217b50aa67b5075a02970152a09519b1a8317510fa8826442d221e1104888a2034a8385410a9fb29030a830c010fc4855543a3a08e30b2e8797410860c43052185f9c3d6e1d63063282cb42a5a904104a38551c3fbe09bf043f876bc2f56086b0f3e82eac3e360afb0fbdba9042b6209b10b208532412ea15f104167a9062a9a1fb52cf9729063a3a16517420879f42b7a1fbd377582b7c16eecd010a9b82a7c2a5a904104ae85b7c2e5e0c070b038781c138617ab0535879ac14b6163b04a38531c1876a3010eb17a1063eee1cdf7780874dc165a152d0f4fb010320831555040ab5c04989dc041b67d830fc3aaa637b6cc0bd604e49617d5051a87414147e7c4f04a38551c2f56086b0f8d85f6c2a760c070b2d878ec52da1e0d0a8e85f3c974e446f2f6995cac3e5e08b304e1820cd76026c8d0aae85ed4173a0af5061e825d4b50df581860087a043b021d673e2791a1c128e15e10bd58301c52d9d9818b069406c147e22e13e278251c2a8e1d470bd5821ac14d61f1b0bed8301c3e8e15c70f1d87dec3bf61d070f5d859ec3cceb6818fc4875543a3acf01223787cbc1386ec812ce59fb2c2c6a60ab04ae855742f6a31e30a6494d5c2d520a1304fe932946b563123054c9483c39d22b42f640c5e243ec61fed0be78ac74bda6572b0ac8853d51c021f330a598ff143ba617d305199bb7c29561e7305c58cbd413da24c90f7682924436a1ce30e648244417920a130fe88a78bde0315550632874db9e031d550bea8741416062f14eb80c2ba4dcdd9701d380874dbce03090d3bf969c062aaa0c65362795fcd6a01bb018fc48747412ba66db26fd954942e8a15b10a6487a1470521df1280b68c063aaa08e3055187c8c3d0a0c130b8a97aacdf65ad018b16bd4039a0315550632854dbea031e0d73006d4062aaa1fff046987d5429aa54db190c8828cac1a14ab0e5585aac3ba617d30519872cc13661d730bf9828ace5660c0b05f982c243a125d9f0e9c9414cb0a61efd2594638062aaa17330e7999d7c2b2a735ef300d406c9b8a6b3b5d00936bc2a6dba01a1dd85553b4030c010e8e87ffc1812696f3d6fa600411d214e90a938545c12ee15f7060787edc2a1e5adf05bb85554175a1e7d3a6f85b542b4a0c776c00853dcc9be1d5521cf877542faa7e52ec00c5ac4f9e598018eaa8747411c61fff0f9f93ffc2cba0be30bf185f9c13ae15ff04e987f7c175a1e7d2c8f53ffe3ffe76ff04f382b5c2a3e155f04bf853fc135e43ff05ef82eb4cbdd43ff8aaa87ffc9dfe0bad24779807c2daa15a505b79ebbcf6de63333c699487c2d7e160d0bdf878b4a7764edb37dd53bfe3ffe0bdebb7fc755413a652ff0f08824442aaa74df0baa87834e46552ff8aaa91dfc2c1a1cdf0f3e82eb4e9be15a50af787a7c3f1208e30fa89934cdefe0a6d0b3682abc12de5b5f2aef8efb2deff1e670a9f8595c865e521f1ef651dfed17e16512bdf82a7c13be1ddf060087bbce8fe582b06038281c2c0e17ab0435829ac15d6091b0aed8526c29b64c7f3f3f8260417024d3ebf3fc299c45420b390fc4855543aaa74df05e785cbc2b4a1d0525b7831bc8fd61de10fca872c4d38a63b304c4531fec8fe1554ba3fc5554b0fe647f8b169d37c2daa7364ac3fc5cbc2aaa1d553a6f82f3c2daa1d0535719f38c74423a41204f9cd92af7f1f890aaa8238c3cfa0bad3a6f85b542b4a6cbf32df926fc17ca17e51e3e87ebc873e33ed39b2596fe3f1208e30536859b4bbbe0aaea4dfd46fc2dce5baea8dfd06fc3cce62bea0dfc30043f121d550ae882f442fa21e49054b8525c3d2e651f0fca8795c873e709f04ab58afe3aaa48c73c6987414139d6cbf8600874743d6a09b505778217c3cbe543f05975a2fe3f1208e304bc96cfc17ca17e50f77855543cfa0bad3a6f8f1f42daa15a52c2f82fbab67f1d1d0471974fc14ba1fe30b738777c3cfa716eae9fdd4fc3cfa1cdea69fc778470b9753fbbef914fc3cce723ea29fc30043f1215550eaa829042ba20bd10be885d243c920a97251f94b7cca3e1fd53a6f856943d2e439f2abd9cd92947f0bad062b5c8fe18021d1d33ef87ad4136a085f0597950fc175a0a9eaa1fc555411c674df054f8569415ea086f05dd821ec2f561e6b0fa382d1c16c644df0bb15df7e2aaa16d5346f59f7e3f12155504719e77c14da166d05579d37c13be15a505d69777e12de))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5514c10b5545eaa21f050af78799cb8761d36c1a8c75542ac2a5510b2b874dc29ca8d5119e1830fb1aa34e8b05f77d5462fae4e8b0ac7755463aaa0b170f82b15434aa30bad3b5771546162e0a1705d6acb8372a329bd0eaa765463aaa162d3ebd8dfb43c5a33ed2abd8763c3e0ae2e0c8a8c5d34155a15ef75287054610021ccb056587b2c3ba617d305198592c2a9614b313cc8f2ac5c16154105a0856334ca315550eaa855942eca1faf0a97a3a44c49dea518eaaac0442db2f9910ffc82cd4126a17050e8291e9c3c1a0c010aaaade443f020be104138249c3b4e1fa70fb382b9c17ce14a70f93aab043f4215610630899cc144e22a50ae987f4c67860b890ec48c8643ba608330ab387f443de217f30a858262c39961df3326587a9c72ea15a531dcada436f230c010fc4bce4439a215d10ee887f1c122e1d970fcb82d5c11ae1ed75d488262472a5f391b657827bc72a6a3910b33ad643472308010bc48555415a216d1060b8225c18ca1e090ed9820cc11665b64dac8c58fc2a3a63070bbb85a7c167eef410fa77e6462eee169f4cc876646b65e1d54ccc8c75552d221ea50ab2853942eca0a571ca9827bc2c7e0b3f0b33824fc2aaa1d370f02855543e5e0a6f3bc7a3a463eaa14d520756da463d4e8de1055365a463cce0a57059f858fd352216576d486ea4755821f16ed48df31c3a6d9a918aaa8302418ca16577380827bc127e15550f02855842cce1e0d0600875543a3a76ab061f88b84f89ee1e12405888f4c49609470aa38751c743a17ab0435829ac2b3617db0a9d879ec15f617fb0ae38306c3c761f7b0efd8741c3d8e1ebb0b3dbc045f022524f0f978270dec221f390e8aac4442c820a2104bab2c443fa24dfb0fa2874643d0a095d05f89405c3faa70e6e588c5e2411c6e5110ba887d442b2209910be790b2cb3967ecb0ee9826cc1916b6110f04827243f62151505098304c3e469110f288c755411c608b33fab820cc14261db30609878243e466dcb0fd8a44441169b1118ad8854649bf59111860087e243a3a164104ba8e24c185a26230f5482574299250170be48d1cbec23b6810fa76d8462aaa173304d9875cc39e6098b0ba887d442baa15910b4882645c8221e096e0882f4c3fa617d3041987acc18e61f71256987715d3c23c6eee08c2005b5c20a81043987d042fa615d91369823cc3b8a0c58f208c20042f120ac90ba0990cbf02315550faa85354643220a33b9587aac6532dae0f808cbd24a92db0118bbb82cfc2d3e0a570b1f824fc13dee7e10f52a5f843cce155504c78595ca43edbe10e9b87e943e5d97e1df6087553cfc316674df069f861296154b0ee985f4c159679daedf0d8ee57f419be18eaaafb05dbc21e670b2b87554187e098f04729b0ed63821d370b0682cb5e1c245bd2a6d997dbdbc3165704c78799cdaad8de18aaa828142aaa1f63040aa3b8415d2cee10522826543a721ce30b099fb4bd3c317333219824443ea189e1860082e243b120ab10b7885903c3c31f470a6385eac14d609470b03960acf89d9ee18555a6b83ddc314e51c446bb8641462672e770cb6f42aa98ee18aaa85e949565b6e18bc499acc14921e911fce69b862ab60b5b0bd5829ac180e2f04ed70d569c10019ae1990c9fb6bd5c315551aeb9c76b95c3164b1f298792be5c3412b71706cb863f120b490ba4a0b83c5c376c715d8b5384127182e1850b8e174ed8e091b0b8d8aec4127217ab0ab58301c2e8e88e0ea70c3004dd8e88e104a385d1c2f56156b05d587c6c2e3622a105c4a4a843b1188e1a66587473e1c31fd3216993b6ba1c3c7a10b06b03842a7edf60e070c7ffc45fa1e4f0abe877fbbec31e9f0fbb85cfc3c7e15550eaa87ffd6ac21d350b9aa358413ce0ad70a8f877fc189e41b30fa38531c2f560a6b0aad831ac2c0e32e92d659976c12721e390617826bcde26081505b785a54134a20a3221d635863aaa09d30f9f6d5863e7e15ef42b08263d4ac31d550f829519b0ac31d550fffae18413ce0ad706278239502c2162d0556826b4175a17bf0b5f82adcb7d674eec0b0f1984c9a68d40df30c30043f12431f25b7b9e841712cfa10458872c4cbb616410aad823c48b99c6618aaa87ffdc8c216bf10c49a3bce5520ab70a9685efcf89e094705a385eac3cd60c070bad96b2ccbb609390f1c830bc135e6f13040a87e9416de1695105194f2cc8f5e4618fff82cb43c5a0ab7290f85efb70c31d550b2baa18411ca098ed430c263c3cce581b280d830fc974e709f3663828fc2c5a0b2d290f874db7f43cfa127498556c2eb617ab795073e8617560c6b0bd5829ac128e14c72d8179e8691de1d88d3d0ce224e84dc7a18eaa87ffd9542150f0a6f87dfc102e1e4f0eff8527c3dfe1dd70bff855f43e0aeda10f52874d454fa09b7134aa76876b426c4ef6d0f3a85934244bd4ad0858b5c341b5a18aaa85b54a1bd95a18e8ebc684180e17ab052d8556c17761d87049c8260c3dbab620e4d0c27844d2ae1a0f8d0ce5c42f561f1b40d0b86863c1a501b26e2902eb0343269530f188a8418fe1e2d0adf8d4947d39cea18eaa87cd47c021f470a6385eac14d6155b06358581c65d25acb0b179c91c2c5a7f65134a72a8645fafca12a337ca8668ea509ed950c24e43c7292a18ad08b1c3c5434c8305b168a8612721e390f0c95b6bf9431d5504e987ddc18021d550e8ebd8843d6a09b504338215c15de085f0f2f87d7c2b021781042e831742d1e1f050472b5c8413c209374050858b4155a09ad05cfa98842b3d80a1847182bd417761fbb043d85eac14d61e6b0fa385e1c168e6182eb90da5cc177617bb0fdd821ec18f617ab0435829ac3cd6156b050d87c6c3cb6153b0b2387d1c1836165b0f1d87aec2f0e0b1b05a387d6c3d062bb1049c87265ca420bad115082e243a8a60c4f290c238d62420c1305298554c58860b630ab182ab43c8a09450a5288a4c3fe1b1218fc48755411c60ae30b8a82b0c876617630556826b42f461d2505929beccc12608b4fb10c54fd8c41b6218600857d43bea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb88904c482025511215a904d488a4c2e161f0b0bfc87f943ba617d306178262c3956321967706e2263f1217b10614820a43cf1a8898fc4855543ffe1fb10404856a4135217f967d8830bb8113bf09117e602263ffe1e2d4f846fc263ffeef094f84ec6c42f7def098aaa87ffc17be7b6f06038581c120e4b6f0bd5829ac2ad609af048d8526c12d617a5306782dbc3c1af0e14f70820cc2de6267325d578c263ffe55db0bdf878b50a12091b058d85c6c2f561e6b0ab58301c2eb6174748f893bfd4b62a5098b06b1427e1c28208c284c2e243b121fd10fd887835e1c29ee1041985dcc29e60b0b044582f2c3ffe9e0905ef7042618020c0710b885eac2b4278dacf04c30043ffec609060385eadf812155b13398313c42e215a10f1c718263ffeaa090bd58556c128efc091339a47c354131fff05d58286c13b61cbb0b2387d1d66e20b6f5e04a08264ce6fc09d7589fceb78130c010aaa87ffc189ebe6104d782695c8120b470f3585d6d6541e40985b19831461420c230f21a602567e27246cc04c30043f121d55047187ffc185e5acb0ead82d6c10d60a6b062387aed8fe2164104048790445260a5504d487f94292672a505228208c3e72155d05f471fc618021d55051085a842b4217f9054a859542c4a17a30bee8216367e308010600855543aaa151d0e8e825e42d2a1625054c87e642f321e3905ce82a0416b6155d0f208750414d6095d0b208910c3d761723047887f9448a1e9f1b241beac416c64c83063d855ac3eb6a6b0c8f8e9ac4189de1f18eaa87fe4166af1b1060087e242aaa1d550fff85efc3c5a1e0d7870a7b84106616f30f0582c2c1116174b7bd8a01c4189e0b050a8282b3c185e4eff6070b4385f8e2cf7105b785a5571e20b890ec487f4526e209a504d7822c43962cfa10b20823c429921f1b054d85eac2ad60947056396c0b71e308010aaa87ffc2e36431f0ab5826bc2e8e081504d282d8dd5c2ee7106118234c2a821531170599acc3c4209210b6673dc74ee2091b0b8d85eac2ad61f470ba39c03b4ee31d1d0ec4acdc42f56155b04a382d8cc18a1ca30b92825742bba1638d9b8c2eac3e3660cec9b8c55543ffe997105b782a154ae209af040a821143c86176304a385d1c2f56156b05d587c6c2e3660ced2b8c30043962cfa1218f8590415e21d88ccb8c30043f1215550fff85a55dce209af0458872c59f42431f0b208762411e21fb10a6488235d4e1ee718aaa82055d5c208d3190c852ac39561eab0ee985f4c3c6616730ab9829cd6dc2091136477a9c62aaa0b6330628308c3c860c250b12832143f321799040a939cc4885fc718aaa87ffc180e160704839ebbc2f560a6b0ab5826bc123609470a4d825ac102a0b890ec482d8cc18a60cf0fe887ec418461e4305b785a54134a1625122187e642f324e72c038c99cc3aaa1fff751882b3c120a7247061773ec62d2a16990b127dec62aaa1d550fff87e8417be09e115228313c17560c6b04b5ba8c42f560a6b0ab582b3c128e14c7048382414f6de5b0306179c03c16c609af05b798f2c184616950b4c9c8ac2bb208250ba885614ee55e5b1ac71874734b63091b058d85c6c2f561e6b0ab58301c10f617473db7b8a85f561f1b18fffac6c617be521f3db78241cd5de81b0e0d8dedbc17bd81b186038b1345121beb18eaa8274c3d3eb6b0f758c9e2c3f11aeb18aaa85b543daaf810fb58c2815d461b6b18a9f8737c3cfa1e3f435869ac6127288e10f1c61ac62e7ef2b0fd58c755429ca0bad30628251c2f560bab0f8daf083e5639151052b8599c2c7e09ef0bbba0ac3856314f11c2860ac743a2f731049fad2c53042ccb10af7a5b4399630a17058b82785aaa1b4b18aaa878142bded8b152a88595c3cce0c3f2197874dbb1631d550446ac2c42e0a0b3f0b4fba8c43e9db0b18f338595c167e169f1ef6855559e62160d236dbc3855e6216d57c086bcc6f0764dbae798d79bc3a6d8f31b15387473ee630c094b98854b4147d9731f01885a7c2aaaf6310ffc87b5439aa160506028781542621e676a98ad4c546620b9705f7a27449e75a331860087e243aaa843104c78755411cab1c104d68233c3f9e60f36fe86d4c62e3ec830ea98c75542c1a69a52bacb84c43dae1fbf0f5f8293c72d216cf04d68239439da3d630f0e9ad5cdfe615aef098dec9c5a3da1318eaa82b9c11ae161f055f8733c105e1f8f04d682394e5524556fb18c24fc2aaaaa31063282cfdd46240470b06875553b4217050e829613bd4631f3955606a8c63cce1d554e1882e5c2e3e17ef05f7a2744191e5beb04d687c150062160d3925670c7e862160d059f8bd2518634dc5309d7d0c618021f890eaab20c5b7a2b5a15418a10c62ba217d10f248795c162e08e554e06a0c78062098ee418c75543dae1ebf0527826b43e0ab1c0f018c57bc167ebfd0e018c783500636b3b26e2962eb7fa3093f77e877f474dc232e91d007bf4727a2abd10b4f85554b7d6bbd10e6a83195b7a21e0d236dbc384f0765dbadde8d53e55b81dbd18eaa85c159542b950d5e8c767d668215550e6a85b543c1a7f3ac9e8c58348db664d378708bd24147e08010a8e9c76cfdb61ccb04198774c17961fb314e4ae744396a0ab50b5a85a7439dafed0dce8c55543aaa41930e6a8263c3e0a7dbac4e8c55543aaa1ea504728323c3c0aa650d0e8c7e843c1a169f5b687fb463ec61fff06258752c3c561ff518e8853342b2247c4db68c2cfd4da1d6d18e658e94b2da31d3705d6bb3434da3b7510446b534585a226730ae982f4c3fa61dd30be9820cc39960a4b06398f7b5e1c2405305df70b462bdef4d14c10b5545b2a2e4d17668c263c3aaa1f050f33bcb83e9a30c090596b9343a9a3162d05d6b934781a245bd0e9b71346100209410f2882a0412421ff4cc68c20042f1215550fb1825b42ada1ce3052482e54132222a31fea703462ba60bd30fe9bc3843ba617d3041982efc39960a4b06399014b6ea3835165a8916f42ba61fd30ee9820cc39960c730555828fc127e152d152972d463aaa) (ReplayFast.packedGroup 6 0x179f053f855fc2efe0b8f1d9b872bc3cde14d30b0e8732c2d961dd304198574dde91c7e98b33a8fa4131dfbe98fc4874743f6a0ab14394827d42f561e7578e4825742c921cf10afebd8a347d315550f02827bc14ae155510eb85a7c3f121d1d40f4873c43e12241b0a64827d42f6a095d73648580c2a5244af0f368fe6429da161d0e6587b2c3ba60a330ae987ecc296617771339b6b8303d308010a8e8747411c637670fe8852c5b19222230e948dfac3cea095d1d838a72c2bfa15dd0b7c8780c39d21fa90609853b43d261e6d0b0e8732c159616cb0f658774c2fa6083305198574c2d66170b0a558742c2de614b3145982dc481ca0b690fb4877dc141e17b7043b8243c46161784cc74c30043aaa1d1d047185a0412ea16f14914b50a54ed20c350f1a87754112a96a91e9e8da854a920c1304fa8246c3bda17b50bd5825742b8e3f98d3b4c5e242aaa1d550fb1ad9a43d4a14e504b2858fd5ad216e50f7285794113e088f0ae785ebc29a60c690602856442baa29813b3e8262b5ad315550634855542a3a1f6360b4a85a43d3a099d0fbe87d5c3f1e082f0ab7830142b223f8104058302c3ba617d30b9982f4c4ce61750d0b4c2cfdd8d1c169840085e242aaa1fe1040883044114e16a70e938a604180a2472db34c75543a3a3d3d6b248da854a922abd7864822d4d05e09f5048d8546c2f6a17ab04358257411b61cbb057d85c1c2cb616db0b9c996cd295208bd06167b1a62aaa1d550f528539412ca21d70b4f85f3c100217896434822042da21ed10e8b85a5c6e7a15911e5e721a62aaa177704c7829bc3e5e1f3f04029acbc2d2a26737ba48828c142aa8c8cfd4c7555d652b7a97bd487d94e5d5f7a9df54bcea36f531d550471830d43baa08954b548da854a920c130e788246c3bda17ab0ef58566cc875f3a98fc48747411c6fea970d48592439e2a9a90fda82ac50e5237670bd58746c16361deb0acd8261c3e8e0a6b0f35831447c021787043d8c04413ea0c130f3a8f10b53530c010b2082eac18d617ab0535915944445e1a98600b63253d52d8a90b207faa7b492db28df54c755412ca682ecf54c75541756238b0bd58539412ca091b7d548dd9b2d531f890eaa830d43e2a224d0a647eaa618021f896d94b62a42c82797305d587eac18d660f30bd5821ac14d60a5b056d82eec2ef6095b0f838536c298e08d90b9c8aa0c3c5294a90bda8958329531d1d04718257429321e75053c877f58e51d8a98fc48747411c61fb5439485eac3e361e5b046d85c1c3e8e14c9046c85ce47c021711145582c6412ba1e751f6e827d46d0217bb043585b6cbf4e38bd6394c740c7b5587298e8e82eec54564caeed94c301c6b26f128f594c30043f121d550f3e821f443020c070b038241d036217ab0535855ac186a091b056d82eec2ef608470a4d8536c12d617390b2087ed4156237670e78853242e2216791c5e85c0c2f8616f50ae685533e2530c0106038781c120e17ab0f35855ac3ad6091b0b4d85dec2bf608470ebd825ac4d4e1640fb14c2ac41632376726578546c2f56086b0ef58566c3cb608db04ed85b6c560a1cd917a3829e43d9a16f90fd4648a63aaaa4296a14af0a4786614e5136d6f0a63aaa1d1d0afa827d42f6ab7c904ae829543f222f66ea14c755503620c351cb5690a63f121d550471821f443020c0705038581d036217ab0435829ac186a1eeb048d8296c15b61d9b0a4d8531c6ece14990a5887c4429921e790fc88c0447155b7c98fc4875543a3a08e366e485eac3dd6091b052d82b6c6ecea5490a4c852c4186a14c90f888e5ac11360a9b0f3c8257410d6156b0e81877f42eb21f0705638f6ab9b931f890eaa874743e3609db057d85fec180e17070fa38532412ba3e010f8a8580c2eb2a2c925b38826be3930c010fc482eac3e360c070fa38571c2c8214c90fda85c459d919ec9df5887bfbdd93388910c08932b9d931d5510c08f804515624cb05ea8f4abcd930c010e8e85c442c821fab04b5821ac2ad616fb04838860412ba296d120d8580c710e1fb9064168b263f121d550e8e8238c3e3609db057d85fec180e17070fa38532412ba3e01060987c542eb21dfd104d8320c17aa21c0ec64c52c415627972f464c2f143bb1a8c98fb18788d7e921ce2f864cf0cd036221811a0e643277d620816f064f0325aa920c0ee064ffd24a8cd80c9df5885ffbfe93beb10f9f6fd26155608330fe9bbd264ce616f305e59254cf2f9f7498aaa854743ec615d305e987f4c2c661dd30be9820cc3c661d2b0ed582aac2f96495306318750c2e862fa30e7182e7413da1e9526127f526858a8e48dea4c7834b18e854924a98574c3fa674730ee9820cdada1d549e7248543b2a931fff64a487b9b4a931cad1126bbac30a9315550f02899ccc1f5d9498a8e82f2cf68e44f2d4a4e25242aa9c949df5887f9b12931e0505a885ccc116614b30ee9820cc146615cb0a5585cac89e61ecb24a9ab926d92e1662e724c7e8dec918e498f06b1423ec931f771884afac3ac930abb0f5d85eac14d61f1b0e8dbbac3f4931d550a8296b2bb493eee10eaa66927ed621554f524c75543ffe0c090a72b87c590921fd50b1a88a84b65669c50f8d8526c153617ab0535855ac2ab60c6b0563aa124c3a617bf0f16b1124548a0bdee224c55543ffea6b106278781417bea50929816a1263ffec1b0e424c55543ffe808978d885efdd312d9890e6a90b14189e1605060282b3c185e22fd0fffad62474020b890ec48556c2eb61fd10fd8b04242f561e6b67b882eac143609db0b2387d1c168e0b6f2d8182d8cc18a30a104d78308c3c86ad890419a7b842c1ae9f105ef6b6262ee614f305858222d3011b589848d82c6c2e3617ab0f35855ac180e175b0ba3a9ac3b313e309055eb0223d3131f890aaa87ffc3f420bdf04f087d84548a0ae1062782eac3f560c6b04b5878142f56086b0535855add462081b048d8296c15b60abb04a38586c12b615db0a638241c159e7b6f05b198314e01e5b0318509fd1418468f3172d882dbcc796)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f050f06bc4e3b8f31e9f5f5c671e610021789623c87c043fc208110f1385e9c3c1aa949499c8749b88f3169f0fffb21e4181e155f0fffb9ae52d720c4ee43ce01e580f2d07957dc8263ba0f31d1d0b6cb5ae414ba96b8e03cc7fddad7180798eaa87c142e0aefb9735c876dbdf731e0d715c6bee735727746e7dcedae5cd72164efbdcc55543d4a1665053282194174a1eb70b27876bc3ede1fdf0eaa827842afa9db978dcb36e417561fab041a878d42f56086b0b1d874ec3e8ac2b10a52676e612b20af17be08aec39b731d5578dc82eac3f560c6b0bd5821ac14d6091b0b1d82aec3a76149b11509aecc3baa08551c289f9cbe3730c011774859043ab61cb10b0c821ac3c7608c4ff5cc7835be71beb98aaab5ae414ca96b9675c6bae63c1aed38e75cc2c9c162e178f7d5c6dae62db296b8eb5cc7835197196b98f06a4ce3cd731e0d4e5c69ae7f57216d90f06b72e3f5731e0d449cb72e3b573beb10eeb66ae6399616cb0ee9820cc2b9614ab0b95b652492a6fe58f15cf72e57d62a1590f67a692462a62672ee5cc263d397315550532b5ce359734edb3b9db5b63197316670fbb87a7c3cce16574c5c8565c2cee1cef040fb5ce5da720c8ecc5ce42e42f5a1d570f7b87e7da172d7390bc7742e62db2c938c85cfcce42d3e163f052b85dddae72098edf9cc5d3558b1df398400854743ad20b690adb82f5c2ac270db2b4b75ce62aaa1e0571aca15242ba61fd30b198774c10661e330e6582aac2f9649535bac7cce62db2163f052ba24e326731e670b2ba95842e7e09ef0b339519c2a7e163f769cc57bd9271ad3986008555410ca0ba50a9787ebcc84a9c590aad8756c2f56086b0a9d878eddab20959057887c9392731e3f449cc5a7de273de390b16bfd242e5a092d0e968737c3a6e0c3f5b1c828fbbc731555059fb38e429a6ff48e71cffd243f4617774b1c6d8e63aaa1f6561ac658e6127e1d5553eca30e5e472a4390f52874d439be1d37441c93b6c8db6f438f91cc7e8558721cdf1974831ac14d614c71f00874dd107264d334d29ec9c9e71ac398aaa8735518618c398abe8737be87345bd38bc953e4c5b63245048e690e62aaa1cdf0e9b855f42ccaf0391f00a20e49db645bd32fb620e6d2ae0c3ef81cc55543e8e14c70bd5829ac2ab60c6b0b03824e43c7265db1702be924de261f2f0fa78dd8c2f9e0a6f040a907acabeda7d98aaa875542a3a0c090fb28737c2afa09e15aec830fd0ab215ad0f97b0d6410ca0a3f5f2cb2b84b18e7edb053787434106615230ba585cade4b2742505ce6d7669db6773b0aaab2b854fc258c7279c8732c159616cb0ee985f4c10661fb30425852ac1356172b05faa076439aa08d56b6c607662aaac8d913cc828fd89b216ad060285814631617cf1d0087d3badb317890fb1b2b854fc24f397e048732c15961dd30be987ecc10960c4b0a55879cc17eaecd90f768932439da09ed0e7189e64149215432de9b0543d9b308010bc4a634589a20b511e558264415020a490aa082f2389b3151d6d70aed65aeb20b9d05a185d7526b20a8ce46cc55542a3a1f630e76a5565aeb20b9d792c82d0c3aba175d0b118738cae8e096d375987d34b6660b55394b6dd675c921e62ebacc54743fba151d041e830f414c6154315a86ed669e721ccb0b658774c10661fb30a5585cadfcb2745549acdf34d31a1e3598e958afcc94f5c3598abe827846b3646eb18c5b09633ab3beb10a4f7b5662c82161933c1735677d6208dec6acc7ffc2ad2080f5f588243b2ab31f630f318598c2a866f46c2acc55f5f4b1f9598eaaa4465d8b226db05b285ac544b2d718c4acc30043ffe084148648279b22b3beb105ff785677d6216fed0acc75557d621f050f277f966a44a1f62df2cc75542b5a38891e9e8adf461fa1f350f3488a849cb6089b0aac8256410d61dbb1dc17e9662b5aa7a0dd2cc30043c720939452c825642c322800c52ce8a843a39f259a8ab8547364b31d550b588b25c3baa6896d12cc7454d12dc2599e0d82ac4f24dfc5990c08e5d378b31f47162689e4338b3429732ed7b1662a7eac59c88cb44652632d9917bcc8da4c3c1a15550634ae1642ca2bd990be76e16612f2093f059f858fd10b209ef4fcc62166100217890aaa87f8410220c110e5385c9c3a4e0b51040a82ba449699f998eaabce6412ca38891e9ea1e63ef33155573cc85c3c10ca1e4ef3ccc555414ca17a505d761e662d3e1777052b8263c2aaa1f2f0f9f8ddb429a6bd48f9ccc83cd8732155531e585c3c134a1f0ee1cccf3cc2eee169f17b96f6662aaa1d550e8e89b6dae321ea505ea830d412caf0997f548a5b515321fb504fa879d412bada990bd58796c11b609db0e6c82ce413f250370a488284c18d208010bc4855551032d6990ff08312429ce15e70e5385a9c75a61726eb4cc27bc14ae15550b4f8875c127e177715b387cfbb5331d6b048d85a6c2ef615fb18fd62a6618021d1d0b2082eac3f560c6b0bd5821ac14d60a5b0a8382fac12b615db0b7d8536c298e1f19059ca126413ea17b504ae8580c710d84998e8e8238c3cea177504ae8ec1c3a061e03136582f73e1330c010b40825d42de209f5518c8301c140e515b0bd5821ac2c061e03048d85bec3c8e1da311798dd9bae330c010eaa874747112a5491e7d8246c2d0209750b7885eac13eaa3190bda8775412ba1603335264c663aaa1d35155e68c663f121d550e8eb66444db609f50bda825742c0617595c8c82f545ece4d5b22ca87e442f5614c9048d852c46ecdb919d2a48a2ec3a3617ab05358ab9c834a176d0a589056ba2331f394b0c644663aaa1d1d0f9a854d43cd222a11c448f4f43e36244d1e7d85eac12ea16f104fa85ed4815d9619d30c82434c8dda6198600855543aaa1e0d4c74a7ea5dd921ea50e9a82f54186a14e504b2bfaa44db6296d7df48590417561fab063585eac10d60a6b048d85a6c14f6177b0a838761c2d8e0beb0ecd8256c2bb616fb0ee38526c29b614c70634b1fa5103317890aaa87d8c3f5a086d05b38555c2dee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xde857402766163c1a1d5574028599dad0a0b350b9a85f54126a17050e82a3a143e9e17cf674287e85bd0b61732f69820cc1166572ae742ce22478e98e8590c09fbd47111b685849fb5a162d3e163f059faca134d0b155574028534dcd71fa85b0b9820cc11660c730f06b6b8495a615d30ee9ba783650b1555418285834121a0c690aaa87555d00a1fa30a69857bda172e3050b1685cb4125a2695051f8263c14ca1e057b82a4c65be0a0abd10c0821f47112096505b2829bc3e5e65cf13398574c2c66f7490ee9878cc39e617cb550277c17900ae8050fd1be5657e723a730be77dc163aaa1fa10e7a8a91417560c6b0bd5829ac12360abb0a4d8531c45423e01798282d9564b1f3058aaaba01429a65f2f0f9778c162aaae8050a69b72e3060b3109568285555d00a14d30af7a9ae35a0b15550eaa87d8d900ae8050fd18534c2c5a172d049689a542bde0a3f5b1c8263c14ca1e0561029919c12ca0b650537afce43e5e0abd043e9573c4ce615d30fe9858cc3ba608330f19873cc131608cb0e65874ac155617cb0f06aa81418c61d430e718be8c9e6679cad502c55542a3ae8050491aa324173a0a150af4ba3255009c205f40287e84548a7ef505d5831ac12d660f3315785eac14d6156b0fa787834b32a1d870a638241ca30e1e8313c0856442f9de805f6fc9519b500baee1211572016111a8df90b16874b43c5a0b2d67fca7fe5ec921fff04078247c11feb7f8cffcc227c2dfe090f5bfc73fe62aaa1e270634a55236ff3169f0aaa875543ffeedf904ff857fc13ce1cd7056b8303c2a3e155f0f3f825fc29fe1dff05ef82adc2f7e14e50634ba9243e6a41b30a63982bd78b1edf9eaa48555418d2ff48c6fcc55543ffee5f90a6982755c191e5f984f7858fc2aaa89790f528735415aa08d52a33855543aaa1d1d0471a3be42cba1e5d04218310c2c860be30bf185f9c13ae80c905328593c3e0af7b8c77cc78fc2aaa1d556724b95e515f20b7d0a7382b9c3eae08d70b2f85bfc14ca1f8f0f82abae315f30a570fc4855543aaa08e34c7c8779417ca17e505d382e5c15de1e1f4eac8599414ca086505d2858dc191e152f0fd787bbc3e0a09e10abeae964878aad38cc7ce83e417fe895946acb09e43dfe08df0a6f8775d1c929278d07cc55543aaa151d0b328299410ca0ba573bc856742bce0be70f6b85d7c15fefc79052779de62cce1d550e8eb35e414ba16e70a6b82fdc14be1cb70427875bc3d5e1f050eef827842afaad7934128761c2f0e17ab053582eac16b62ee8d6bcc58355971cd798b4f85ddc3aaadc790f8285c15df71e5798aaa855a43c4e1e170abb85fdc3c1e150f0b32829943c1aacb8c4bcc555418d20a570bc487ffc2e7ea6790af38783c13fe91592032874ac2e561dd3041987ecc2d961e0d048e878742ada3388d33cc5ddd0cf1c6798f82b5ae30cf3827944acb09e4a8ced54970aca7b257d62cd596d5c8537dfa9292798f06a8565da721e4ee13cc789d2a918279849fa71e3f8f3) (ReplayFast.packedGroup 4 0x9670633ab3163d3e9744e662f43143eeea4c50aaaba01429a61e0d6b9c6931639beff450fffb20143d3ea685062785e3c164e0c8f042782c5d2e8a158ee862c74743cba155574028534c3d3ecfb8ffa2c7a7d2d71bf458fbb8595c2e7e153f0e6fb20143d3ed745061f6dd163f42f984eba2c27bd2e8b15550eaa854743ec6e8050fd1bfe15068a099d0a718539c3eae14b75b42821a42e5a16650ffc87c143a0a6e46c1a2c5e242aaa1d550fb1ba0143f4614d348a287eb410da0b670aab85bdc2f3e157f0f9b8f5cdad0a08690b3287fe43e0a1705050e82e3c299e16cb0ab0b8e13228b15550eaa85475d00a14d34322856743b3a15e70b6b85addad0a08690b96859943ff21f0520328293c3c1ae358c322ee115b48a0a577e22769162aaa1d55740287e8c29a60c273164821a42ccaa245633c8749b448be8050fd185b64cb2dfc458eaaba015ad0a1ff90f8285c14da4a31090b4fba0143f46c4450b16b9614c861c4458aaaba01429a6efb8dc22c5555d00a1fa30b1382f5c66e608690b32855543aaae8050a69b19e5d00a1fa37f5c7fe163aaa15ad76c287fe4166a17350bea824d43e0a17050e82a3a14127e17770b1f8599c167e169f052b85555d00a14d369c2b3a14131e0c69735c74e163f42310951c278e1610666172d1c2c263c2aaae805053287d3c2f9e1e0d5cc27b6162a3ab58504ce8539c3eaeb684dac2c295c2cce17776b4279617d00a1fa3134ab661439bdf985fd42ba013730b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc8258fffb2015df8a156904938245c14ee16770f7b82fdc101e160f047bab3143aedefc58fffb2015b78a1fa70fcb855dc29de1cef0fcf8297c12be0b5f04cfab314393ddbc58fffb2015fb8a0ae50ed38765c3cee1fef69e2c287c123e0b1f0ef787a7dae8a16eefee2d519d900a1e3f72e282df415ce08d70bfb8587c39fe0abf56628577bcb8bc80564e28560c17ce1ed70f0785c7c15fe1ebf566285f7b938bc8057f6287d9c16ae09f7040f859fc3afe14bf566287b7bfd8b9ac50aaa87555900ae80555628569c2b2e0b9704bb8787c3e3e0bef656282994191e1f050f4fb5a143ddd9ac58fc487d25558b1e675fa272b1662121fff64028295d998a0be10fe38789c2b4e17670e7387b9c3bce) (ReplayFast.packedGroup 2 0xe8050fd187a7d904a092d0f1fa70942b4e0b9704bb8207c3c3e1f1f05f79a61c2fde1eef6b4287fe4166a09350f8285c1418d20c8f05a7829956e8a1e9f6412858b5f8b20c07048385eac2ad6091b04b5a2783384b1e3f5fa27b0977e8a5466d612c7ffd900ae8050fd187a7d904a156904938245c2cee1ef705fb8203c2c1e08f719b9bfe143aed)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xec24d692f14952a4a9c25041387e9c17ceb124ca92c565c39de171f589271497900a1e9f0f1f82df415ce08d70bfb8587c39fe0abf6ba28577b624b1e670aaa87555900a) (ReplayFast.packedGroup 0 0x1fff6402878fd064a0ae50ed38765c3ceed3c4c192c7ffd584aad2504f38547c3c7e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 102 ||| pos 103)) (b8 : f 8 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 72, 76, 79, 97, 204, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 204 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h72, h76, h79, h97, h204, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b38 b39 b48 b102 b103

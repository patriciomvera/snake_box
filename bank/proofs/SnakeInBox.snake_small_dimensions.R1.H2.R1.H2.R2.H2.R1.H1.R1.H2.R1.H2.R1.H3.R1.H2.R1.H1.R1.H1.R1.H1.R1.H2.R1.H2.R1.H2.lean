import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 14844816416771)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (leaf 14698127515))) (.fork (.fork (leaf 10671579283) (leaf 10403078283)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 34636696870935)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))))) (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416572945) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299813)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702591025317) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))))) (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 127007486173319)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119310502109321)))) (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (leaf 51132458688525)) (.fork (leaf 59928820162629) (.fork (leaf 51132458639373) (leaf 59929625468941)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232104534031) (leaf 52232104501263))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (leaf 53331750412361)) (.fork (leaf 53331750412305) (.fork (leaf 53331750395977) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 64327135158341) (.fork (leaf 48933972254741) (leaf 64327672045637)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426915254295) (leaf 65427317907539)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 135804653084887) (leaf 135804250415255))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7718363235)))) (.fork (.fork (leaf 6913024035) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 1925227)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 132507192107241) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393817) (leaf 66528440295513)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)) (.fork (leaf 16846250203) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4211047)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4292975) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522401) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424121)))) (.fork (.fork (leaf 4473273) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1138795) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107331696))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 109962706092076) (leaf 112161729380396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 16308928564) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 16107044923)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13691805772)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925315) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 13422649416) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 16309190740) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250f618591411b127c98fff82d74153a2ac899e4c20cc3dce0de71260879ec2ef60c9705cb82f4c2fa60d9314204bb261c063f889b64c5f7410060b989d64c5dec1a2d2ac98fff85d745b220b5c9e64c20043de2175106a885a041a16088b05858322c14960acb05988ed2615220c0895a4c237417a62d490be94f5262c9a0ba296a4c5f8c2f260c3c92a4c25642db13949841987a8c3d861f3304c9827ca5c930e17068b879ec2ef609970b4b8d88244931fff05d68333a5893094d123889a22489317a31c24c2e8c19862e809824c209440931f390b474fe26100617dc97c4c304c10e5378986bd89e2618ae08729dc4c3834181a1e7d052a48e261002095b0bad82c2c2d160d0b04a5824c41a620c910b3085a026d13164d1ab849a26129a22889d44c7ffc2c9e1fad066748a2611ba0cb5045a87c5442e124898b538369c3cf61f7b04cb87a5c76412f0984cb8595c18ae0d1716844ac263ffe1f8d052748c263ffe1f8d0bdf4b42611ba0833130485a8c14460923061e8f8263e660813060e821ca4c1308dd04198330c2d860c3d1e04c7ccc133a36709a04c387410e52409865487a627013094d15984a0261296168b0bad4802610020abb0f5d82c2c19160a4b0445824c416620d5116784b7c612aa0c3c9af8c5a9c1b4e1e7b0fbd8265c3d2e36209f78c200411960acb05858322c1496088b06988f3c62cc22cf186b085a0269e316cd058a493c61b2609f29c78ce744151d28f186008278415c20a409fb8c79541a692f7184cb8345c460127718b268a6c276e31ef10fe98b1c43ffd237186bd87d1a7ae3164d1bd88d5c63caa08b492b8cb38472e32c310f2c4a5c63ff21e9298b8c33041a29217185aa830f27ce30a9105984b9c673620d169b38c214c184609f29d38c2e1413652a71840087d742dca174c9e38c225414812c7184f6837b46a2124718b538269c50e31e7b0bbd8265c1a2e32b097d8c3744148137b18b538269c3cf6177b04cb8345c59013db18bbd8269a5b6308251ad8c7ce4117217ae9cd8c5dec188d29b190f0879ec12ce099716408345c2ef60c4704d38b2c2656317a31b4082e8a79631e550b9a4b2c611ba2ce10f2c8ccc4626216fd0b9a82ef418792f318412858a4172208b09d98c29b456631715065a4ccc618022ce10f2c8c4c42e6a0a8d061082e841481313186008237412aa0d551b18c30f44c630c6905204e8c63f8a1fd30fff82fcc2fe609329618c300411ba17a905d48a0c6187a0a190520480c63ffe0a4b04a582c2c2d160abb0bad8d5442eb923d186008b3843cb208190fd48290273a30c0106f085b84148121d184b68ea427da31f5d0bff8306c2fb61fd506ea824f42e0522d18f3787e0c157d2cd186008ec0413c20ae114004a34618020a4105f08fd462cf61e7b0b7d4dd46180208250520859ec3cf616fb070b8cf8417c135518f7887f4c3ffe0a9d064e8854618121fed04994b9463c9a2c809b28c29044ca3167b05bd823ec3cf6177b067d8385c172e17e71e008d64250a3167b05bd823ec3cf6177b067d8385c172e17e716404ce463d060883061e4f64612720a6e96c8c3274562135918b268b2024b231feb060d82c2c191608cb0f2582d6c6d23175d1348cca4416b93a91847d89804592132918f78834c441220b309648c59ec16f61e7b0bbd8325c172e36209048c35243d120c089788c325c17a537118fff822743e3a2b118f7887f4c3ffe17ed05f68d446181209330b658262c1b75311184c88222242231fc5061487ffa5c230bed04994d846180208dd167082184143231210f9a4f0463ffe1f6106ea87fac18360a1b05858322c2d160abb05ad832ec2eba23e105ae4cf8611722c8091f0c7f143fa60a051a508340c11a629e185598c7862ce6093290f0c23743f0e0e1713704db863ec20a6e9370c5e8c17462ae19670879643d7a16fd061e4b386104a08b90b2c49386116a0cb505d185e8c15fa16bd061e4bd863cf60e169bb0c385c1a2e1e7b0bbd87b9c132e169717604b5862cf60b7b047d879ec2ef60cfb064b82e5c2fce3b209b30c7bc43fa61fff0ff58306c16160c8b046582aec16b627a10bae82d7440c30ded04f68be861812169d049949e863de21fc50fff87f2410520c089ed0c327412652da18600825342d460e17068b879ec2ef6167b04d382904112a0cb49d50c7ffc3dda175d043a8fa041ab52ca1858582aea69431fc505028340c13aa0cd3050d85a2c19752f218f4d87c2c1ab527218bbd82c1a764308dd1e90820ca66431e7b04cb48c867f8208dc9e90c5f4c17a60d9305c987ccc13c60c3c9890c325418792121961089f046c412e2186458792a6c4308dd041985f4c17a60de30bf18de043e652c21846e8265c172e1e7b0bbd8325c1bce3fc18be982f4c2fc62e4093e0c20cc3dce1e7b064b8f3024783083306f185ecc2c5935c19b60820ca4b8308dd0be982f4c2fc6344090e0c5a942e8a0c089760c9904106536c1870b8345c3cf6177b04cb85a5c798317d305e98378c428124c1841987b9c1bce1e7b0bbd8385c192e0b970f5185f4c17a60de3152048d0610660e17068b879ec2ef61ee704cb85a5c4881214186c987cca7c830b9305fe4b90617260c3c9b20c330c1879264185e98c90454831f730f994c90611ba17d305e98278c68830cfd061e491062fa630411420c36cc3e653041846e85f4c17a60abd1bc0c264c187927818fe987ffc1b360abb05968f6063e3a093296c0c5d94188a1f3292c0c7c54187939818f8587a6c1b99318186ce85f2243030b0b04ad4fa063e160b1a9740c288c18793681846e820cc198616c314804ca063ffe0d8d05064f206113a0c089640c5e8c17460a23046e820cc187a08c3049187cca5e0309231b80c5b0c3e6527018711830f2760308dd04c18320c18792301846e820cc2f460ba3056187b0c52030c3d061187cca42030c01046e82ea42f5238009300c33ec2fcd3a018b408302411162201864582b2a7803082504198302c1c161f329c00c30f450030a410bf3833ec11f5) (ReplayFast.packedGroup 6 0xbed04ba4a4d664aa1ef0989ac200419223dd49f1ac7d7416620a4b0f2582c2c19160d0b046d834ac6faa20350b548e0d62fba08030f7482e62406b1f5d12ca8bf56422a31949beac20042d02371505548380c4b2923d59434886527bab0a9119aa8c75416a216811b0c8aa9263ab08010f7887f4c3ffe23891f78834c418120a4b054e82c2c1aba0d0b06e585c6c15760db505f685a041c1a0c0d0499832841ae6382899aac7bc43eba1fff0b30886541862170b11c48fbc43e160c090bf587c6c153a0d5d06da8ee2264ab0d6110ca8342c2e16088b058587c2c19160a4b0f65827ac1a36095b0fed8596c1596091b0f5d824c43ea221f906044965616623fa90bcc4a6561c06179898cac380c2fb921959e78820027d2b09b905bc4ba56100216610f4c85c841a612a95840087bc43eba0d0b04658236c2d020c090bee8598412a21ee918344bc561a461f329b8ac20043eba2aa505258792c16160c8b06858236c1a5616810bee82aa4422b1f5d0bcc829f43d3136158f5d8e8c24c2b0bb106c44e8561802164d0f2a891e45eca1ec305618879478021f2304cb8365c172e17970f3d835ec2ef61f7b0b538359c16f60867069a87ad41b82088d0b508290243cb08dd04198d3943e66099705cb879ec2ef60e1706f38ba04174534e5849182e8c1c2e1e7b0bd38259c3d6a20a497b2c3004104a08dd041989e942f460e17048b8345c3cf60d7b0bbd859ec3c8e17a704b387b9c132e1f4704d387ad41a6a0dc1052085a84111a0a23049182c8c187a1f3305ac82ef46f4b16450bac49e96104a08dd04858f0047512099705cb879ec2ef616a7070b8379c1a6a291904d14ba96106617230f61882943e652aa5840087bc416620d31064882a443ea23a009c52c30042d4209a1051c48296133a170c9f92c270c129a2fc50bc18ec0413062bf91d4487b9c1bce1e7b0bbd87a1c2e8e0e17042b8351c172e3c0106d18e89618020825041982c8c12460b590f99830742c8a3fc917c485d642d820d6897e2c20944c8a25f90bd18385c122e0d170f3d835ec2ef6167b05b38239c3dce099704c387d1c14ce09a70b4b8b9147e8a3b210f2a87e942e0a0d350f8a822542eea0d69066c4fd16180208dd1ca287c54112a1715051a830f414821f4d05c987a84155939458600834d43dea17550b60829025c8b3a891b22c5c547ee1264584128242c78023a8904cb85c543cf616a71fb84911610021ef1041285ffc14c21f6106b08253c3e9e178f062787e3c1a9e088f0b4782d5c191e084f05a785d3c119e0bb70b4087ce41a16170b044587a2c16161f0b06458262c17160a4b0f65878ac3cd608eb04f58346c3f36095b04ed87f6c2e760c4b0fa582f2c15560a6b0b2d831ec15961f2b048d87aec3db609591d188e9643d5a39790604887e4149e09c304a68afe44bf2090b1e008ea24132e3f191c044afe62f063b011d448ace43dcd2df98b5387954166925f98bd18385c3cf61ee71624487e63eba1fd30bff87ffc2fda0a9106ae824c47ef216b5063a859d41a7a1743058a830cc135a1e9c9fbcc7f143eba1fd30fff832742fea0933063a859d4170a0d3d1a788362272f31ef10fe987ffc1be229b912dc82174153a0b490b4e85ad41266164d0f2a8a1e448f33689101c8a26250f31fc50fe985e0c76020ccf0f73828143cf616a50b5387acc166a0be5043a4d6e63cf61ee692dcc7ffc5a720d5c94dcc293c3d2209c304a6824c42ea21e8f05918fce41b460e17068b879ec2ef61ee704d38ec04116a0d5516d04fce6104a090b1e008ea24132e2b398b8a879543cf616a7059a4b4e63f8a1fd30fff826d43dda0bed0b27824cc18e608c51eec824c43ca217510f478593416461e5517ec8ec046d123d71101cc5a9c7fb333211e004bf6613ce0de706bd85dec1ace1fa70f5a822327bb30825061885ed43f6a174910ec8242c76b121d98fe287d74199e22490502823c42d4a08930bc285dcc61b217dd067185aa41c060cbc986cc7d742dd21fbd047c85d4c177209989dacc2094106616530bc1831b42ee2092d06c785dcc1a0a2da905e187ccc2c9a0ba30f618c66274b31fd30fff85d7416ba35511c2c85a745c2235989c2cc7bc43fa61fff060487fb413121e890499824c412e60b73046887b6415322ce89accc7bc41be20d490f48824c2633324c11724486661bea3e998bd18ba6614ce0d7b048b49a662eaa0d349d4cc20043ffe0d0b055d85a0474620c910bae8a024166128999eb88da243dce3f198f3d85a9a5e330b3106988324479913b19858582aec7461331985918f52246330de30f61821ca5a3317490462824ca4a331fc5049c85eba52330c9517404c46613e208250fa485b242ec9361994348292a4c3309f104128b0642c5a1f8905c485d92583309f1041285e2418921764940cc20cc2fa60bd312e08378c3ee60de70f998afa62ef60b9699f4c325c3d2e1e7b0fbd859ec3dce31e89cf4c2c2c2f5529e985b08313a63d30a4712b8487a61b861ebd0f2c4bba611ba1f87064b8cda43cb22ce105e9827f442012ce98fe28342c11160b0b0645823ac3d7629289fb4c7af416d12f6984e185d626ed317e3056185f4c42521ea299b4c305c1c2e0c970f5185f4c2fc60dc29cb4cf6c41a2d2969845e829d262d30e17068b879ec2ef61ee70b4b88c8274d31e2b049582c2c3e161eab0fd58d1a62d7208789234c2c2c11d538698b408a1a616160d0a9834c34c43d323fa98f258322c1a5537a9843987cca4f530abb100482c2c19220a4b1e64834c25b53099705cb879ec2ef60c9706f38ad22435308dd0be982f4c6c4217e304cb830f43cf609fd0fc38b3825953099d1ca44d2a612662ca104ad4e2a63f8a1fd305258252c1616168b055d85bac7462093305a285a9246531e2b069582c2c19160abb05758a4a6746216a49894c5dec1bcd21299d6485a5a7c530ce105204b8a63cf608e69b14c20043eba1ed50ff2820542fba168104f487df268531f87047d88f4270531fff054e85d226053172b0655895227f93)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa130bbc4b48e3de20b31069882a441a920c089891cc08c3ffd21238fe987ffc11b60adb05858322c12b61ebb12114888e16160c8b055d82d6c4847175d05ae82fb47b0130238bae8dc4416b93fc38fe287d74558617251f2185f743ffa25c30fea820d4102a29c292e1c7f4c75061ffe94e1c20043eba085506be85a0411a626c3868582c2c2e752ac3840087d744e8637431661cfd0c2fba1ffd1c61c7f54106a0855040a85a027e871fe50501820d26e8725910fff49d0e3ffe0d0b044582c2c19160a4b04ad82b2c6d212543840087d7411ca0ce51e08829ba7c871fe518c14b90e10021f5d0fff87bb42fca3aa10bae82b942d6a095b05858386a708708dd041982af41b660e129fc1c7bc43fa61fff046d82b6c16160c8b04ad82b2c3d7635838bae82d742fda0bed17d04c60e3f8a1fd30fff87fcc140608351d41c7fac18360a1b05858322c2d160abb05ad832ec2eba0b5d046982fb463c12f038627821b4199d27038fc687ffa760709390fe24ac0e2ffe1e2b05ed87a64173216a905814940e3eba0abb167e87aea62070825046e820cc4ffa09a50f828e2943fc216fb04fd879ec2ef6168f0f738265c2cae0d17056187b0c187a2ca90f9949ff61802082504198cf2446420c97054b879ec1af61e4704cb8595c3ece253d052087b041b8223c10f99837141b263cfd84ce827ca59fb0b0b0645878ac15b617dd187ec240c7db920fd9cb68385a7efb1fc50fff87fcc199d277d9fde89f2276fb0b7b15becafa47801337d8fe287ffc54fa0bf30bf982494164a08a51d1882aec16160a4b05988997415223adc953ec7ffc2eba095b1b5e88e24161609511d4c4e1f61616084a943ec2b8c1351307d855e830f240fb09c5051c4fef610021ef104ad85d6c1616168b06858232c12960b3106988324415221f5105a8830241b9e0d9f0b404daf63de2095b0bad82c2c2d1608cb04a582cc415220b8f06044e2f610021ef106088384411ae1fd705988592c3c961f0b0645837ac16360d2b1d1e829d24a7b0c010412820cc134216a11c52820e41b8a2ded06ac4e8f643ba1f5c951ec20043de208db056d87b6c16160c8b04c58292c15961e8b06988302412a2168093eec59347ee13bdd96ae82a3a57bb0b9d0691893c247bb17dd05818236c16160bda92eec30241266178518eec23142d4921dd93ae82c527dbb16a90bcc4bb76104a1f0510e88e74275bb08010f7887f4c12662ce9055d836ec2d020b0b04c58292c2d96236d06984bd763eba2fd50bcc49d76117a093d0bcc4ad7617da09b299aece9743f89235d8562827144ab92d5d8fe282014131d255d8444826e42ce20b7898aec9c841111215d84cb8d6427cbb08010fae82ca45f39265d86488293a74bb0a0506674a9763f8a1f6306c2826ca78bb1fc5049c82dba68bb1fc5049c82b3a70bb1681055487a6260bb16a90bee481761a620b5115524be7610021f5d069487a64159d2b9d85918795413463969069a4b67616460a4d04d1496761a460e2314cec7ccc633b0c3d189482e5a7d3b3e990f7a4ba76164638a49b4ec20941a460dc50f5185d94162e1f7b06534b276149a0df49a4ec59143e65249d8b858222c3e160c8b0f8d8246c156a080c9b8ec20cc19861ea306918f822663b1e7b0f73891c27a3b16a70f3d87b9c132e3c0112384a4766f120916988ec5e3c191e084f05a78233c48f1261d8b708a872743b08530f994a8761802082517f6822e41bc20b5705db85e3c191e084f05a78233c6ca12fed86378335c18ee29ec9df6c200416620e21049848fb63d4617d90bac4b7b63d861f329af6c5ffc2e9d25ed8ff4830f273db0ba905204a7b6104a166f047785bbc2d9e1faf059c891e471e2167b05bd879ec2ef60e1705cb8f004663128ed8f7885cec11760b0b06458232c3c960b31069882a4446db095106044f5b62ffe0a8f06278210c2e9d396d8f3d82b1a52db08010b40823841a160b0b06c54d9b63f8a0a050fa787d7464ea388d064882a44791a27cd149685aa44d5a23ad06988292c3c960b0b06458236c1a56383491d6c20043de21f5d0b9082544181208cb056582c2c19161e2b056d8db224d5b08010f7887f143eba1681068585c2c3d160b0b0f858262c14961e2b047585cec18961edb0698823442fba0949040185a9417321fb905be85d4a525b08010fae887341a6237cd0b408342c2e161e8b058587c2c13160d4b0f1585eac2e76162b0f6d831c4422a2c8d0bee4df366b9a1ef093e6c20043de22b8d0b408ab34439a0d311ae6cba5412a21e2b06048c736161608ca90e6c292c3c960b0b06458aa541a5629949566c20043de21f5d0fe987ffc689a3ef10698830241496164b0f2582c2c3e160c8b06e58386c1a76082b058d834ac117616b504d4833741c061f3d059e822f417321753043a82ba411421e93042e879cc2e91344d840087bc42e42095106048232c16161fcb0f15826a41c060b9895c6c7bc43f8a1fff06858222c16160c8b0525879ac11d6095b0565834c418120d4904a4835742d4a0bed0bc24f2362cc224449646c7d7419ba16a91cfa4e2363de21fc50fae87f4c3ffe24f50b3083584432a0d0b0b858222c3d160b0b0f858322c13160a4b06a5878ac2f561e6b0475827ac1a36095b0fed85cec1896162b048d87aec3db609310b5a823441be20d4904a4831c41aba16a505f6824cc2f0a2af51b7a8337473eb0e0306718266414f217530fbc82fa26deb17ff058a85d0c14e92af58fae85a6474ea1fb90bee85c4c2ea524f5840087d7416620a4b0b258792c16161f0b06458342c1c3608db058d824ec1a5608bb0b5a880d474ea17dd040182e643dd216810554882d274eb1f5d059e8a5a264eb08010fae87f4c3ffe3135149a8f8d416620a4b0b258792c16161f0b06458342c2e3608db069d820ac1636093b0695822ec406a20b504d485a0419ba0e030f9e82cf4117a0b5105cc85d4c12ea0ae9055087a4c10ba0a730486482d610021f5d0fe987ffc3d520ac10bee8200c17320b7d0ba987b8c1966) (ReplayFast.packedGroup 6 0xc9f043f8597c14fe2abb86d48a36c780122bb8600827c410663a3b0b4287a142dae17770faf87c7c1b5217590ba387d1c118e1e7b06bd85dec2cf61ee70f7d8211c104e2571062c825e44f6609a10f3885f827477223b1a558ff6c4bb5223b8600827c412220b110f8485adc11b23c01199085d1a7fb70c0104f887ac41b620b090b87879dc7802097904cb879ec2f8d25db860082374106620db0b318358c133e0d790fe38209c7d960d7b0bbd87bec108e08c7062c8be6c3cb128db84cb879ec4eb520db93ad879ec132e094f1e0049d6e48b60c009dadc23741066355b05218270c633616be9aadcf96c42b6319b0b5f8597c58b5215b98cd82b7a7cb70825046e820cc2c8609430f4f87a8c3f0a0da917354b16e4f562e1b0b274916e2df61f870ba3831643cb2220b17cdc3364134208510bf04ee6e18020825046e85ca43e5208a905178273c18b209c312b54c66e13e20833144d832143d0a16d70bbb85e7c3ebe1f1f062f836a41386175913758a5aa51370c0104128bfac603609c3170d82e041082089f0fc2836a467d60917068b835ec2ef61f4704fd8311c44163e6a970dc300413e20825046e8ffac3d620db1068482c243cee1f8506d489bac4cd5301b866f87bdc7fd73deb13f54bfae177e09c313d549fae47d634ab12558293a67d70a4d0bd148fae13860a4e9ef5c293c138626eb04c7497ae3ffe0a4b04a582c2c2d1608cb0bad880c416b926eb8600827c4104a08330fc2836a466d60d7b04a387d1c19b21759048887a1416b20e230ff487a8c5ce20c5899b5c2374108e0917062c85bf43d45256b8fc28d9ac108d296b94958d0ac3cf617469f35c5f843cb12e6b848b8d9ae46e217589335c25e42f8e1fc70413879ec1af6177b0f2387b9c132e091704638295c187a17591b8e82d624f570825046e820cc2cc60d630b5b8267c3f0a0da906bc85f1c3f8e08270f3d835ec2ef61e4704238245c118e0c590bac88fb416b134ab86d48263a4957098f0600827c4104a1f8514958b8ac12221781066c87d1c1af61efb04238245c3cb217a306a685f82525708dd0428879c47b960cd89715c300468561e7b0b7d87e1c2e8e0c590f2c8882c6b15342b8600823742cf61ee70520830f42d2a0a130bde87f9c1af60847062c826843cb13dcb8ba38231c3cf6177b0f738209c7a460c3c90e5c30745f113ecb8be387f1c3cf60d7b0b3d8211c4f661e589165c270c129a17a29665c25346997171504e18866271971f5d0fe98298c2e9920cb8b368cf227e97089106044bd2e3de20c890f4849d2e3ffe1e4b05ad89a42669709f104448274460952d4b8bf08fd441481254b84128d92c3cf61747070b8336414ca1ea29b25c27c4104a0d0704cb8222478020a450f518336448972371048b4e12e2eba3e8b05ae4c12e13e20825046e859ec1a0e0ac70f738222458620c3d04e28388c1471358b84d085f824b171f5d0fe98218c18c61f5290c5cfe8c3ffd3e8b8fff837b413da27229345c5ed42eb93a8b840089d0c1a620b310f908c42a5917288b061e4d22e14d20cd89245c2f4412320a389445c7b9c1bce1e7b0bbd8385c172e3c0106d14ec2e104a09c70613827e41bf20e050f5c4d42e14d20851066c4e42e1472290b85e88290262171f410b404842e3d12175c9f05c23741b4609a31e008360c63392a0b84e18c82e16460da29105c5e4413860cd89605c791c158e0d59061c4e02e13e208250514858a411113ff385ac823625fe708010fff85e3471853bf3841287fec180e1e7b0fbd8265c194e2cf292f9c271c184e1eb90b7c4c7ce11121f3306c982e7413e536f38bff87ffc15520c710fa187fb413653cf384368313a59e73c010bb24d3ce3cf61ffa9279c256c494628f385858236a61e71fc5050282a3a7ee7082504198265c2cae3c010f998248c133a1ec504f94b5ce3ffe173b1231822ea72e71fd30fff87bb42eba095b05ad82c2c19160abb045d8c9ce11a60cd31e39c5c4c58e7176304994d1ce78022c809239c7b9c2fce1e7b067d8d0a240e708dd04198290c2c8609a293d9c30043dc23e2895d9c59ec16f608fb0f3d85dec19f60e1705cb85f9c460131b3840087bc43f8a1f5d0fe987ffc3c5a36330f808220418220a110f188292c2c961e4b04a582c2c3e160c8b0b458236c1576093b060d822ec2eb63f430bae82d742fba1eed05f687ff41266167316894d8ce10021ef10fe287d743ffe2e63064082a041a020bf1166982d7412b60b5b0bad82c2c1916168b042585cac195608db060d822ec12963f430bee825643ffa1fd50bbe835f43cfa0d95046985c94144a0d310f6c8234259a71fc50fae87f4c3ffe22530bae8256c1ab60b5b058587c2c19160a5b046d824ec183608bb1fa185f743ffa1fd5041a835f41b2a17e5046982d4c3d3a0c05061987b8a44a71fc50fae87f4c3ffe1eed05f68f04c3fca17b5174987ff42fba08db066d82b6c16161f0b06458292c18961ebb0598878c412661e39064e823425d271f5d1b0987f54612617dd046d8336c16161f0b052585fac3c621ff50b2a4c24e3f8a1f5d06be836546a26164b0f2587c2c1916093b045d8b44e594608d29a89c7f1416621e310b92878e411a608d11c3e85cea6c271fc5060d8970c191617250f2582cc278271fc50fae87f4c3ffe20e3041a8970c3fd6081b060d8286c2e4a0a250ffc82814180a0b0b0f858322c2d16084b051585cac19560abb049d8792c197609330698832742ce6097304ac8234416a61ed90f71833741bd120e38fae87f4c3ffe1ffd050185f7411b60cdb056d82c2c3e160c8b0ff585fac3d760dd50499832742ca92e63840087d743ffe3f831bd18239419ca0dd50ff58306c48c70b0b064582d6c2eba0b5d1fd1c5fb417da27229bd1c7f143eba1fff04478928c2eba0b5d0f7685fb417da2723058587fac3c76173b1fa185f743ffa08350fea820541afa29c31651c2d4c69470c050f714928e10021f5d04ad82d6c16160c8b06858306c598527238f7887f4c3ffe08cb055d8be827a47))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f47046c8214418a20a410444835541ba2088c9b77c300411ba3f8f0bc88214418a2304f1bd7827941bca163f04208b1bc6ede16a713838269a6edf1735069a8b9bc3cf609971e0088b2c122e0d1706bd85dec3f8e0a6704fd8e9ba7cdf0da90bbc4b9be2df617c706338e9be17c20af506d4820b4185a17789637c209412ca0b0511658345c2ef609fb04d38bebe17c217349bd7c300413e20825046e820cc705e1e6504b282694160a22cb070b8245c1a2e1e7b06bd85dec2cf60d07064387b9c102e09970ff38315c13f609a710e58f41c565e1e6304b185c3c14822cd704444acbe180208dd041987ccc187a312f0fc082f84525f09550b9a4c4be180209f105208222418020833061187d542e6a1ea10b50826842f9208f305fe4e0be119e0c0104f8820cc6c9e0e17048b82c5c3cf60d7b0fbd859ec1a0e0b870f238259c3dce081704cb87d1c3f8e0c570b438329c780221cb0f998933c14820889182b8fe1a499f0c0104f8823743ffe1f9d0f58836c43f02090904bc859a41b520c3d0611878a4104a08330bb28da7419e61ec5058c8255417f9364f91658268c7802099705cb85e5c3cf6177b0fbd85d1c1bce0b4710834c13e1bbe0cff15c34fe3e13e2082504198d63c11da1ff706ef833fc69960965106b4d63e180209f1187b8bbdc3d620db10b87836043f023a0f12478aa3e2e8e1f471147c79ec1af60997048b88c1a491f0cd90b348ec3c3cf617c7070b82de413460c131a834ec3e11ba1e470f738265c414e0c3d1e008268c59962471048b835ec12aa1fc7069a820b416f13a0f8412823743cca0965058288b2c1c2e0917068b85c5c3cf60d7b0bbd833ec3c8e1ee70fa3827ec134e0a07046c8336416b21669061e825542e6a0be10f6885cc25def0c01041289edc56ee096511658385c122e1e7b06bd859ec3e8e348b05204c3de180208dd06f2858fc54f63e9d1fec8319a56ef0c011f3b8336414d20a410b3d82dec3cf6177b070b8351c5fcd3e77860082374106617470fa38231c3cf60d7b0bbd859ec132e091704138290445961e7105348f0042cc6177893dbc300410823b371e5b88a1c4596091711b8820941c2e1e7b0b3d8341c3c8e09670f738265c2cae3c011f0b82e94772d3cb7841282594134a22cb15d98385c122e1e7b06bd8791c3dce1f47112b4ecde104a08dd04198598c1ac6243704b28269445960e17048b8345c3cf60d7b0bbd8791c158e1f4704d3888de11b20d5505ac8ba742e69243794eb8975c3cf61e471eeb82de45fce1f470663835ec19f61ea70f3388b5a7baf082717f385dec118d25d78be38ab5c16f129d7848b8345c1af6177b0fe38299c134e22d705bc4ab5e2d4e0c67116bce25c185a0df4966bc29b42eaa0cf11c4b82ab45c5216a6906bc2094570e209705b282e9445962bb3070b8245c1a2e1e7b06bd85dec1a0e1e4704b387b9c132e16570fa38269c7f2e0c9f1e2b8895e414e26069e2bc300413e20851062882904111230578464833246f2d3f978b8a8f25c772d379790838355415193b978600827c411ba0833046c8336459960b59060e828743e660889059185e7411920a8d10fd83554187a1e6905204f25e180208510520829b4712f0c011c04836841a69209786008e79c193e1715150b88b2c57660e17068b879ec2ef6099704d38f85c10a20a41053689a627c2f083316658f5ec183a1f329d0bce7444ae12a179e008265c172e1e7b0bbd85d1c2d4e0e1705bd8379c13460a6d1bf34bf9e58f608d89bf3c300411ba3809069a8368415fa0a41061e821443cd20cd89cf3cfc9c76ce1715114383004106622cb15d98385c122e0d170f3d835ec2ef60997062b8269c43963809069a87ccc1b423d7b04288290276cf0c01041288a1c45962bb3070b8245c1a2e0b170f3d835ec2ef61f7b06838791c138e0b67047387b9c132e0907044387d1c3f8e16e7062b8269c194e1f4d0bb288e9c6c8e20c7044a87b04196923a784f88e69c11123cc705388b31a734f0c0104f88209411ba083305e28c464179209c50f9982d6410e608d90bac836f410a20c3d052087d54195920a79b93823727e4f3f8711438cc9a6e4f08d9066c82d642cd227009993c300413e20825046e88b2c57660e17048b8345c162e1e7b06bd85dec3ef60afb06838791c138e096705b38239c3dce099704838221c3e8e1fc7053385b9c18ae09a7065387d342eca2f47061a878d43e2a0895061e82904418e2cc71e63822241792311904e485ab413fa0c609e63c314414912cc78419825c418a20cd91ebd879e46f5120c79c23825c46c8d2f479e58830042c6a3d471c238d91c3d8209709ea3c300413e22c9d0428831441482088910838374417920a8c9b23c27c4104a08330fff87e74708e0889068e85b1417663e949c23c20cc18a2091d1ebd87cca7f0f09f10412820cc450e3cfb11654ae1e13e20833047682bb410fe169f0b8a8e61e15ea0c6705338799c3cf60d7b067d8791c3dce091706638dc1a450f3c0104cb82e5c2f2e1e7b0bbd87dec2e8e0e1706f382d1c6e0f210704d149c1e3cf6177b04cb8345c460f3c0111654f41e2cd20a130bde4d41e11ba083304918288c533931079e7987ffa420f08dd051182c8c55f536078fd082a324c0f0c01046c83364480e0b5905348a42a580f08d9122585e8a480f0c01046e87a8c1c2e09170f3d835ec2cf61e47056387b9c3e8e08d9066c82d642cd20a69051c830f412320a4090fdc27c411ba08c9066482a343dfa09f2957dc2d64187a16690bac4f3ee1c2e0917058b879ec1af61f7b06838265c18ae0ca710e585d943e660bc51ebd8314411113d7b9b4e885ec1af609470fa38ffca52f708bb06694c5ee2ec2168090bdc209410661f27048b85d942de61ea2953dc300411ba1ee506f287bd258f72d9d05ac4d1ee100e08b0923dca1ec1879387b84268950a50f70a4d05118268a40f70d4d0bc8827d25f7737430fea8ea2c10693bbb84128ee6c76b60a6505a78293c13863ebb0bcf8377c2c7e2abb044f4faee4576) (ReplayFast.packedGroup 6 0xdb3152054c4611ba7e110f3d8265cf22216970f4b85dec3ef60d1706d389382f22317d305e98bb04a222396905d15444611ba0cb52308822d2fc2308dd0b538325c196a08b50be982f4c8c2309bd0f7e830f2b423080105cc85e6415d20aa90b405884617464de10bd15f0462cf608fb0f3d833ec2fce21e0aa08dc78417462819064b879ec3dce099716405c0462d021f5d04c78363c151e0ae905cc8ac0c3f7a09590b4787b6413862b9d0f475af86c7c24be18fff8293c3f1a3e70b1f0c7ffc149e1f8d1d6e8997416614de18f6182b0c6a0d55e18b618330c6a0d45e18600823743f5208691418527863ed21ed8b8f0c8d045c92376114455078610fa17dcbf70c2374132e0b970f3d85dec1c2e0de71b2085e8af5c31f5d0fe9878ac16560b0b0b458236c15760cbb04998334c11a60b63064985f72c9c30d230fec5138646521fc4bc70c5f7412660adb064587aeae1c31f5d04ad9380416b540e18f7887f143fa61fff05a4823146952095cb3b0c20043eba1fd30fff98084e4c20bdd04318298c116e090f056e87b744b1669010b9d87cec1176179905cc82c2c3e160c8b06858232c2f16082b0f4d8792c15d60b5b3b20979041bda1eed0b4087a442e421630b930c20043de21fc50fae87f4c3ffe49a10540832c4156216b1070091a842e761f3b065d82c2c3e16168b046d82aec10f6082b0fd5837ac3d360b2b050d85e64173266a10be682f34117a09ed0f7685f7413520933068a85df416fa097d063c87f54184a0c5d0bb95268610021ef12d508304414220a012350822ec19166200bb50c34542f7217ccb350c238c50f946a186698238cc9815aa18fae9d704d9420b0b0f1585cec173208d305be97102d9431fd306858232c113608db055d9f884e1420cd338108b1cae14308010fae87ffc3e7608bb065d87c2c1916168b0bc587a6c3c960b5b0595825742f320b99229085a043dd2172123c085f7411c608bd0fe68bd2c2c614521840087f4c3ffe08c10560837343f9a174d0bb18f602fc4308010f7887f143eba1fd30fff837b413da0c09049982314e0421f3b045d832ec3e160c8b0b45825ac15d60b2b0b5285e64173217850b549a08615526e010bee5c08611a617132e20580863f8a1fd30fff82abc7cba1e2b0495834ac16560b0b0f858322c2d160abb04b582bac16b60cbb04698334c2ec60ae322a05d70610021ef10fe287d743fa61fff047285b94107e09010b6e993042e761f3b045d832ec16161f0b064585a2c11960abb041587a6c15d60b2b0bcc826a415c617cd04e682a242f7209ed2bc0593063f8a1fd30fff8234c19a6176305719ad04135217990f15824ac1a560b0b0f858322c1576096b057582d6c8a816b418fe287f4c3ffe1fcb0415830ac16161f0b064582aec19d60d5b06b59150612661e732ca0c59cc2d4a494184ae837b42f095141845e87aa42faa0aa10b4057906100208c1056085f32ec8308010f7887f143ffe095d05e682734198209a90bd885ee418120b490b52571063de21fc50fae87f4c3ffe0cd32b408238c2ec60ae306f685f7411b60adb05858322c3cd608eb056587aec4bb9578186048c774126547818f7887d743ffe1eed2b4085cec3e760cbb16b982c2c3e16168b04c68386c11b60b4b058d87a6c165616b50bee85e642d5208e3045e82cf43d521fcd0f3a8322410e156818fae87f4c3ffe08d306698238c2ec617dd046d82b6c16160c8b04ad87aec63c2095cba40c7f4c3c560b2b058585a2c15760cbb049985c4c11a5508186c883344148140818fff821345f755f0186838bd84160e17070bbd833ec1bce1f97368056c063f2e32b0b580c79ec132e2e50b980c7ffc3dda178d0bae50c063ffe084d13a1574062ea20c08b680cec0465614d018b3d823ec3cf60cfb070b85f9c760217a2b480c7d743c560b2b058585a2c11b60cbb12c585f72dc031ee90b405380616160c8b046d834ac117617dd05cc82df411a54a0194798256ae4031f5d0bff88f72c4031e4b0b1850806591608dcbe00c7ffc2dbe0bdf041f8e1ec3c7d54018b4089b0c19a544018f7887f1411960cab060485d14a003175106ec580063fa60abb043d85dcc126537ff8b67831dc71e13bff99ae8c3cc3ddd33ff8591830e247ff0c010412823743e721f85137f85ca411520d2f0f97826bc551e1758937fc27c41066321f158f8e3fc11da0aed06ef833fc730d38ff860082374507e2bbf04f28379419ee163f05c08c3dc7c7e179106288b1bc70fe1e7b04cb8f00445960917068b835ec2ef60907053385b9c13f609a7114f85cd417c209711f374e1fe104a1fff0fce8319c15ce0e17057a88b2c1c160d1c95dfc300413e2363f0f58836c42e1e0d8105048f8fc6d7e3a0f0bc88795458dd36bf841282de412f2166906d48c2fc3cf60e170f8b88b2c12160e0b07094c2fe11ba1ee704cb830f4780222cb12388245c1a2e0d7b0bbd8299c2dce09fb178f837d412aa179117d74f8fe2f8e228f0fe34d8fe547e22cb046788a1a547f0c01070b8245c3cf60d7b0b3d87d1c6a160a40941fc3004104a1f81042087a0461be1e6504b28269445960e17048b8345c3cf60d7b0bbd8341c190e1e47056387d1c134e2adf0628888da55bf09f10444830041aaa17350f5085a84630138df8fe2824e45eb930df84128b57c45960b6504678f004132e1e7b0b53835547e4e0d3496afc27c411ba0833070b8245c1a2e0b170f3d835ec2ef61f7b0b3d8341c3c8e09c704b387b9c132e09070fa387f1c14ce16e704d38329c5b3e166306b182de412e20c510424837d25b3f0c0104128f004513e0ba506aa85cd42d4209f110838901c151a0c51066482222453f08330fff87e743dea0af506288ec7a513f08250bb28831c1aaa3d46978fc20cc3ffe1f9d1d8fc2ecc1a392b1f846e820cc3ffe1f9d0f218250c16660d3310398245c1af61f47053385b9c11b20af5062883472643f0c0104f882374106608cd1b77820f42c861e4304a182ccc141e2073070b8245c3cf60d7b0b3d8341c12ce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa41044482ea4f6915229860082094174a0c65046c8336416b20ba9161882c8c721544298f3d835ec122e6bc8b414c280ca39148298f738379c2fce1e7b0bbd833ec3ff60b07047d9d722ef930b970fcb85dec19f60b7b0b839d722d7931ee704cb8f004ab9153c9870b85c5c3cf60cfb0b3d8341c140e75c993d99ef42ab9308dd06d185e8c11fa59c986c1830f2d3931ed119ff52726104a75490419547263eba1fd306698234c19c61f63044982a4cf1c156c9867485f72cd930b7d0bee51b2613e61f32bd64cc73412b55ac98f7887f4cf9921ffeb964c7bc411960dcb0ba483022f9931f1d044e8d442d9930d073a24879ec11067ad0b264c20041a160cab0b40823a413b148c984f8820941c2e09170f3d835ec1a0e1e470fa38222416b20a45046c51d26188a21cabda4c291419b15b498fae9f524c69217dd3bc4826a2c693080128a087d72fa930801128182aa4dc014d49b2a487a62ea930a0b040587ccaca930ca9066c515263de21fff0f24825241692438904ae5452611ba0833066185b0c53395e498f7887f1411b60adb05858322c11d60acb10e05692613e208330fff87e7418921fb3068e5092610660c8704cb85f242f3a1f32ba24c341c160e1e7b0bbd8385c1bce7388b424c23742cf608fb0f3d833ec1c2e17e7061e87a0c198617a2bbc4c20043eba0b2b050d82e642f32177d056085f52e71308dd262887a0c187943898f7887f143fa61fff062e837b413da2d1906045162674e21fc4bcc4c7bc43f8a1fd30499820743ce609890b52506263de21fc50fe987ffc3c56092b069582cac16161f0b064585a2c15760c5b057582d6c19760cd3046982d8c126616730f39825742d4a0989040e562263de21fc50fe987ffc3c560d2b05959a40416160c8b0b459d20414b60aeb065d830cc19a67ae12584c5acc156616a504ae90c2616921e9cbe84c36dcd2115d098fff9cc043dda17e51cc08356aca131fff05258256c4d160b30b484c20043eba46090472833942dbe0bdf041f9b8261baa1feb058582aec74623742a304c223cf4131f4f210456826e6022f213af887ffae4130801050a82d042f99420986a79dfc2f8131fff06858222c16160c8b04ad990263d76175d3e7882d72b013175d05ae87bc43fa61fff0f8e8227442a17ff184e185e8c5d32207aa7f8c5df42fb977f1840097dc49be255b138788256c16b6175b05858322c2d160d0b060d8252c85621680a6f8d27c4100175f18bf290cc2abe3082532f8c7ce4143d45f18f7882cc41a6208912818527c6ff621681044590bc4860141f18fae8256c16b60b0b06458342c183666f197f9820d43fca17dcad78c7bc43fa61fff1d188d60aa5e30adb1fc190bc619163614be78c7bc43fa620610fff533c63ffe3a31227885d72c9e30e15041a513c63ffe3a311aa882d72d1e317dd070a85a02e1e31ef10fe987ffc16da176d0f2e57dc63ffe63712ad894cc411b60adb05858322c12b60acb0f5d8e8c4a6e3274b0bae58dc610021ef10fe987ffcc2e20b6d0bb68797416b6175b064585a2c1836094b041a87d0416616171840087f143eba5c710452902046e860a4b0f259f4c43faa0b0b064583854158208db069585f742efa0d98ae38c2004c8e27d310fa082b044b296471840087f14166240810ba082494164a44e10bcc581c614963b1912f55fec6f76272b105858236c157651b0abd8c7ffc152217ed0b3a5eec63de21fff29988236c15b62a3d05858322c1496095b0f5d82cc47462210aaad8c7bc43fa61fff05b685db42cfe1e5d250094cc2a36308010fae8e8c4810237430f259f4c43faa0c8b0550821541a5617dd045e8366295630ad905ac5cac610020a4b0ff590ac61a621f210fea572c63cda60b104cb9fb843cf60b931788512c63f8a1fff0ff991cc42d4a2469046d542c6663a16a6b058c79b4a7223b2110949b402de6308fb13009e742ee63084d0fff55cc6104a1f3906f751cc65d921f5cbd98c59b46b8233c911909ac04192d5331bc9887d72c6630b591fe450cc63dda09ccbe98c7d7414961e4b05858322c11b60c1b041a9e4c612060c030bee5a4c618020825046e820cc5766331905208385c122e1e7b06bd85e9c12ce1ee704cb87d1c3d6a088d064682554187a0ac30f348952c19b2179d1a4e5d0c6be025dd10ffd8281c3cf60cfb0f738265c2e2e32b0a818c7d4418116031847485a0280635fd110f05ff463cda0cceafe8c79ec42b96fd1870b8345c3cf6177b0f738311cd7a17bd1860092f4413e16bd19ce899b4297a3380b045887cc415a216d1188882902bba30c0104f88e02c5e6208b10f9894204111179d18b3d82dec3cf6177b070b82e5c656161d1be08887843cf6099719588345c2ef60c473368cb3848bc21e58bd68c385c98a15ad1860087c5418d260910b9a54b46104a7b9104d28355c1b6e0b8f0412913441b5e1f052348513462f1e0d4f04128333c1a0a1f050b828363c3e9e44e116748e8c4157616bb04dd82c2c3e16168b0555822ac16ae0bb705478263cb42209590b479de4457661e8f3f488300411ba22cb070b8345ca8a21e7b0bbd82b1c3dce09a72328829041b4238a5069a8388c4b0146518400830042c820dc138085294611ba0833066185b0c187a0d130f998264c2da54c5185d1957842f4554518600823741c2e0d170f3d85dec2cf61ee704d3832d4116a1f15044a830f43eaa0a40bbc8c7d743ed249e10fde8ac0af7234b91066756e4617462f010bd152e462f1e599129c8d7c44106563919fa585a0287232341066185b0c6a0e0ba2a6c8c2094459609c30fc28245c46e208d8acc8d7a44192e16970f3d85dec132e0d171ac85fa4671526be0af48c5f4c17a66a91070b879ec132e3b20a348c2cbc155e44e11f2e5aa46892208dca548c23742cf608fb2680879ec19f60e17064b85f9c174617d32c4882f4a89230ba30bd19624619fa307cb448c300459c21e590fd49824610c20a40a048c20cca6225f118f738379c3cf6177b070b8325c172e0ba30bd185f4c17a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c85a78287ae4131e44853c428363a890b1f933bf45e2163de21fc504a287da4cbf274f90f1582614161608cb2e808c0a29e0b09f10412820cc3fc609d306c987e4c3e6609b938f483114c3d20d790bb282e243ce2380b0b288ff2412d165058fe28ef742ff21fe3346c8363a920b0c0104f882094106654050ff190de413a60c6506c987e4c3e6609b930f4835e417121e710654822241482179912ca8592414421e2b058595f62a80b1fc5041287f4c10661fff04c785a3ce1f20ba5063290be41b1e65f90f15834ac16160c8b055d82d6c74624df9227083614130a09331391831cc1aba1f330b7688c629bf31fc505a283514c3f165f98fae96844173230fd0f4585ba4131651f98f6d85f72c3f31ef10fff878ac1a560b0b06458232c14b61e4b05ad830241a620b310f4495f641aba0b510f4e50be610661f9304e98378c99f373e90f995d3e610022ce9227085e6417320aa930185a3e6c9c21f32a47cdcee4fcf170f984f882094106647790f5283714138a1f3304448378c3d863408a3bcc27c4104a08330bb2829142c8a088915ee87cca86f30825041987f8ccaf217652cbc831145e29657984f8820943d4a235cacbcc27c4104a08330bb282114188a31f2a0bcc986411117e7986008209411ba083305fa96f642c9e088f0fc78293c62d223213d988325c3cf617fb0bd38259c102e09970b2b87ad4c6721ea30b4787b0c6ed21f33061e8364c133a73e9046a85a34178a0dc505fe82e843fa167b98fc182fd4b3b25bd916b094ee4e77333c90b2754ee62c9e08010f7887f143fa617ff18b488c84192e088f0fc78293c3cf60ac704cb98ce43d460d43246c8c40c3d1e1e393a4c8292c2c960b0b0f858342c1196172b06558386c11b60a3b055d82c6c2d6a44392bd8830242e8a7f390648825646052168122008228413d21fc304b99cb22fe7308010fae87f4c3ffe0a750b3a820543fca0bed0b4085f74126609e90be182f62c6731fc50fae823743fa6083305e18248c16460a230f9987a3c187a08b30f1c9d264147a0a4b0b258792c16161f0b06458342c11960cab070d8236c1bb60abb058d8306c2d6a17dd049987d1488720bd9053e85df416fa362905ea510e63de21fff1e6485d44102a0c91060485fb418e940398600823742cb21e590ff485fa46c6157d9840087bc41a1608cb31c856f66149a75990b2752f6613860c0104f882934d9924c5124ec9cea4de620c510428822245f626768bcecc2b1c4ff959d98f269bba2d3b309c324ecc2934e7520c5104289c1a283b356d90f185fb663fa61fff0bae82d7413da3da0ab6cc7f143eba0a4b0b258792cfa620b0b0f858322c182a08db0415834ac183617dd299887f542efa0b9906cc82014135168d98fc98274a91b30c01046e820cceab25d990f3d87b9c43520a970f4b835ec3ef609870fb38285c148e1e59336887af41b860b6906f185ecc3f820c210b165d5661802083319f487b0c17a621a90f738279c1bce1e7b06bd85dec3f0e2ee906b387e9c172e1659043082e843d6a1f33047985a3294b30c01046e976643cf61ee71af8886a4152e1e9706bd87dec3ece0a170523879646c221ebd05208370c3f820a9511e05fe66180224c11af88b92443521ea3054b87a5cb3320d7b0fbd832542fc61fe7052385ef46c222630aeccc325cab320de30be95d666129e7998aaccc23743f0e0c1710f45e6662f1e5410acccc23744b820c3d0f4b85bf43ef60a470b2c5fa661b56086b1a345ba6610021f5d29988c3f42f32682105cc5ea66109a77f0ad4cd4a642eb6168b04a59d262a5331fff2e4c87e344f525af0ae4cc232c16160a4b3a4cc9c0c5e3154998bad96bc2c9330adb045d93c62f1330d07058385c1c3cf6177b067d8385c1bce1f971a3957c6616f62b7d142853c668e620cd2bb8cc2dec56fa2bb2b38cc29b448f1471984b08c5eaf6331f5d0fe98236c15765ae8b98cc7f4c3ffe0d0b044582c2c191608eb042d8256c2e761ebb06698234c16c608e304999e6242ce6095cb08cc20043eba1fd3393092064e1c258890bcc82e6419d208e90bee8236c3db60b0b04c587b2c3c76173b0f458334c2d020aa9046085d043dc616b3055983624bc914819840087d748312179905cc87cf43d5208e92a0053fa6a6e21ffebbf4c30042df21ef90bd085c62f7d308890bd085f22d7d31ef106a487a72e7d309231e7e54fa6b7220832b1f4c7d743fa608cb056585b2c16160c8b04c585cec15b60dbb04698334c93d31f633d745c7a6104a16c323a4587a6104a0c4505f182de2bdd3776930e85bba6905253c93bb48d1cc132e34f33be45eba619c65ae9849985c4c2fb94ae98fae8280c3ffa17dcb174c2c8c3da22c0abe74c308416d15ce98633910a414cd4ce9860087e44123a0a4904108b272f1d30c930469563a613e208330f7982f242f8950e9847d8a14419f617e73bb457da618020ba10b5082962eed308dd054196722ced30c0104f88209411ba0833070b8245c162e1e7b06bd87dec2cf60afb06838791c12ce1ee704cb87d1c194e0a41044482d647802766905118248c187a1f330bd48de92ecd30c010412820ccc4d20c650f52859143e6642490bce8d81ac4d309f10412823742eb217a91618830f419aa0a8d05e4833243d921765042c83182e0d30c0104f88209416466ba9070b879ec2cf60d0705638290411120dd10bf4881f2d75309a305418f82ae75359a935e4957241b4617a30f3d8379c16460d830ba385dec6a0e0d473198566a618020825046e820cc1c2e09170f3d835ec2cf60d070f2382b1c12ce1ee704cb8595c110e1f4705538299c18ae522920949f4a416467729066c82ea42f522c310520830f466960a390541826941b8a38470f99837d410e63cc7051687a52ee5309f10412820cc3d4a0a450b22822243e6642490bce827cc115a0a8cbe94c300411ba083305ac923247f921f590f9982ea42f5209230bce82904187a0cd50546504a61802562905ac923243eb20dd11cf6558a6180209f1041282f442fa2) (ReplayFast.packedGroup 6 0xb57305a592d6176e0b570fa795b54151e77f106275c2d62e764745045d582d6be6a0d4f05db970d2be6b1f4f06a7931441c2e09170f3d835ec158e1f470400914d477fe0ccf0547958d48e6238df069882cc4173217410b9085a028a6b5cb1041282fe4134a1fa5068285c141b1e098f0547958d41a620b310f889e8d2ac6b40d50b27918d614da3644bd1ac79449a8a1e8f0591828e45816176904e193522f86b473133b0570d63e9e178f0b269f754a1626f311ce8931441c2e54510f3d82bec3dce081737ea9035414da164eb7eac300411ba0d310f28879542e6a08950f8a82904187a0a1906308288c3e5a0bfcbeeac2004149e168f20e28bc641a620b310f47879443e220c91059185a0414426930b0ead03541a621e513c6a9c35418be2f190b8f55b561a9e6755316a9d654e5aa52d5354a822fae5ab6a95061754b5689aa0c4eb16ac5e3c129e5754be6ac5e8c5d3209f4b66ac59ecd0921e7b05118385c174544d5a78a9d252f1ab0b310f8882fbc13862c06b86ac2c8c187220fd05d1503563ffe0a4b04a582c2c2d16175b1c2555d56f6aa4754b3aac20fca6a947558fa790d52f6ab1f5d39aa82f74afca08beb9aad8d54a6ab7c65046f58d56afca0c4ea1aac223cdaaa5394aeaad2954b2a96d55b62a85934a1d239d13caa92954149d79558ff796556a1624c51070b8245c1a2e6fd10f3d835ec2ef61ee704c38311c59c21e59232ad6b4462620b69044a85cd294ab22cb070b8345c3cf6177b0f738311c742d6c55840087bc4838a3e71178c834c416620c910b408288412a20c093c9282c741802164d28748e744148227710f73879ec3f0e0e170f2c8cc64175209eea9cad0e54cb2a0c4ea1cac313cd52a0ccf36cac293c9b2b4bd90b475d656104a1f0506675965610021ef113be94654838a0d311f3897052a32b08010fae85a0419220815059883754106a0a4b3d62831f416160beb0b2a5aa563f8a1fff0ff990c046e864965044793c54e92a6715048f5d2563ffe4ae932b290204106a72b10f258252c16160c8b0b45834ec1176175b248a82d729e2b1f5d0f6e833749dc967158fae87f4c3ffe4e153e0a85ff48102083505258792c12960b0b064585a2c1a7608bb0bad82d74922a0863063182d4a922b1fc50fae87f4c2fba53a50b9e82d4ceaca0cd2a70ac20943eba0bf9048282c141b1e098f0fa792ba42fba682920408b88411757c158fa79e052b82b1f2104a883754181231cd3284590563f561f0b0f9d5e0563f8a1f5d1fe192ba42fba4081041a932942e7a1e4b1ddd8322c180a297aabf2c209411ba0df305328259412163c0121808dd0c132e0b970f3d85dec1c2e0de73bb492594a3ca0ccf0fa791714138628db0bd4891eaa3cb1f5d2c7287b7413ba0cdd058f93b963f8a1f5d0fe987ffc3ffa40810fea932942c961e4b04a5835f43e160c8b0b45824ec1176175b05a98234c2eba0ab31a515639610021fc50fae87f4c3ffe091f058f95594160217dd257490204106a72b129d28792c1296173d05858322c2d160d3b045d85d6c16a60cd305ae9d5962ce62970aab2c7b3ccacb08010fae85a042fba4ae932785259611b60adb05858322c12b60acb27f4579962ffe16392b32957c43dfd566584129619411721f39313287f4c3c66162f0b6f9ce92c4cb57313a329f19610021f5d047283394dc117465bc3291824159d64658f1591d141a557865bbf885ebab0cb08250bff822bc1abe1fdf3bf8833bc2e720e1eafd2c79648bc21658a7d2c7d74a5e217e51721837542c7a7224add2c232c15764cf0a5d2c3534bba173a5bbf882dbaa74b08010fae9fa94a34a08350fea8322c2f2a1f95044582b6cd1e179a58fff85d7416ba09ed06f696b22a34b0acb05ad87aecad897ea58ff58306c16160c8b046582aec16b656c4a352c7ffc2eba0b5d064e90c92954b08db056d82c2c1916095b0f5d9fb62b94b088b11009f022994b08013452820d411b60a1505859cac42d0168a5840087d74106a1fd5050a830542d0208550bee5bc9611ba166d18b48832c75222321061e8325c67d20e230f3d9e7643d456325860c830f2864b0a9d1db85f49610661ee706f3879ec2ef60e1705cb8dc042f4579258fff8232c2d960b0b04c58256c1b763a3105ae5f89613e20dc9056485ab29c4b1f8714388311aac4b09393e8459896192e16973d12c79ec2ef60997068b94fa2e44b0c7d0bee548963c560d2b05858322c11960abb05ad96bc2e84b1fd30fff824cc193a6000bc12cbfcc2fb95825867187d8cf6314825864e85dcae04b080106a787d3c111e1f8f06278293c53d21e610b4099f161a16088b05858322c12b60acb0f5d96bc2a78b0df70b17859fc2efe0aff387882cfc49e61ebeaae2cbc0c3ffd65c596a5830028b8b31b305275e71612da2edd10e890244129a4a593fcc587162cda5bd8a0e2c292c12960b0b0b458232c15765498ab62d60243ffd66c5853091b164ae217eebd62c7ffc1496094b058585a2c11960abb0bad96022f98b20cb119085a3c67d20a6132a28313ac98b1fff0bd68313af18b0b610f3085a02d18b1691130a52316168616e304d95431616623e7106488eb72fe8b1f5d23988bd74c93208d305cc99d163e7a66c8a3a2c2c2c191608cb35a2c2d6c9fd14b4599e488c82e68b1fff0fc6931441a7d4345b4a287f12fa8b0c0104e085b0419b14d45840087da41aa2385cb2a2c7ffc2f5a0dad05ab97912d28b0a4b04a582c2c2d160abb0b758a4a2fc8b3391046e579163c9e6e45846e99ee491f217fd0f418220c187a1ee704f38379c17ce17e70f3d835ec2ef61f7b067d837ec3d0e17470be385c9c192e08570bc38289c164e1e5705838351c172e0bc7047d8593c111e1f8f05478ec0cca0a490505ac87a3cd90a1e453f428363c3ed20b990f159138416161eab063594614131e0ab90ff1823e4162609d2a8c2c7f141b0a098533425fa16104a08330f6287e4c3e660de304e959a163de21fd306c7997e43c560b0b046582aec181209330b24831cc2f89))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164526b65a276104a596d0b4787ce47e49609db85a991947f0679cd17ae5bc7613e20825046e834143f260ac5208e8325c152e16970f3d835ec2ef60d0704e38309c3dce099712f987d9c114e1eb924e4838643df20c3d057885f8c192a4178a08ec237442420dd324e485f8c1b2e0b9706bd85dec144e0dc706f387ae4187a0e190b7c5887610021ef1055d87aec1b760b0b06458262c1496088b0b65834c47ce20b31381683022a03b0b0b044d5807613863a2521005ffb659a25dd0aff6cb9ac2f456fed846e832d4116a1f1516f859fb63d5a3a14a3f6c3004805a09f0adf6c20cc158e0997347c5cfb610021ef10fe28204418220a11070882804b1da1e31046b8592c3c9609390f858322c717a0deb058d834ac1a863a3d063a85bb4104a164d24b687954ca9a75990bd1832543f4a091710f2835ec1bc62788ae76c20043de21fff1691830241aba09511c348256ab1db08250f828bb74f38a33e925a2583b62c9a778ca076d078419a57f6d8fae8236ce44a089b05a689e02aedb1fff0fc699f128edb1f5d0fe987c4c1926093305b185f72a6db0c010b26879545d4a288b0591995b29adb08330f998d41c4149656d85ac91eb28adb1f5d24f487f4ab2db1fc5049c985b292db16a71adc8dec2a2db3d1d069a585b6976a70b532329259419167bb4a736c23742d060b83061e599b63fa61fff0bae8a78416b96a6d84c1949b294db09830551949b611460ca3064190802f8db3c0104cb82e5c3cf6177b0fc38379ccda1446d8585828aaf0db0801127a82a4419222b8d0b4089f34547a28ed25da94894dce94fadb3d68865464ea67c4b3d6cc9d44ef947ad846c85d6417820d68b5d6c2d3c104a0a4f05db8333c16ae090b372282fe4134a1fa5351683414f65a0d8f3156912b42ffa5331046d87b6c1616098b052587a2c149a4c510598834c41c2e09170f88879ec1af60ac70fa39e8d2c55b44ad32fc50ab61a0e0b070b83879ec2ef60cfb070b8379cb60144ad8fe287ffc3c56092b0695937e416161f0b06459138418b60b5b04c283614103a272306ae51cb6f5321ffebd96c20043f8a1f5d0fff82494164a3a3122708b3a415761ebb04dd82c2c1916168b0fe587fac15b66e99299885e6417325b49052e9d8b415821ea927f882f52ec5b08010fae85a0413520aa1045e82f52d45b08250b828263ae45b08010f7887f143c560d2b26fc82c2c191644e106858232c3c960985060482cc41a62702d84a8832442d01602d86488a8f2805b1f110628821442c620889052085924144208d0a3e6c7ffc3f5a6760ade6c265c172e1e7b0bbd8385c1bce7e4531085f7363eba179905cc85aa4ad9175cd8f6298532ab9b0b230b368dda4de4979cdac6682e62b39b09c3103d5a7362ffa42cd11685c73654ba458904ba82d0410e17ecd8ff58306c16160c8b05ad9f532ad9b08db056d82c2c1916095b056587aec99e172cd9b3097294954a68a4a166c7d743ffe52f133e2907c42eba0b5d10c582c2c3fd666f0ac66c7d7419a6674504695c3363eba09150f1e82732819b39732b405fd366cc24fa534525bd363eba17e506ea826541b2a38cb0bee878f4b4116b4d850c8b382969b49651ba189d0c89a9634d8b618a4742d457d4d8fff83634b7496d4daeba9c6329a9b0825065c91532aa9b3d1d32a6c29b47ee1454da72682092f29b1fff0fc6907141a61494d8fff82134f8c9514d8bb196b22c29b092304ce8314c13e55e4d85298346417f94e4dae2685e9414ca096505b28f00477e60b970fcb85dec19f60b7b0b838a3c497495c4db79896634e8614c4d8fae87f4c1a16088b0f4582c2c1916098b0b9d87aec3db6473106698234c11c617632d7453e3611c617dcbbc6c20943d5a0bb704a785e3c971a0d652ec652e36cb1a2645274654e36180208dd05208fda4bed15d8da2c6820942f1e094f102499636742a168ea2c6c5e3c129e4e8cacc6c209419726f3114785c636fd1a0c00a8c6db40417460d233e925fa36116a0cb50baa8f1c29d1b7d0d0f2a9cc34112a1f15182496a36180209f104128237498a25cb1123c8385c122e0d1704d287e943e0a0d050b82879ec1af6177b05c382b1c3dce081704c387d1c13f60c3d06b48288c7c8209a1058c82f84441669c9058898ba2e61b08252d3a834d42cca50b0be86c209475122e450b5387a9c134e50b10f3d835ec2ef60da504329e9d2e21b08251824949d498a25f190f829514451e27f74bb06c2094a2ea166504b2826943f4a50f52e068253ca1623f7d24b299194c1695c0d84129b3542e0a094f285893144cc4a0e17048b879ec1af609670f738205c132e16570ff38225c18ae0bb70f36967d2cfeb0c0104f882374112a1f1506b882904187a0a2305fe85e841742088d0bba82dd41aea0873052490924111159f5860082374106654513eba92944a5ea0d35044a87c5414820c3d0b50826841446088d05fe835d415a609931bd454bd6180208dd041982554146a0d55061e8a3442d8209c11f4e85ef41a1a0b0d04f182b4c8d9150f58f56925d4129e7f758600942c498a20e17068b879ec2ef61ee7040b8265c13f6437506c087e0417c23d70a1bad75d4a8a17d758b8a89f72baeb0c01046e879541a6a08950f8a8dd44187a09a105118f90292eb094f28588b912a2eb094f273a585d692ca6465385a92ed4dceb0c8b39da539d6104a42750f568991440925274bd3ac7b9c5e115a758f2a834d42d4e35b91244549d6a1625cb11722509d63f8a1fff383a837cc17e617f30ff982494164a08a504128812490eb7fd129685c1d6104a374324b299194e16a4bb506458353c3e9e7bb518248242cc7697bb585479ced4199d6bb584aa82232976b0acb35a25ced63f8a0a053fa258ed613e208dd04199cad4190a0a850f4285b5c2eee1fcf0bcf85d7c3ebe5ab504a6987542cbe17150f2a829b41a6a16a704d395ad63cf6177b0f738345c48915ab5842f95b54efe20c6eb95ac2934a56b08cf0647972d2856b1f873d128311ab96b084f325a8253ca162) (ReplayFast.packedGroup 6 0x73453e41834fa89470d57209e9a28ab1471ebb31015a28e171e164f30e29c092a1471f8f0627836dc3e9e0d5705c787ffc109a5e65209e8253c2c9e0a8f0fc18233c3c9e0bb705ab8223c1a9e79230bc78293c2d1e41c52c91957343d1d79238bc793652b2471fc50f1c9d2629247089906a782e3ccc4617570bdb830bc3f8a1fff0426824e4cd056623b9fe8313c3f8a09390fb09f08c3dae1f770b6f820fc92997c2386db9308c116e7a08a611c355ce8471f61229e5508e3ffe084d0beb5108e11ba08330fff82334d3861fa30b318798c196e0d0f0b5782d7c187e1f7f04ff832fc2f5a55430412914f42dde1f830f82822e43da677310b4b951f42ef60d1723fe82efc149a17a304e18347ad38768430bfe87e0cfc8a1ee70f3d8385c171e1f4f06db820043de21fff3a6187c0411020c110508834dc14020bd7046b85eb43f8a1fff049c9e60ae9870d4f0fe29950c2c720ca51e2e87f14a186093911685430e3f8a1fff0bd68f6443f8a09392da153d0e11b60adb05858322c12b60acb320456d0e3f8a0acf3aa19dcc4d39a251904b7878e413860a4d190587ebaea871fff2aa1c2134c00565438fff9b90c14de0b6f0567879bc2f5a1fff0426951f4b806427d26525b90ec98a46430b1785b7cb0860b3ea321c313c10021f5d0fff9e10cb0860d29059487d841b321e2b069582c2c19160abb1d1882134976978438fb092532b0871f613e1e5a10e104a5a830b1c87ce4117217ef0f7887ffc2f5a0b8f3dc185fc410ee084d34fe5ee0e3ffe5383045b82bbc109a4682a9c1c20043de21fff34c187c0411020c110508834dc140208d73cc1c21343ec241d8b4c1c7ffcc306167f04269840ac3070a1f0fff82134a8fa5c0333419ea0c6dc24202b341c2b3c8d071f6134845ea0e84fa5664ad41deff43d5a094f21415ca0e11ba1f872b5a8311a8507588306275f20e1c2e42b50f3d87b9ccd8974838fc38311c3cf6177b0f738bdc2b107773124415a20e709255c8a441c5e3c176e0b570fe99280c1aae7b030b198203c3ede1f610fe2824e4d2117b03b0819f40c3eee0d9f041f829bcb8061f6121015f40e3de24d030ff89e7f29a077903388182a3c3ec20b8f229e5e40e1b9e0acf0fb08d174d21171038fe9828cc87f9610386fb858bc2dbe177f387882dbc12b60b5b05858322c1a1608db060d96ff2940708992a015c80e16160d0b213e5880e746251a4a101c200498061f5cae01c7fac76323660a601c239419ca0dd4aa01c793c3e9e400306ab836dc3f1e088f06a782e3cc007547d213e5000e3f1e088f06ab836dc1a9e0b8f2a3e9b6548ffb737d32be5eff63c9e4bfcadfed56c4f8fa68a4a5fed8ff4e7fb7731062754ff617421f0cb1fec7d3c8bf943fdacfe82bbafbfb1fff0f7685f94ba120dcd1d188b2842d3545fd86db927f2f3fb08772cfecec0cd3fb1f613e84527f6cdfa413d0fc799314111e0d5706a782e3c189e547d3e3e914f2cdfb617d044c8355cc98a797d06a78223c3f1e0b8f2a3e82edc180209f1046e8253cf6fa09110b8885c24130217d739be995f4106e0a4d21c893144cc4a3e9d048b85f4c137a0d7b055387a52f6fb0c4f39be995f42f1e6d94b9bec20043f8a60713f6695b349f7a473d2f5e83294937a3a30b2bec7f14867a1ffebcbec223c171e0d4f2a3e87e3c84fa0c4eb0bed11f4c98a767d333e829bc3ec208debb3ec2f5c3ec208d6b33ed69f43f3e1f610437569f6b8fa727d0fb087dbae4fb547d213e87d84159d427dbc6282002f8fb47190400571f63cde0c2f0b9f88654a8fb088b21789729288fb64c506ab87f14171e0c4f2b1282a3aa0fb1fff0f768f9c41922175d3d64973b29f7b08010fe287d743ffe56cd3f66981c4132a171d239e837543faa0c15050a85f743f7a249d0b4082d441a62090d065285c6c430246a4a4dec34c41b760b5104c585a042d9645f0af5ec20043de21f5d2e5291a94e59a095b06ad82d6c16161f0b06458232c1c36171b044d87a6c156a2a71205e85b541b2a0b950bee85a043c7a72090be6878c417625030a05ec20043eba0dd51f68828543f7a168105a88ca028e7b1fc50bf288174106a0ca539809bd34a03a095aa19ed0714b27a0bf30bf982494164a08a50652943128a7b1fc5049c91cb2b27b52f13fa65a4f6126648c50bee5c4f63f8a08a5381e584f610d26324a09ec20943e0a0a8eaf1ecdffc176e39d0a71ed58f4f822663cab1ed43a473a1663db7e8891cc80617a3d841287c1481224a911ce85c8f61ace1f0ca91ec7ffc3f1a6d4d05275f0f6d07a1ffeae1eda31418116c3d86f682572987b1ef10fe987ffcad8a4cf105ae82dcc8611683d8bd691cb2907b094d37985c0f63f8a1fff05f985fcc124a0b25243a5bf7616e21748a7eec20c4fdba5ddd33eec2edc169e0a4f39ee8594cef1a596cb9eec2094199e090b3b069c4344e855ddd841287ab4c8ca374313a192594e16a4bb506459ced4169e0a4f06678242c409252b4bf6ec20043de21f5d0fe987ffc136a595d20e2991947f062743385a92ed4f29a5a9913be82cc47ce20c8b0648859ace76a16811be6825442e420b210b54830241732720104658332cf24a087d058587c2c12b6165b189185d74d7d21eed05b982be4faba0ccf04b68593afabb082505a782edc199e168f0b2787a3c1b1e1f39378e56576169e0bb7272e525763ffe0bad0fd6893d419220a91151e91cc4a4b94e5d8b47820943e7267ecb32ec7d741a5608bb0bcc82e642ea616a93364549766cda74991fd49f732f8bb17fd04c18320c2f06539d0f56824d43e9e0ccf041287ffc119e0b4f1d8087b9c1bce1e7b0bbd8385c172e3c0131ce965b4149e0b8d308c85a3c3d1e1f39150554e76119e7d9cb1cec7ffc3f1a609cbecec2edc169e3b010f738279c1bce1e7b06bd85dec3d0e17470b538215c1ace0d470fd382e5c78021f4f334e8333c8f9a164eb34ec20943ffe5c9d0f4687e34149e1715102498a763caa0b35300e85a3ab93b689d0f5a820942d1e1f390b2687954a6da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798b0ba79242c3fa609530fb19609412660b0b0f5d878ac2e760c8b37455e62e2e16088b0f4587c2c1916098b059d87aec3db6456d0b495ba2e15b64e8b90ca9ced2ed171f5d2985821f4f515468bb98587ffaf51717ff064785d3c92161fd30fff8340c8e620e0306a98236c19b60adb0b6d82c2c3e160c8b0b458352c2f56095b0fed82eec2cb60b3b056587aec17564c3d0f49824cc2d720c79043c89c0c6de6730b84f69b02aa61708253e85881246bd97d0b8600827c411ba083306479702c162209431af68233ce216490bac498333ae2171fff287987ab410da0bad0fd682edc109e0c4f0b269de3476020de70bbd8351c1ab20b591f9282b645612366d05275702e87e66ff2b605c20043eba1fff04f585a6c12b60bbb3cd28257413660d2d04e682f3419820d3d05da83452dfe71e2d0fae85a4c1a760b3b058587c2c3c56170b066d910cc16fa219505cc50fce3fa61fff287987eb4119e69f33099824cc11660bb705ab92bcad3e71f5d279983374e5e608b30600827c42ffe0b572579826c41b620a0f0707859dc12ee48b306fc52bcea2e635ecb979c7bc43fa609333d8c85aec3d760b0b0f858322c1a9617ab0bb5836acfd320cc50b5c82aa4bd6550f38f788334cc7d264990b9d87cec19760c8b058587c2c2d1617cb0fb58796c16b61ebb0f558236c1a760b4b0fd582cac987a16b930e9831e410f268330554833141be245490638545ce3de21f5d0fff924cc9e660b7d2239878ac12560b2b1d3482c2c3e16168b055487aac16d60b4b0fd5832ec2d720cc50669831e41be21fad0638511ce3de20999065482aa4db660cd331f4992642e761f3b064582c2c3e1617cb0fb58796c16b61ebb0f5582d2c3f560cc5261e85ae41be245490638831e2db671ef10fff87ab43f5a4eb305dd87eec16160c8b0f5582dac2e96086b0b5c83314bd670c7906f8831c29d6709f104128213c2d1e0d8f05a78c41c3d1e3f252df68293c3cf670930ba38350c2eb21fa50522922cc2df209f90f5c82bc462ba0dc6a459c20cc144e162706bd85dec1b2e1ec72d2987cca9e671fff29998236c19b60b0b0f8585cec16760cd305d687a4aa66708010fae87ffc2fba44330b5482eb474d20cd30bcc826642e760921223682fa292671fc50ba2990ccc26708010fae85aec3d7609bb0f858322c2d160aab059d8222c1b560adb3f4c99974115616b905548326412b261d30b40859f41c4209d8b219dc0cceba544338f499954c73d20d3ab419c342c2e5666d2b819c7d743ffe08db066d82b6c16161f0b06458292c3d961e2b04f58346c12b61fdb0b9d82eec16760cd3043682eb43d260b7d39a982e62eba748d305858342c2e560cab0f55834ec2d7261d32d6999b4ac3a71f5d0fff85f743d2616a905d6821e4c82a0cd2b369c7d7416fa167d3a6956b4e10021f5d1d3485aa4155209590bee85a0416fa167d06a882762e9a708013ee682664155209590b4083884c99148d38fff8292c3d961e2b0bd5827ac1a36095b0fed85cec17767dcd0669821b4175a655325299cd4e3de21fff056587cac2d56091b0f2d830243fda615322c45954e3eba17dd0f4985aa4167608790f85826ac2d7161538fae85ffc19ba0b7d0b3e82664155209590fa182764146221f8ad29c20941b8a64e0a529c322c11162194a929c2b6ce72562538fc695db480a57c53b14982ebab8a70ce30fb19314e3eba1fd3064987c4cf1c144538bff9be4c3e7d58538bff9864c2e6d48538fe987ffc2e762223045d5014e3f8a093910ca985d2df275893055f53e4e3ffe175d04ad82d6c16160c8b046d822ec8e6240ccb9c9c22ec8e6208d2b1c9c2aec3d760b0b064585cec15b6659323989e3a2cb271f5d056d93e34c93159938b189f0d451e60a4ab8c9c2814a32741930fe25864eb1261eb6a0c9c24e412620a4b0f258252c16160c8b0b458236c157608bb324c85d6c8e625293b3368234ac52716533e4950a4e191e5892be49c323c42225892b649c5c54189a654cba49c20942e727892b249c20941a724038bc49ce5c42cb1589384128242c109e5092b849cad743ffd509385a793d8c15aa178304a78233cea254f138fff87e34c43a794d20e28e8c4a0fa0b30b589c209413861f85066c8bda4956247ecbe89c7e1c6b724e24b689c20043c826512ba89c79b42f1e7912b289c350418e94513aa2888b2af22708253e71822644092088f0fc78209485c60bf90b82836dc99c60b8f39f19304c3c6e17f70f5f82534a162483d38c6830043caa516d06e087c54b5194c13b7f187a34149e50b1241e82d5c176e168f2e2688b2c1c2e1e7b2de687b9c102e523cb7f1c355c149e094d0fa782d5c3f8a0831049c8353ce27a67dcb9f1c26d43e9e1fff38f18793cc3c61f8d0fe29278c16ae6a2d06a7824e4d1c6164d27ee5278e12ae73ecb8f1c23343c9e61e386ab8593c3ffe1eed06a787ffc3f1a1fc505ab82edc2d1e3a15049c8cdf295c71e7b06bd8385c1b2e3472a171c5934f7217ce396d882edc16ae58e2a671c298448f174e38f78824c477da1f512e1e8a5b2b1c76f6305475a38e3f8a1fff05f985fcc124a0b25065290d14a1896f638b269e8f29ec7442336d187ab460920db705db82094c4c60bf9068287d3c3f1e0d570f16904f4129e08cf0bc79e58aaac708dd12ce820ca8ac748250fff5e58e189e1e4f06a78223c171e6a2d06c787f143ffe0939042687d84d75a7b2d04da9718ca66208db05858292c16624be130165898e2f1e08cf04a79318ab8c765f9391698ab298c7606305ab82a3c3f06164f0fa79d6643d1a0d5706a782e3cf9896063a3d18204415ae0b37055b85f5c3ffe084d0fb0995128f471f4f062787ffc1b5a0d570f278353c171e1fff042687d84dc896da384129248ca1460a613cd1822e4151d79a38467836dc2f1e094f30d187e0c151d61a3841287ffccd461f0535518255c2fee72a30b7b59a8e3ffe0b6f0f378213489456aa3841287c14a54572a384269a28aa5470b570f2787ffc89461e8d3e089dcc43f1a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8706f3879642cb22571232a5d5ee15aa59d90fe2820943ffe1f4f06a79242c3fe6088f3bdd99eec2f4a0a6504b28f0041c16099706cb82e5c3cf60d7b0bbd87e1c2e8e16c705bd8379ceed21fc5283d878e43d1e168f32498270c4eb67d4532e285ea4aac638a4a83dc7f14d52a5abb053098aecf8da0c0504c75deeee04a45c4abddc7d3ccf7773bb05fc8313cd576088f315d96aeae7776abb06278223c3f8a0825041996aeca8fa62bb060287fe4131e164f06c79aa54149a0a612f7487b9c13ce0de70f3d835ec2ef608570f2b82e5ce3d275cd0f9956aee84fa6a94b55dc7f143c721e8f34ec85a3ac5770d0b044587a2c16160c8b04c58256c2e761ebb0f6d92ba4c17558bb9b309729484fa40bb14799a292c17752930669502ee3ffe1feb04ad85cec106a175d0f668334ace774d4d2536988aaf677173b11ea9c2d2d67717ff3b1d964ec12521f570fdb85f3c105e092f065787abcf8a61fff0b2982eb4ea35593b9af687ffc92160bad0fc7984ee3c9e088f06ab836dc171e1f4f3fad5d8ee3c9e1fff0fc693d6c111e0b8f0fc787d3ce4774adb064785ffc2e9e7c3b85ab82094ddb60899045c836dc119e0bb705a78213c129e178f06278210cffb60d573fad5ff6e3f8a4853109194f6c17f20c050ffc8263c1b1e164d2f8c938f473a27c6ca9edc7ffc1aae312330b59628c12b60d5b064582c2c3e160c9b0bcd85f6c11960e1b058d9076c3dda5f6aa0edc2d3417ea16b52f755bb6eadb61e2d06db9fd6aadb708010f7887f1418220a1138c98235a95b70ad506ab9b36c9eb562db860085ffc1882442b0f9b5b36e2ca60db70f1687d3cf1b60b8f3fad5e36ee1e253c539018256a91b777193a4987e1c7fb27482a06dd624c15fd7f5b8fe287ffc3fe6635aa7adc323c2ffe174f10889242a8eb758930b7f5ed6e104a5893045c87bba96b717ff064796e2aa6b70da9387558d6e2ca6751b1af68323c176e082522ad822e4c6560a8ea2adc7f143ffe545b05fc85c943e4a0a05060287fe43f1a5b2b042782d5c129e3d6d046785e3c169e0a8f06278263c1b1e4c5b0b27829b42c9a24792f8c978f298b74f1305309f7aaa8b7211121cd87ffc3f1a5b2b319590714109e094f0bc782a3c8f360a611eb68593c119e0b4f338c8313a8f37592305a78f5b42c9e08cf0627829b44c3a6718a1cdc7bc43f8a1f5d0fff87bb48e361f8d3195907147f062d73251585d7412b60d5b0fad82c2c3e16098b04658386c2e36089b055d821ec1396096b058d87a6c10761eeb1538974ace19a4f130bee821f4d0361f530b5a85d8c15c66d1314b68efb4152217850604903842d497f1b8600859ec102e0a41050c82ff2ae3732730fe959c6e3e320a58a38dc7ffc2f1a441b32555ac6e3fa60acb0b658322c13165253324c9964c1b763c72a68dc5f9c7601751b8fff87ab410da1fad0fc682d3c3f8a1fff06148323c109e17ff2b0d85d3abc3708dd0f2c8596410d225ecab0dc253c16ae55c504678c124f8360a61210d82a3c77fe4e2aa10dc210cc1d97c1bb60d8f5b462396c1b8fe28281412723c8d27155906e16461e8ea20dcfe0ccf8a4ae93bf55a06e3eba1fd32515974ac10fa0c7d0fde89df43ea669eb16395dfae100217e539809700c13aa095b069082c2c2d02089b04a08a9c4fbf97deb92399e2ac3f0e0c470f3d85dec2cf60997068b9f1b46b2169eb8fe287ffc8ac60c9d061282434186274e2af75c7d743fa61fff317587d4c19a61f130649824cc2fba0bed05a1824f410e962eb8f7887d743fa617ff0fff91db411a61e3d0f819fdb418fa0cb3059695ec4790170ebbb8c87964f8da7482a075d8aac93564730afb5c7bc43eba1fd30bff87ffcc2d6716b1fc18b5cc62464a2b04ad8356c16161f0b0465821ec1636083b2cb591db43c7a176323d585f72b2d71f530f898324cacd5716b8fe29a9ac3ffd616b855d836ec1616098b04ad85b2c4f423122ab35c7f143fa61fff0499951acd4d70829069289e8411960acb05858322c12b6173b05dd82b6cbb55546b840087d747f062d7328d28c48c945617dd06458356c2c7a093d0ba58266c3e161fcd058d85eece39947ab849987ef418fa1f1d13c085dcc159a174320708ed2412e95dab8fff87bb4ab56514d0b2e556ae3eba1fd30fa98334c10fa1f13349e526ae3de21fc50fe987ffc11b60adb05858322c12b6173b0f5d82574113a1f1d0604824cc170a1763234587d4ac5570acb0b658322c13160adb324c9494c1b76476cb255c7ffc2f1a48aabc55c237459c2613d0f2c522ae815627a121668fe0c95d140ab8fae8232c15960b0b064587fac11160adb1fa192ba4f0495b2b8fe287ffc1852576d213e8c6cac6571fc50fff830a4c4a55d2b8fae87ffc3dda4a2b386685f7410fa1fbd0fa985d8c3f8a17ff071298004e84a1743139185ad4af614e2b8fe2824e43f8a1fff061487e349f5a495d3c36528ae3ffe1eed2066548ae9cda5fa4b115d7134be023b010f7385f9c3cf60cfb0ffd823ecffd9442bac49826daf057404b0f168d7b4191e0c0104f882094ed96490b0b298233c16ae0bb704278363c169e168f0f9c94d2ccd960a4f0f3282594134a1fa504a68270cbe024d0122a59f1742f460e17048b879ec1af63b0b1fb98221c14ce16f105788290499d20888bb65d242ca0960c4eb365d242c2ca60d8f05a785a3ca6960a4f04a68270c8a961ef10fe2820943fa67c5d1e8e9de348c6a164f057192684c93244b1064583614130a0acb0f9585aac3d76093306048256414e650010f4782b145b3a2f6112f954d2eda967c5d0b269de344e06616cb6a5d252c3ffe1eed0fd689c0c9f25454b8fff9252c432a1fad26265252e3eba2195272587a2c19c6798b04c585c4ca3f14e4b8fe287d743fa6219506b08342c11160a8b0f458b3a416160c8b0b458262c1b0a098506a585eac3d760bab0f6d831c4126616b90b898c17414f1504b8fff821b4e845404b8fe287f4c3c8a0c250f399da2c191e17ff35c59714cb717490b0ba75ae2e2ffe) (ReplayFast.packedGroup 6 0x54d7b6ab82092c9af09f1046e820cc10625b570b3d825ec11f65cfb3033879ec1af60cfb0476833b43f0e0c6706b385f9c90cd5b5784f88209410665b9704768f474ac4e48c726ab9b55e160a6bd0a6abc3004104a08dd04199d15c138648db04b287e94855a6f1711659144c3cf609170f238265c1af61f471e5887c5411ea0895061a830f411b20cd9052082d641c46334b3f8d8247474397457841282374df2e09651e00859643cb209972d68879ec187a1e8706fe9945c2e696f97b78b879ec132e32b1048b835ec130e5516adcbc2094e02e1e6504b2826943f4a0b0504829ca0cd12e1ee704f38379c3cf60d7b0bbd8381c3e0e1e870b538385c150e1787058382e5c459617a305d18330c183e0c0104f8820ccfa4a518d061182bcc892e0895067a8290416d20d7129c68296414927be8a24bd341c2e6a1755338d5a25e982e3d1d21569bc5c3cf609973d8b8ba6465616f178f438385c45966d01328b9119cfdc17b17857d82d9c11ce09970fa68cac4122e545106bd8261c112e0c57308b9545e796265178600823743e2a0895061e8290416d20a19052c5845e180209f1046e820cc13867cd5057a85f0418a21f15061a8290411120c3d0489833c414320873063087ccc10a67e24a60bc27c411ba083306769209c1c2e1e7b04b39a19cf74d701784f8820ccd3ce4a5523f3895c491b61f870676879ec8e0e4766a3f3c300413e208330f738279c1bce1e7b06bd85dec3f0e0d6705cb859643cb23c0105d4833b414820d5529fe5a79eecce70e70f738379c3cf6177b06fd87a1c3f0e16a7070b82e5c2cb21e592d689e19c180209f1044a8290416d26b4d2a7385e8c13ea3c01070482942a9cf09f104199241c19da51493e3682bcc174570e7a3b3879ec3d0e1f870b53859643cb2522b2d6882da4112a4d06a3b3c300413e208dd04198259cdace1f15044a830f41482696735a65b59e13e208dd041982bd42dea0cc3061e9c59cd2cf562706769569ae2cf0c01046e859643cb2682706fe827f417827f1abb33c237418ce0a670b33879ec1af6177b0f738211c3d4e091706c3859643cb2522b2d6882da4187a08952233dbe9c2e6978678b9a9a2449a0d68678f8a9419a90cf1e5921839419eab4e0c3cb033dfe9c1049406784a79469aff4f096505829321adf4f0825046e837f415fa2ce104b282e8af74f0825046e8259c3dce55a7061e8330c15ea0a672383835ec12ca091724135569e12aa6d06b2d3c20942f2259cd3ff88299c16ca0d7b1a3d5469ee24e57272f539fa9ee7fa66c6af53dd29c1ade17153b1395534760209830641929b43dce0de70f3d85dec3d0e1747042b8351c172e601d0bd75d29e104a08431e8e9589cb9f6772727939d89cf132677b0f3282594134a1fa5058299fea9e4f671904fb5dc9e8d0e7cfaab93c300413e20911068885c4419ae0c3733639508c2e2a084324938330c2d8608dd24638d41c187a095504469649e12ce4ae306b35249eb9d21ef4b893df89ce8467ac72d138313afc4f3d1d27139d08c189d4e27b6498593aec4f171523135589e3f0e3fd93e895189e8c8e4cc71d805689e2ffa3b010fe287ffc171a093933e3886542d1e09c3308c9906c5115542795849d81ced8d44278fff85e3495b5582784e188ffad04f2ae1046e5209ed10608dcb813c256c16b60b0b06458236c157608bb32c991cc4ae3557c7866682cb2cf8f1ef10fe287d743fa61fff068585c2c11161e8b262682c2c3e160c8b04c5823ac12b61e3b0b9d8596c3d761edb23989cc6419a608d30bee91db48ada1713258487b8aed8f7ac70b779ab1acd8f0b5705a79ab1af58f1fc505029b11ad58f42c7041282edc61e608b92e4350b1e176e6cc736238b6c2d98f5c872e235331e3dce1e7b05368b7e2c98f7d8706478213c16ae0bb737a35231e3dce0de70f3d85dec1c2e0b971e0093142de8f5b4706bb82f3c173e1e5f362392a1c18dd5b47bea3835b417ee1e2f0f6f9721cd88e176ebea3de91ce28e1e4f32a38237cc70e7c00b2a3d4e1c928e0acf06178d174d3f94947a5239711ae28f0825272394e1c153e0b05040f85934a6b54e478fc78793c848d564784da8223ce47546479e8e8ecc2f48f73873fc387e3c848d4a478fe2821dc15ee093934fe5091e111e0db72e23c2a3cd88f1fc5049c9ecec80a60d0b044587a2c16160c8b04c58256c3d761edb2398982eaff0f0df70b1785b7c16de70f105ad8322cc9320ae30fdf99c64e8460b3eb9c3c793ca70f0db73b0358e1e3eee16df2e435f61e10021ef10b8087c0411020811060882844101209570fab8275ca32608d705c78355c950d7e87ab8d93e32bd0f1fff05d687e3c149e0d4f309d59a1e2d4e6c92a343d18d413ed7a878fff962ec9e864ae8a543c5e3cb90d7287861e82da42dfa09c304d15f21ee9260beeae43c253cec0d6c87a13e92d32990f0c01046e859ec11f64d010f3d833ec13860cc30f4387e1c2d4e0e170bf3830f4174616fd057e82964f9d21734a383c319c14ce1e7b06bd8259c3dce08470f538b2c2860f08dd066182ef415e96d07851185c329a0f0c010f438319c15ea16f504e18330c17820b68a483c3004bf4a1fa934488279c14820d7b05d09c8f29c0f427d34525d81e3f1e5607bd039242c84363106bd03c7f143ffe757b0fa79881c3fe6490ab103d3d6c2ca6088f06a79f0ec104a62fb367d9d3ec3cca096504d287e94160a600733dd834fac00f0a4f241e825347a3a7d13215694bec119a67fb86008237498a20e17048b951443cf60d7b0f2382b1c12ce1ee7040b8265c2cae090704438261c3e8e0897062b879544c121735044a87c5414820c3d048982864144667f5052c8922c2e5a0b6905ac85c342eea08d8a97dcecc42c9d62fb8421993ec1a7d7cfb9ce8973ee76fa483cb67dc313c4ca239d0ba7dc293cd1f664fb84219dda4af762b7d06f35a3eeeef657bb1e008265c172e1e7b0bbd87e1c16f60de723625ddee129a577b9e8e99deebe325d551e009f1b4132e0b970f3d85dec3d0e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d051b878dc1bee17f70b17824bc3cbe16df04ef859fc3cfe0b7f0bbf87dfccfde481f0fe2820943ffe0c2904ae8256c1ab60b5b058587c2c19160d0b046d87a6c1a5608bb2f779807c160a0a9ea40fc7f143ffe0c29206d5807e3f8a1f5d060282b8c3ea609cd0669824f48b5d67ef8fe287ffc18521fff206d8257412b60b5b05858322c1a1608db06958306c117645ef05269e7ba8bdf59ef3cf7dacec3d7d59ef841287ffcbdde08b9305782cfc95d2084d270357bbe16de3c5d274553bbe3f8a406f05fc85c943e4a35ed046787f14104a08332fb785ccc2c6e093705fb87fdc1a5e0ddf04bf835fc11fe475b2bb78594c140a09bf0bb7822e4950e1e8d295757dbec0de0c8f06a7836dccedd576f84da9aceacedf178f2eb798b6cb75e0bff049f87c3c66ba1eef23d787a34d75d5d6f8fe2820943eba1fff0502939bc17ba08b7055b82c3c147e0dff0577822e4ac0e1e8d0fc69c2bc1b7d4e6f86ab82d3c104a446f0f469f1bc11720a6f05679591ce0de096f04a6879baf8df546f0fb28375c11ee63870537551beac8e0a4d0527511be104a35b124379acec149d486f84da94abae0df1fff042697cbac0df16532149501be3f8a1fff0614836dc119e1f4f0447976bc96b547afbdad92a1c3ddd5baf8fab9614ad75f08250fff822e4b90e230930578213488a55daf8b298353c1aae1f8f0bff986bc2e9d45af8fae8256c16b60b0b06458236c117640ecb0d7cc124955e0c8f275785f7ccd5d4eaf85a78293c149a5aaeb357c5e7c19be0a4d295756abe2f1e6f2f052752abe3ffe1f8d2b2354abe111e1f8f2157c213cde5e0bf91dff8253c180209f133639c2bc12220d110b889ccbca84570af85db9cff4c15f514f04218e744aef55f2faa3e9b21ade5f406704669f93c14c2094f2d979dcc4f50d5b2f86279453c16ae552eb997c2374108648c72c939d4bc187a0cc30f8a9249aea5f0a2335da554be176e673b1ce89253c2ffa0bf524639649c151e1fc50fe987ffc989a6b1b38138200c1c06473132c99a40411b60cdb0b6d9eb1c12720c8b058587c2c2d16704f0fc585f2c1ad60aeb061d858ec3d761fbb053d827ac2d36173b0fa5829ac16760bab054d8a9c43caa674f055c8263ca59e43cf0fa987a4c186655cf2ca050f3e3fa6176304999573c939e0a232d675573e3de21fd30fff9152416e66c3d06045273e3f8a1fff0b5297b3c151a0b1d24a057b3e18021ef10f2885a84b32628d10b44859043d215acf846e830f43e2a58270b4754b3e3f8a1fd30bff87ffca19e17630f29824cc168a0cf9047c82ba43ed21f71041185a742ee550cf840087f4c3ffe1f530449824cc13da09cd18b882f32ce9f1fd30bff87ffc1b720ae30fa982c4cda9e08930fa1824cc13da2a5cb6a7c7f143fa61e933c15879cc2ed216a50f4c82aa4ed41494faf279b13cbc79514f847d973ec19f64d1abf27dc93cfd4d5e4f8fae8342c11161e8b05858322c1316173b0f5d87b6cfd0e0cd2b927c2b54a89e17fd04218f5b4989a6c4f8fe2824e4432a47ccaa27d931c16ae7d7704a78f474b9f66c0f27475c13ec7261fc50fff824e4432a47cd3e1a8200c1c0640eb046d8336c9b1e0c5d04f682c2c3e164c530b9d85fac17361f53062a95f1a9b1f1ef10fe287ffc1272219523e69f0d481d60cdb062e837b43e160c0911d682f2c8a926fdca747c2edc151e1fc5046e87ffc989a0b8d049c886548f9a7c3524639e264dfda080307018236c19b616db348082c2c3e16168b052585a6c18960a9b2d878f004132e1e7b070b879542e6a1f15061e8a1ec1386168ead87c2004180208dd26288385c122e1e7b06bd8791c158e08170fa3878b43caa2a710b9a82f943e2a0895061e8290414460a210b40979341b1e168f3d078263c15c61fb10be65e83e104a520f0fc282e9413863326a907c922c2d1e1e8f358987da448116c0f841282594134a1fa522fb82edc180208dd2463931441c2e09170f3d835ec3c8e0ac704b38265c2cae0c570f2a898242e6a1f15044a830f414820a23124582d642d1e4d912ff69eedc11ea16790439935b28bef0bb724639bfb479620c01041987c54112a0c3505209dddc17464cf70f738279c17ce7d250f3d835ec3ef61f7305798789c19ce1767044287d342de216aca67bc2374187a32b1067e85bf4132e0d9705cb879ec1af6177b0f138289c1b8e08850f5c85bc41bf17777846e8385c1a2e1e7b0bbd87b9c124e0c3d0442834642de20a531d855f5de180209f1041295b5c3d620db10584836043f020a0904848f474ac4e48c72ddb82594134a1fa50582959dc3e2a3cb0ab3bc2374187a0a7704e188b2c1c2e09170f3d835ec12ce08170fa39bfb414460955383b85cd41aea08f52ad3833642e5a1f9905fe5c1de10664c5105118385c122e1e7b06bd8265c2cae0897048998d3478117bb78bba8a4bab76f08dd0b2c87964a96e5e1b3c55821a4187a0dfd0b7e827f4956e0e17058b879ec3ef617fb06938259c132e16570b438329c780208310fe882a34b1d20825041987ffc3f3a1e2939f48b602956f082504d182e8c14ca3c0104cb879ec2f8e1f171c2182de2a96f08dd309b944dce66e0c3d06fe87fa42dfa17350fba823d413460e17048b879ec1af61e4704c387d1c2dce0b5905b49692411b173378412823743ffe1f9d066182ef42f524927389b835ec122e17a335e48382c3cf60ae7068e5c4de17f67036a89bc35d47961613784129cf5cd46e1e7b070b887841c161e550b9a87c5416ea350704d15a8de11ba1e4704cb8595c78024031048b835ec17f609870fa38299ca06e0c3d066182ef42f520df5381bc20c414a1503784128237410661fdd06fe87fa413fa0b690b9a82d6413861775046c8ff243d4a4cf8b9ebc2374fdae1e7b0bfd8259c132e3c0136808245c1af60987053390c1c187a0b6906fe87fa42dfa65a70fe882232fdaf08dd0f438319c1c2e4307394355b5e13e20833326b82bb47a3a56272e7d9231c104a54d733bd8799412ca09a50fd290ab4cff5) (ReplayFast.packedGroup 3 0x5c5ebe2fc353cb8bf1f8f0f2787d3cb93e09b50b8a82534db3e0a6d1eb69de34e73e0c6f3fcf9e67c73a17f9f865a951442d4e0ba70f3d833ec2cf61ee70b2382094904e09653e435ce7e3f8a1fff27ad8594c3fe6211121575b67e3f8a4f5b044c828144222178f34cf5e67e2cf61e7b33435a67e3f8a1fff204f93d6c2ca61ff3203387ab4ef1a3b0104c18320cd4da1ee706f3879ec2ef61e870ba385a9c10ae0d4705cb98a72b93f2111304f87f143ffe4f5b0ff99627c18be5426ac4fc7f143ffe4f5b0ff987e34e475609faf4393d6a813f1fff04669ac7c3f5a17ff0ba78323c3f8a1fff06149624c75116b1f8fe287ffc863e1ff3055292d6a863f0b8f0f7887f4c2ffe4eef06b682db42eda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88f0fc782e3c9ebd5f5f84279397c3f3d4f5f8bff85d3c129e0d4f0fa78793c813e0b570bc78233c2c9e0bb705a78355c1b6e0c8f3f2f884448abe30493caf5157e136a4426bcafc293c3f8a1fff27ad8594c3fe6086d0526921bafcbf084f06479297c189d4e5f85c7820943eba4a5f06ee834dc101e65f13e2f5297e111e0d5706db820944092) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4edf9af69337c3ffe409f27ad8213cc1be086d04a78310c166e0c0f0b97827fc18fe4e5f0b9f5337e16ae0bb704678253c169e1fff204f93d6cc1be086d3f2f8593ac1bf) (ReplayFast.packedGroup 0 0x17ff0fff9027c9eb660df04368253c9dbe0ad705bb85f3c12be0d5f05af97d7c14bd))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 22 ||| pos 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 22 ||| pos 76 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 22 ||| pos 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = false) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 44, 152, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 22 ||| pos 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 44 ||| 2 ^ 152 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h44, h152, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b76 b103 b107

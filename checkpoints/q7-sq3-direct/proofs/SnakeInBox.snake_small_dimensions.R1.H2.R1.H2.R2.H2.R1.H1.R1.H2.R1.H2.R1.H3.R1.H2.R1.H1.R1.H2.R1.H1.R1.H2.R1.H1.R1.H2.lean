import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 47830836371463) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595979)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579275)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 101716168335497) (.fork (leaf 101716168319113) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702859460787) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 138001394393243)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 44535120453641) (leaf 44535120437257)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 46734814781461)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611))) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (leaf 52232641470487) (.fork (leaf 65427317907527) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 1925227)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192107185) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 17114816731) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424073))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4505997)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4506087) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13690830883))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 12550766636))) (.fork (leaf 13087637548) (.fork (leaf 14698250284) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 11677491246) (leaf 11677884462))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 16309092424) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 15772319828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 5866057) (.fork (leaf 48861127243) (leaf 49666531917))) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6505233) (leaf 6431319))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x75803af03ae83a8c8ec703b201d981d8c0ebb2ae4a39dc1d5c0e76aae50eae073b075191d8e0e77075d83ac81d5e0ece076501489148cd4b04322033781d7c558b2ace156d114ce09cfaa0505226a36952c10c880cde075f156a4ab2acb0607d9b54cc3ea41489a8da54b04322033781d7c055a05ad143041e7cce8a684602c2e86441489a9608cde02609565516b450c10ec105226a582191019bc558e2761142b83ea551b41d7c55330ec30ebe0569956190ab45533a8e70a466abc21388139e0eb34291352c1140e0ebf4291352c119bc0b5a285ad1308291352c10c880cde075fa2d6aa58c14891274093e052982958227e8d07468521a190ce40cea067781a281a360d4b033a035ec1b440eaf2a39a3b281d9c55576a5703ac81d7c55321d7f45d4075903af8aaa4855aa9e105226a5823378a96cd54942d402d7c1d7ec89d0ec554b04569911081d6685224523352c119bc0ebe050903afd8c10489d17ca01d710ec4b038255ba3add2ce884601b874db7875d0291911bc05b22a7a2138814d60536052f0298c14ce09cf04e70272c0ec807580763039d80ecc075e0757053f5085812d246d5a36b91b6686d606d781b681c360e07037f15440162754220a44d4b04529844fd6600c5d44685233a982c41489a9608644066f154046be44a2b1e7d05226a582281ca9f28a8b0563ad659a9e313c20a44d4b0432203378914a1d821cec0758075754f0823038ad83b201d781d8c07662a7523aee97ac2c4ca9a454d52a728237aa5b41489a9608a070291352c10c880cde2a6da3aec8dab433a0a44d46d2a58233781ef632a8a1a705226a582337aa6141489a9608cde049d024f814a60a56089fa341d1a14867206750346c1b2c0d7b2a60b35343b041489a9608cde2a5b318546adec552259d010b01ef650b81eb705226a582191019bc535a0ec11ebda60d0e762a559d4682ad10ab50ba1520aa8f4855a0767a291919c40ec707590148984ac893b024f0294c14ac0eca076703aec1d5c0eba03b203af8148cd489428501d980eb0075e075783b18a7f8913f45a9859f91a148cea969b1d2522ea151b41cee0eaf03b0ad260759c10010ba8bc7e21320786084c404c65b72898e875903b1c1d9e8eca075d951cd16cd51caa8da1d861d9c0ebf473b83abc1d7ce6461636544a42d4016b016a40b5707ff83b2d1d6405226a25a294c14ac0eca075d83b1c1d5e1364452323388a8ac0fb203a4544e85233514914ce0ece85d70ece09b22291919c50ede148c8fab428542aea12b136482913511919bc052c99eb0eba076301489a84a89fe0529875191d9c5427075901d90a85a0ecf42912281c1d5c45d4075d839d81cee0eca2a17a1e029a2c1d98a68f50b215a738bea8548b0b9f99542826b387608569d308832203aca12b41489a6b2893b024f024f814940a4f052b01d98a77407640759075190ebc075829ed83b281d5c53fb47639502c1d9c0e77075d83af884243afe148c855a058783aec1cee0ece073b03abc1d7c0ecf43b034ff019c4050a22ea53dca17c0478823c229191d8e0e770767039d81d760eaf075f03b3d08fc8ce202850341d1a148d0b4339033a80cec0cf306ab0358c1ae60da3033a01aa873840ebf614d91750a78ebe371d670b0b0757011e11cec047e4683a342d0ce406760679835581ac60d7306d181aa86d4e855a216394f1d15a67af60ec0840042dd12d2114f60ba242e209e4d0ad04e561861015b99f142caa0c88076407ff83b2d1d64040042ea23ab8a70685ce05cf14e9514e40a7607450202857488d074339033e81ac6d7921cec0478423f2341d0d088d0a4343219c819ce0cea067781ab81b2c0da3036a035ec1b440af203ac01751192e8fff29bfabe500b108ad325a7b1929932a0c4e062582edd0ca28bde0ccd0ec7075d83b281d9d4dfaa5c417520eb00e7703af03af8a6f00eafa6ef535d3d7b0478452334d74a6be45d403b0239d81d66847e48a7828481a14d2f7067503afd0ce80d7b23040be5069e6875c581c010b09e343ade95860e76227f0ad329ad239da253439da594c3ab81d9c076603ac133d50c880764046f039d80ebc1d46699d14d041d640eca03b022c481d774c1a1eec53421f2508f2448303ba916254c2215a64f67686081618969ecb296561cb5485232138814d60536052f0299c139e09ce04e583abc1d640ebe073b94c9c0ec0cb4f4759b0ec065e83ada15a60eca298d117516bac4fc7075fa16289fb68ebb076381d69a1003ada0858530c0759b2b0c6aca8ebf46bda162819d44fa2475d94c341d8f4c2a15e54b0e0ab444601d670ebf5afa076283ac01d781d7c0522697a227f8140e0a06028083acd1d8e0e77075794be5644a59d21d6ecf1a0eb94e2609304df3a713512fa8a1a2c6ca5d28ec72975a156888c040f8278c0eb3875fb3898edb54b7c1d8e4fd5697221306970c3afd9fa63ace9e2e323e1cee34971d7f055a27dc239dc11e4864c690814b0916de05b805b901de8194c07a2457914b0c1f8ecf2042d8015501c3686d60715038dc1cbc513a05a5a169908d8190a1fff4ada2a7e4e26293483ffc15e44fb319170e5f10b6052af476b23bbd865c307302c4333611abc8bf7067543268200a2ea91ffe3bc90759b4a243b768e56472ba39690dac0daf036d0399c1bb40e26071f81c980e14528b02f02304c0a8c0aca45558207da4308aff02bf149b40ec4858843ae2357918de0cea878d0fff02f752628200a291919be06700803a399d0e6886d606d781c481c7c0e56071581c840e5052724555030ac30168aca42b902a38a478207e175485e05321015189ff230da69443bd14a4d022182bc429190a680a6a02970298832720a0fa4c33978864d0401452322ea9a4284fb31cbe276ed1cac8e57436b036bc1bbc0e2a03900393c1cbc0e6706ed038981c7e07260397039bc0a0c4f2002390239ca45685460547015840bc08632040fa30aca4788572a46504014479219310b98513a42c222148126c05fa46690b97847922b8c15cc0661048f8242d112c8b86080288f245d52193115948aab05550207d190c05e046099486115fe0afe02bf0127072e2090b574a8cab8200a2bb93146083717b70ed6476da18a07302ca8a1d5e08f243263482116e4153f05232284a6f9423c91754864c68fb236ad1b5c8db66713345100dac0daf06db82db816de06f40389038ac1c97451e11e48a4643263475516dc153f286a93ecca3d88a0e3bd70a4668f4a284a5b8429191754d1db45350401d132c89974733a770c0dac05e0437802fcca39a2b2a148cd1d3436b0399c25288a123baf0a46450951c58378039582f8c129468e694528e8a4100517548546054701781103e896604bb04ca847921931a34eb54068dd04b0d96e086f445b781b589ceb45ea080288f24326239191c8e8724436b036bc1b6406f40715839a8132c89974803a12b016de081f4555bd51a8ae946151c8c8724436b036c81b7c06f0037a0386c1cac0e6a04cb2265d3b8651494200a23c9151c081f44b32d800a3180c3a4577a401d0900222a11e4864c672fa2dbc4c84b8f90335061ca8bd21b580de006f4070d82659132eb51a0ee182599151d399e080288f245d5219311c54516f42a302a380bc0881f68b3b600847922ea90c988aeb42bb2304c0bc0d165686aa2dbe89d410051754899644cbb428017e60bf2041bcaeb85d521c491c4c8e27436b036bc1b640e4606f501c381cae0de304cb2265d6a341dc304b321781151c514015950aca4ec94e6784cbb39aca2741782a284291a1d8f44e614d40a0e9d130a4645d522fcc17dc11ad4535061c85554e68a898839dca26a508b1d7f0eb343b0a3abc9c4f3da6098344ba9ff13f1e25a53da62a7e50eb073b83afda16a076159128c8b89f660ebf45ff143001d5e05224523242a00ec48b5f1b9c876ed1cac8e574396239690dac0daf06d901b680dc80dde06f7837dc1c340e2a0733839cc1b8e0dda06fb038981cde0dce071d81c28a1dec46303ad21830a1e83d1a0fbf33f61138e0eb6430c056585894852e6db5042c1e3f2e62c19c6af770eb94f98475bab2510858537e0ab44e260200a23c9148c8baa686ba21d810f4074a4545816c8158ecfb305550d5ad0bc08cdf03380304cad9c3abc6aa81d860de894ad842f0644286421d85a18c8760452332d3da15649b942d9029aa6b6c3acda188076068608ebf83b0a291914251f02161f30268618d0bc284f8f1f964a42c386c8636622119d0b782d950b3a736abe5284b42c389f550bde148c8a0f2517ae88827c2c7ae15a64cd44587c7cea30a942893c3686bc46bf219c819de068006774315a84f84fa1c8a446d85d54338d0ce88cee4339033a819de0d9606cf835fa44a41001a1248a9a041fcfcb85870f57c0b880a9a1a7fa2c5a7e54d25e78c439dc1d640eca0ea323aec1d7c0eaf076383b381d66b4979c6935d62561940c8a07605d2683ca2c3e7e3c3afda0e8c6df02e21289a23741d89a0e050654569cb4f86cfb0f1519d40c67195130c990c500c6e075ba1d7187fe64be0a448c976824a291c199605180328a1d71189632a2467503698a0a40c8f43232786d18ce4aca61ffc3d686cb2365d0ce40ce706af81af01a8c06b2095ac3bf823c21489192ed0400328a2e3c08fc9b77450f9e2b82912144018961e2b17c58c8f86b9a35d90ce40cea035e01b380d9843264f0dcada823c214890ba88b9a02dd02ddc16ec4fc7023f23afd0a34500403b1340590d9c8d9e46cfb0f150ce40ce7067501ab860aa8d2b219326d5c0c2205f4136f0c974328b401518ce0c6b031a0331887dc075c619323add19d4069606af06d5c136e8967325f0fff9fff0c9747ff90cb80ca28c6a21e3233a81abc0daa02c421848333462f4565411e10a4485d4464ba338d19cc867446772d7580ce40ce70675033bc1a7c0d7306c7836580d700d9f06bf0786c60d20c8f464722edd72343907031a0880062b43b1c1d764b45432203b389fa3376e1cee0eca9fa305224503c460829133f21140e0eaf22ea13a28759d096c55d433a81ad416821d5f3f1a78fd0fc6148ccfb64271029ac0a6c0a5e05338273c8ba8cfaa27dcb0fa06be93e027f5e3afe1cec0eb2075f039dc1d5f3eb21c8c8724436b036c81cac0e6a08039dbb875d83b1e7d0c338d0ce88cee4339033a819de0d7306cb4f1f86bb2074a7b293e381d8c075e278d81d609bb68ad30757029191d668ebf475bb376478fc21dd62300283c310e62ae0ab44f1c03af03b1a7c4c105022043ab89eee4f6703b0216282a7e4f200759a1d600ec487616080318546a06c32e102a833a887230cd6148c8baa67b3816c89ed20f5b450784f842452367602b322b3973341d359121058a0a9fb570856981d6266a427589e380ec603af1377115a64f53075701d601d668ebf623010c300ec28762623182d7c881710fe0b14153f0200217516ae04f20279fa128809480768078fa1e398200b5034675035cd0d3406cc033901b3a66f4325d9e6a876a477723bad865c06281951233a81aed08769e60c55203b13368540aa786e0ba88f3f43d0218a08200cda15a81a33a81ae68d2f034d035ec0d980672032321b3a703416c20be4367c1afc1e1b9b4f0ec607574e57858913c5a49f410b278a52b69ae341bd1295ad5b6148c8c9747ff93c1d1876064e064f03a980ea8078007ef83f89139f3a36148c8fff275913ae49dc84efd43b803e1d1f1409cf9dbd4ef6439e03b4c1dc60ef303be13a2c775429191424043627610d2f8697e075e2767a273c9dbc8fde07ff83a9c1e5e07ea07f1a3eed8c15331e142c0e87078981ee80f800f869d190a46432622848086c4ec2276501d78697c34bf2767b3b110c02065403ca12b7c3ee43ffc1e560fd207ed928ac7dd43a181e240f7203e083de997023dde697c34bf9d150b5a02d503e3c0fac0e8f07bb83ebc1e344b4f0fa9086f073f01d100e8c0e9a074f93a2c749c3aec1cec1d4645232273c9d284ea6274ba2da81d340ef303f54ea283a201dc01efe0f8a0b3a236ad0db08db6436b036c81b6e0e5607350392c200e50f21cee0eaf07674e8d83a803be82ce88dab436b0395816245cd61d773a2a1ef6cd4d99a90ec79caf040145d5236ad1b6c9912436b036dc0c180c13037801bd01c360e560725817810c388bef05f7013295eec2b2a0e248e26436b036bc1c540e4606f501c389484d90c5f29372217548c1305ed0aeb86158b068200a1bc00e240aeb42bb218301826083712cd04015a8d2256c3b240e47440fa36bc10a4f0ea0ebd39567238325e9c6885a803b2139409c6a291a9c94cce242d5016b01e3ece2c0f1d052265a2a191019bc0b5b02d5016b0888484360523228486ce84e37271c926e41f66ce2c0fb50fca65bd07e182c50e66a190c2849a47c14899bc8076626c8938ba5a2c27fa6b3c19100eb138aa148c8a129ad907642712a2b4e663c49812c26e952148c8a1226fb01f51086c4e1e24a08fb382ea22c6c162632251917042a06ab207da5a7fad40d19d40d73469781a681af606cc033901b389bf84cd8670083d6d0c5006464637818d813a40bb742f24cdea57c2e3e43be21d925a601df88291228180a020f5b43da2e3e5e20537390b1404360a9f8c8946aaa90075c7c8399d1cd486d606d901bc00de8072404cba26592586d5120ab4076603b2014899bb44d9125a2a19100eb04cd40ec10ad39b9d0ce3433a233b90ce40cea0677835cc1b2c0d9f06bf0be526d3c291914244d9026c9136f968e937166c8642331b31365da6c9935b93d7a1e23210b876ed6aa7097a9af24da303b312d150c884db34b3a236d91b6e0e4b0f5e9dea8f5e876ed247a4da6210b83959132e8996436b0391884bc1dbf9af14322191f0b120eddad54cef2418309b392d1669fe8cea036603239876c323e0ecc05225a9a03add140c4d934216059d16cc6c7b61624f8e20a448cde968b0a46466d03388200e8e67473521b581b6406f4036c01c902ce81ddc213010978132c899744b3812983b7e148b26b7135e10b50d23e0a448758075fa3ad90eb48eb74767a1d71140c0a1b6bfb148d0a45390566c704360aa08d1e09484952489ab08de269223ac81ffe4d5726a5a28581d0e0edf078981ee80f8007c447c59353484ac3e3a1ffe086f073d039f80e880746074d01d490ea843f24322016aa559475190a44cb4543220281c140c050102d502d680b584cf32698134f116d40f9a9a554d35269521d301de4079107bf83f5a5a7c3a2c1dc40f1707b981f4a5a7c226c0e780ed303b803bcc0f012d3e91ec8e9e077b81e500f840fcf99f70eae0291229191ffe4d0945b503a5c1d340ef303c801e480f800f9707cd03f3c0fd087ea25a92281c140c050103d0a3d791ed689cf262992e003eb533d50c880e77075903aec1d8e0eba03ac133e917548bbb074f03be80f9c0fdf95bb0eaf03b303af80ebc0e7693731d4647594b45852323ffc0a700746077181e300f7407cc03e703e7d1f460f8f479d23d5d1f2689cf021b494087ff812841e56c2561e670522464ba18a00c8c89da463543e2864ba323d191c8c4b6bbd4c09075903ffc998e075103a903bec0efc07c403e803f48985c4b061e8f0e770523330e5098209cf263303abc1754864c665ca2eec0ca80caa074f4b068200a2ea9990e8a77029e03a2c1eec0f9b03e425d382d5834c71c8492ce92db4c6842080235cd0d748cea03390339c1ad40d87067b8341c1aa40d5a033d0355c0da44c9742dd1321654fc1f2999284c68953f0522450301eb1086c05b20565a386d1c3e86d6036d037481b9e10a8945f0ec7075dcc678291214103c2ecc0c663ba17106c5a8c4b23252c308148e051120ee9063610e4100108f085682108906e810248421041f8237d08ac047e422002e2c0adc8b1f0b4139646d8b0e76960d0400423c214891136044e044f011401dbe0ee2077903bdc1dfe0ee66629227f8140c0501076d21db9086d243e98a04b351ddd43950b75931241dd68a464509010da4a0c17510b74446b45d3a35cd0d74867206738359c0d9c06b20593b244c72340bb742f805a2a616b30c01cec4c2e444d83b7c1dc40ef2077bcc27875383bfc93f72cea1dac0f4603d101e900f380f3b0291239d8981ac395260f227f8140e0a060280c96e8523223781d5c488e4b6d327ec141e0d736222a3cd90ce444510637911050c8cc8320313392687574b4f82dd111ad88a42e9e0ab40e76029132f09979c4bcf450382ff81d740400429121751192ecbd2430f030fc0c40064e077f01758176417ad507d063801b2c8d974366236691b3686720673833a80cec0cef0671833ec1a2c0d3306bb0353c1a0c3c7e05d3a5e680ac08abf45bd029f81024845a0425083e113168a4e02721e4da1cca1de096d87956978d2f2e0f14079203cc439887ff83f881df60f8703f4439da5a912d4484ac07c6875d0fff25c092ef10f140f87612b07c6852323ffc96a08ed2078b01e481e4c0f2a03cb21e601e64079a43c22ee9c969096ac1a6391a10820096da44e78284c2dc80cea06b9a1ae986308d6606b5019c819ce0d52033d0355c1b144b9705b30f1e820021751192e85ba053d8feac84a485680b5eb26ed83744b674409230380c0c087f041f82a7c4f26065145dba18e05a343ab896f68766076303ae8957327e60ecd2dce96e2152c0a9202659132eb686212f3538876303aea5a7c2d7da38cc7b484c086f44a56bfa186b9a19c819c606bc1e3f16f98200211e10ba88c9747ff816e814f63fab2129326ed2d7ac1b8022022049121c0a9f059522ae9178c46ae0b7446df944d42560fd942560fe54b453a8d0522466f4b3aa59dacc011cee209f2132426987ff83b2d1d8f2d1284ac3b3e8ba80ebb076503b3d148c9d25067103b38413f0c6285350ad20c884ab20ea323ac81d5f2cd2086cd592148ccb2d4533839dc1d7c0ebb0763ca2b829132c9d0a080a07073b83b2a54fc291911bc4b1a489fa3af81cee0ebb076383b289456ca9f45079154875bc2919960a0ebe03b1239dc1d760ec7076501d859456ca9f45af8283c0a0c43ae475ba1d710ab44acc4585caaea55d0a46a56c83af80ec48ece073b83aec1d8e0eca075fa16c0953ec4a64585b90c85d532b9871f21df10565277e118748e4642f501b5895ae86f404ad89978200a36ac1c9e081f44bb05fa870da1c410dac0db706d5839181bdcd46a148cc3ae95b909fe94574a2b45090f468ba18c978587928a630552b390dac0e4607338401c2e7a929f072bacbf0565438581c37063a2d581e1b888306bc435f219c80cec0d6306b104ad4593c325d1a1486864675033bc878cb2a2619323688ba0c284a515c2c3c956b182a9462945d28170522449f0d31df7fc16a016b40b5b02d64aa0852323ffc1d640ebe0765a1d891d7e8ece075783aec1d8e0eca24dca299dc8643b2a54bc29191d640ebe075783aec1d8e0eb3450949b9875903af83a8c8a466544311091d760e77075783b1c94568a67076703abc248e4b4a148cca774533839dc95000ee703de03eba515d29e894f6878109da24fd09c7c3aee4dcc3f5c1f8e94a5271f08f24326328d116dc0b6f02dc02dc81d36077a07eb812081f5c8fbe47e3a291994a28a6a05898529408028baa4e9a84e651874861c470da1c390dac0daf06d5838dc1c6613cb19b30207d0bc08aae02fb0b4b8a528291917548b1319b1a541027109d350387229b81b5e0c3a430e238cc66cc4142148cca3c4537074e83a8294b1259d141609cca386d1c3e86d6036d036ac1b9f05c21d9c0ebf475dca2c85232141a304c2919141e046011df14b50ec508de076549b98b560d31c5f29260e0800847842ea2325d0b7446225aeb10cb88760433b631a10ce0191eb2a26373273a41b2e8cea03390339c0d100d7606c7036980d820d16035901749875ab0c205c5832cc15ac0c0a023f326540b248bb75a36022c81674081244ab475882912281e415c2c3c8c14c68424e6927cc698f279a0a448a4f0529844fd1a0e8d0a4339033a81b2c0da306bd926545f28323a0a44b4ff4b6d25ab02e9c48974675035cd0d74af9402930140419fe06b006b5019c819ce0b1606a90355c0da4497102b4126549350322e080085ba053d8f8e8937a16da4b560d31c1ae686ba57ca019c819ce0aba46a90355e4b9c148914a71a167d88c1827cb905226452a294c140e0a060280925b90ab40b0f05ad118292d5834c70216117505f2849943a8d0400423c217519334883f02342249810248b3f42088209c153c0ade45e50bb78200216850b4492190210c54ca42185d4852323acd9304498307671262114dc053203b123add0ec28b5f897d075c475ba1d8592c88b5f9271497e0801059c076703add92c81d7214f619315f1d02ae91ae684210339020491abe0412095abd17854d010862a6c175168d2484241d5493042ce123dc3a8cc5d40759a3b3892840f5a47b3a100511e48a4642e605ce48b7a940b037a237a91bd686f6436b036bc1b6406da06d5837481bf40e6706ff8384c0e3c38f908540e62d0b688460023a2234c11ac090b440fa289c12b6e40e927e3ade0b6453f60b64f146921e1d720802899644cbb24c512e6095b20053a1e2498a1bd10dec86d6036d0373e12d4f13c5d543ffc91ee492107f181f910fb08f4743d823db908d805b00a921135c29a645646a350a46648b23f2d1f6487a443dc211b00b6009cf0a920534d7c8d175091f2c9121d7f0c4e8755490503d723da92e7245bd437a237ad0dac0db206d58399c0e5838f9246905b00a921135c2f9c8996623ca42a10dd48db2036c077ac3b7e1eaa0f40b5640f3d482c1d7f05a802d5016b0148c8fff245a923991fc68fcb43d221ee11ec687e24a920273c2a5849968884c8d2246d3237c0f40c4d70a6dc4df9b3a123712a83137e0f5cb686278d0fff03f221f811e8e87b04a921135c2a58d46a08028a4647ff829ac14bc0a63245c81f910fc08f4743d823db92a82152c21c82118008d80dcb5c5681b5815968e060b98a1520715e207e148c89cf09c7b09603d0514f888848a464969210d81b5687a0479b23cdd1e7e86d622a12118008d80dcb053588eba3068e62091248b0f03b131a10912e913f4683a34290ce40cea06cb035ee44ac5ab02e9c2f9406472e468647c3b38911c1d8a0c388bee21b50400423c2325d1ffe47bb241491a109056485b0b5605d3869fe96da4675035cd0d748d470358035a81b0e0672067382c581aa40d572433832390c8cc8322420a1801724c88f305bd0d1a419340cae02b404a88e8ac1751192e8c6a031b0e4680ca28bb74647a16f00bc40bc710760adb829121751093c0a4f089fa341d0d088d0a4685a19c819ce0cea033b01a881aac0d8606cb0368c0d6806b006bd81aa8162c4841431b120c45dbc10010ba88c9747ff832390c8cc8320300217c068d20b3f42b4048644f268cae2e79396b0ba90c9746350e4680ca28c0a2ba104361d674615089fc617858581618903e913f630a917509042c6d53a8d0fff23e18ecb8ea331fd1243205bc05bd015b015ae43794339034981a7c0d7306c783658901246d523e1a1304875c876161c3216c9ccd411e10a448a46427104a5d139c09cf0fe9acc011d7ec6dd630a840b40ec2936e023f2d2c514b48c8a0e41210b1aac51f3d09c412974fe9acc011d7ec6dd630a90ce00ec285b223f3a10b0a7e411e1192eb058467501a200d280d530356035d81b3e0da602b4017490ca28b8b032c04ae8195c0626023f2c1598f949e1b4bb08cfaa36ac7cda1d7079ea3e1b0eb96ab01d8608008522443f8d17909c80570582808b7875fa3acd0ec285b209f08d1e03a46b5c03a75047842ea216e88d488b0b02c311dcd0d9c8d9e46cfa3689865c06720673833a819de45d406870358c1ae60d96069b81ad00ce80d2f06bd81a18227e05d2637322e2c1714062806270312c08fc84e805dbb0ed00bdc0c8e42f8075191d6ec6d50759b1df926ea345e546fa11500b2005a242320233c0eb897390a05916f545ca921a0de904006389a1d698e18841e22038fea00b3c0812485402a19af8c14890ba88c9763ae22928149e113f42e70341d0d088d0a43390339c19d40d9606d181b501af6464a46270312c7234464d176f0fff237091d4c8eaa3b2e0a448fff0f0dc717a36e91b723a6c325d189646d44328a1b311714cbfa08008478429121751192e8fff2373219c819c60d070697034d81aa406c106c5815a08dfe8d9743662366919ce0cea033b0343c1a2c06b20369035d81a3e05d245c582e2808fc865142888899d68d832fa586104ae815ac0812445902558176e8592420f0154809d005ee031b016788e18471344b70131117d689c70c290eb343ad23add203031ed04cbae3e5fd0c17518dbe0be20759a3afd0eb48eb744f781d71202631ed0b9c8401e352c10010ba88c9743232323d18d406360328a2edd0bc40bc72375a1ae919ce0cfb06ab81ac80da40570632e0b2a82e930eb516760da64829363382ea2358c1ae60d96232205d286bda402231a518548c68786e8db2291a148c9d46636aa1388252e89cf197a1fd399540ebf829121751192e8fff031210ec00c500c4e06259175087680651464722e280ba48d734339033f81a0e0d67035e0369c176e85ee05ef017c00cccc63f05a326d7414660468420f11ac11d96c3891d7f1d46475fa3acd1d6e875a43ae25ce42030101318f6864883be2408e0ba88c9747ff912988d0846850b5605d3869fe96da6235a33a81ae686ba46b50361c0ce40ce7067b8341c1aa40d5a06c511a2172340bc60625919685dbc191918d406368cfb46790a4506ce46d1219c819de0d730343044fcb6d41489192e8651633721278149e113f4683a34290ce40cea06b9836581b460d7b8ca1040042ea25ab02e9c34ff4b6d311ad176e8cea035d21788178e067e06b30339c16548d57036936a68ae30899db51c194517bc05f005c5041858c7e0b1e0304044e96c5e15a20b74464a5aeb8ba28328a199917bc323a0ba88c9743232323d17be0c6a78a706464647a2f7c16763633176f047842e922cfd1ae686ba42c8019c819ce18b8468786d76117411e10a448c97435e235ed0ce40cea06b9836581b3e05d245c582e2808fc865142888312c87ae191a08f0c3b002dd10ced65448cea0344035d81b4c05d2597d104a902a8786e1a5c34290d0c8cea0677835ec6544c3c646d1391a82ce1152c1d9d17f2161f16ea08d823ba1a0e8d0a4343219c819d40cef06cb035ec1b442f940647b0e7c647414898b58855a0587916e9085845d3449d024ec093c0a56089fa341d1a1486866163819c819d40cef067d036580d600d7b06d104ad45f280c8f46472c0e0873e45d422ea912503a8c8eb343b0a2d7c68f0152488f33ecc08010fff8b990fff2122111d02d58174e17ca1172d252e3b2e1ffe0ecb4759a1d8516be34780a96054906d0c11ad44cba3add3b7e2bc10eb90baa48d6af1344cbd16d8227e363c4b562f9482ea2341d1a14867206750352c0ce80d7b0b640be51a67429198ac284e2052f0298c8ad4842c052322ea91ffe0ebf42d8010d810d40866096923acd1d968dab46d721b611b668db644e70272c3fa6b300436b036bc1b6406da06db8c1611bfc0e16070d837181c0e0e2b038e01c440dfc07180725833a815a40d0a06bb0367c227e330c197a313c10c480554227582b1d0ec2858c054ba16e817b405d244f5a2e1c11c6169a8ad085b01d7f0fff0a6d83afd26a83b2e148c8fff04e78ecb875fa16c01ffe45504969236ad0db08db6436b036c81b6e0e5607350392c247c3b2e1a14abb96ac744d707ff852c0765c15a08374204a0b500b5a02d61138108584506229e114f888848fff021b04b49248e3d1e1f6484360f4904c12287875191d9c1364475fa4b491b568dae436c236cd1b6c86d606d7836c80db40db706e581c201cac0e070375039a80dfc0e4b08540401c8a30451e44cf43ea83ad2c16119d40d0a0350044fe28a4291908c015bc452db8f2875ba2c4c7fee90490517c4f0829121390138e0fff075fa3b2d1d9c0eb64a7c075a85232751913960ebf47670219825a48dab46d721b611b6c86d606d7836c81b6e0e1b06e3038ac0e220e4b0569113ac9b24274c6b6eb41d42360190427e423c91754855405898d775151e05e0461581611160c8936113514db89a70a46626d2273c0f48138f0f3d44d849aa0fb28a5ac44283922489e12c454e1117eda8a897a0a466265a29ac84b00fff0765a4e3c75fd131884b00fff0765a52c075fc291914dc0a5f029905b141ffe0ecb49630ebf823037c18200a2ea90c988fff0311031181fc68fb243f1254b00aa80b1302b221520103e88d705a7238dd0e3886d606d78372c1ba64b42192e85ba2220244fd1a0e8d0a4343219c819d40cef06b98ca89878cc32646d102e8918960cc724b10522464ba2c3c0b740a7b10b422c9914a60d634359219c819ce0d6f035e0364c0d9c06a6035d0365c5f2835db05d12323915748cc702e422a6c31d511cc132e899643d5211b222342c3e239511a8eee416e83d80174e17ca3630984aac1cc189c323e0b74d8c21b5694d3436b0235c08d40dcb089488ef82912286c09c9117e17fd0fc216b40bfe21f8af1f919c68ce643390339c1b2c1d0c0647aaf0487c2323a2b8e35da0b58062802dd07b002e9c064645d3a35cd0d7486720673c4098a699dbf8523228480a0c3cde16b43afe2e9caf060b590e3a15a60ebf475d01005148c85d44f5e8788c779619390763039d80eb0076603af03add0ec80eae03ad23b3d0c180bfe05ad030e90e588db206e710e4173160a6203ae2556c57c62bc1440fa36591b2e8d9a420f019c819ce06760671834b80d780d3306a30353c78fc352d42b022eacbb04291914d44f960d9c06d287530dcb46e721b581b640e46073381cb0200e408e08028baa42d80536c84b010ee02b322b390aac097e42f02379d1524639684ac1d5a8102897e6bac3c7e81253ff761f3a34f90ce4d3361626399a871505b229f90522450d825387fee9cfb66bf0a1e0ca30ce6433a233b919ce0cea067781b281b3e0d7e1c838c7385bb43d5822a19168200217510d440d6306b98368c6a0685d2465b22cec0b248b27441702f2c15ac2a1e1af70cc20d9c8d9f4339033a81b2c0d7b865f04005ab2a2dd8196c8b2742c92302c08242a1e3a4b0c62189e062602ea2325d0c6c0c6a370505ba0625c33ba1c5c399823c216f044ce9d360a84164a0a4485d4464bae41c18dc0c6b05dba19450b780a1e72d905d461c68c97a1cc109111ffe43230ea343961d7f073e07694244873b4392864ba36592dc21b321d5d09127234ca8a16be139584a705ba868b0c6e0635b91685878ebfa1c3a4b4963da1d6a867a1d8a869c8eae03b0a2e6815ae4379433910df1315685b2731f05b21cc790d9c3ad411e10ba88c97468381a901abe0d670367011f9162c065160c0031a83170906142d0a17c8119c2a9a0ba88baa464ba346c1a4c0d8f06cb040b4696286360635019451b3e8cea06bd8d5bd176e842c02f0875ac3a6a13e102f02187117dc159a2dd61e1b075705d3863e096da4647235cd226ce46a174e8d7346bb219c819d406bc03660786db18416c03ad676e6192ec32e0328a31a8171405d246b9a35d90ce40cea035e01b303c36323a0d9c8d9f4339033a81b2c0d7b21932786d748417511af635c6654542561d5738fc191d04014f1187890842e1260056721599132c8a8e3b1d0644217710bda18a44fa1b62d0c29861c0eb20ed1039dc1d5e78c60802c2f017553c55615c4100829123ac884ac893b024f0294c14ac42bc475fa3ab81cec0eba023c21d601d8c076403b301d78858e11fa78fc7a521d6442eb217890afd1d5f0ad2853459fa14ee053c78990b0b215b82c4e174c3ac81d7cf07a0a448eb2212b214b014a60a56215e259f81d7e8e7603b301d781d5c0478464bb0b2c859c0eba089fa2dac0b6c079005d1235cd3e2c86720671bc7e864ba327c0ca044fe1a148cea033a01d6214dc341d1a14867206750346c1a96067406bdc2ad9d24a2d4c16ae1f7a1d5e0e770759a3afa10ac62b5e3f50a681d5e0eb202913095914a60a5605b1039dc1d7d0aae78fc40963e813a26075d01d601cec0eae076301d781d7e8761489fa2d5c1a148cea033a10a6c842a3ace78fcaeba0a448b5e0759109591274093b024f0294c14ac0eaf073b90a301d7c33851d6704c12134a15680ebc0e7607570291984ce8d074685219c819d40d1b033a035ec84e8344b03ac01d900ecc4262213203add84c21d6a08028baa453b829e81e2e0f9e03e91098884c807ac612107a6875f0e89875fc11e11d8c0eba08fd06741e3f26a19e3f335b85133b0585232139a12e429191394ce3e2584265a104e204a1b560dd273170e4649c991098523233881d7d08c62a6023ca69e6b60a455da49e5153c06ce43682fb440ce4067606ab035cc0d540a7b68d134c71e3f40c0852323178144c046002cd238c91c668e36436b036bc1b6e0dfa0709039880e04d08619c6b6410ce90eca20bd23b1e116cd17823f42ea90c98c21943108329c1d5407810589829190a140b670b1221cc10dac0dab06e93c41a04a0ba7823c211f911969dfa1d760e77842706f44a58b4e085232273de8742c4c1d5ee70a080084784291307c06a06b4ff46b9a1ae983de0cea03390339c1ad40d0703488343c1a4e06d204cd106fc8334047e440922e2c1196083e021089df90b4085240daea237d0b20c30a8384148a0800847846b9a1ae90ce40ce70683835481a1e0d5702b4106fc8374047e440922e2c1196083e837d0400423c2d3fd2db48cea06b9a1ae91acc067206738341c0d220d2a06ab83628099841b80409220f8107e042020e28237d08ad07060a448a52029209b2829541b3823f22e2e0df421fdae2c11e10a44847e428d277e8200210460c0c10010ba88c9747ff810460c3c10010a448cdb03370292c0a5012794367236790ce40ce706b98344c83428b9b13c9aa37d08acd32208008ba34964a232c125688df441f34918200211e10a4484110209020986b8a047e44658237d14a4052609a10a9715950400441f02249102488cb020908df82090209c15c48b2a45e511ab8b5a05688413856e823c21489192e8b7a2bd913534800b5b8a04c1043d0b504165075703abc3a4a0ebb076703b1e0b5c100511de88ee445f8235c40fc1d981d7ec0dd075d01d901cece75e0800847842912291909c40a6b052f0298c14ce09ce04e78272c827a880f02040226c089c089f073d03b7c1de40ef6077f03bfc1dcc8eeb43b523b5d16a640dd07772d12c760a0eda450d81408129c04ec55cf28adc69941d981d8c0ebf45a983b1c1d740eaf208e839d8252e8522606e81d908240075e2041239f80f1c8f1f5cc22d12c0e60bb05036b01e191bf40e0602810274e08ac3c4c0f743c271e970ea7079783e281f460fde03d221ea181baf0ee1e3e8f0b43c323c296856143b1e1f40ee207fa10b0252e0ece075d83b1c3a4a4104076b0d1b479fd040468da074a6c1740f00eed0d9f7d0f0ebf4757039d8252e0ec7075d903d916160b0f60a51d251a9403aec1d668ece0757c0ef85b33d08873bb60b83b203ae81d8e0758205283aec1d5e0ebf423c2291981b084e205338273881ba40dc423e21698216409983af01d981cec0ec6810740bf2063a3b380ebc07660757039d878fc8ce3433a219c819d40d7306850367c3caa1ec33fa90eae076701d981cec075e076307f55816c148a81640eae0291239d80ebc0766076307ba1816a7af661869ec0052b87861b1e41d780ecc0eae073b0f1f919c686744339033a81ae60d0a06cf8795598642c2c1d760eaf075fa2919161e0b0e164a210b01d9c1fd445338d1b43b0c2c6c1d9d020216160b0f6bb90ba645bb105da040902143d7a2c941e3e8f8e869e686bc46bda19c819d40d73068520748587829edf7541d607876cc02161c7a52148cbfae4271029ac14bc0a63053382738139e09cb075fa2d5c1d8e0eba075701d981cec0ec603b2014890ba88c9743262fec916160b0e058783acd0ec0875a475b239dc1d760eaf03ac01d785762842e02160f1f9156e0ab602ae0338d19cc86744675a33b96a3606720673833a80cec0cef03b1234c81a7c0d7306bf8368c0cf80d130695834dc0d6806c2036a034281b3e069806bf049e480148e464723a1c910dac0daf06d901cc01cdc073a0735100547fea8cab4302030c80cc4065145bb014400ba48cb645c38189018a40c5303362a444176e84e8063381d71096c0500028c09ee82912325d0cac0c160328a2e28146c05d25ffb82dcc314a3ade0a4485d445d52325d7f903ff5432b0194517140a3602e922dcc7fee0eb75d2623078185606665fe505e082912140934a411e10a448c975feea2e1c17140b8b0f8c0194526ea047e5ff38981c27de1d720a448c1e1301040d81d6e89d202810253818a608b209dd047842ea2325d0c9885d245bb82dd808fc865153460198819568e67436b0395818668c1e0c46219990bc20638176f05d445d52325d0c988604060b0304c0bc085ee05dba12a017a486240629019450cc40b8a0655a17491cce858e036b32f99e3e81d600ebc3c916a493d5d42d403b1dfd4c2a687dfa2aee7f383afe1ba486ea436b036c80de806d8039212c3837a237ad0dac0db2072312cc9f80a2c2c161e0b0e03b303ab81cec3f92164a03aed829415701d740ec603af01d90148cbf084260810c0085c0e77075d814281d5e0522452321d8177960758104fa8b283b7699391e3f239591cae8ce34673219d10dac0daf03390339c19d40de606f7837dc1cce0e7306ed037881bec0706070b838981cde0cf306870346c1ae6067c0689834ac1a14069206cf849e47e5a3f5244e3862ad1d6c860c030c3c63823c229197e5e0442026601d690c183f3b075bafd1014de8a1a0a3b29a31cc9c11e111e485224523228bc14b6147659f781438b42c23c9148cbc3905130224c67de0a6f4485a28f814760eb64812875c84cf0266df95414890a0405004e81047842912fc741d6ebc39023f2287c28ec8a2f1dec01d710a303c2d1d6d047842912291913ac0a1b04a7051d909888a2f13460259c14de847e5a2b8121816ee0eb6451721749146c065651bf0eb345232284c1d760e7707578f8dc3b043aec1d5efbfa69b010021ceefbee0b740a7b7d6d3edb073b01d907dd0075e075701d600ecc0eb35f7603ae80a44a142452b8f15504fcf1f91d74f1f67c741ec03c35077803c803e5c1fa61e5543d0a35cd1aec867206750338c0d780d4e7ab90a4642608284c11bc3539076301d987b060764075d3ecb82ea23ffc0bc40bb74afb0bff820908b38200211e17d748438021d0fb107c6e3a4a0b740a7b02b7235591aae8672067381b380d74127932633c7d1f1d02bc87c6efa360800852242ea2325d1ffe1dbd42e202a681ae686ba5a7402ae90ce40ce706ad0359c1b160d9303670343c1aae06b2036401b4824f23c900409220fc107c0b46457b2331817be0c274328a2edd18e48c5202f10146044ce9dfa7ca4842c1efc216e814f61ec07d0d127969ff075e020021751192e864c43b121d607cb886720683835481ace06ce02b4049e43d8696bd435d2181019ce0d5702b72f30008220997440921bd11bd68a9f041f81b581b640aba473381cb00bc4061a45dba30b817be0cab500c8b468200214891a1c0d731a81a2e8d0cdc05281e80af40d3c9c17517c780760453d87b001576856042f8017510ec487581b0522edd24f285e2036721b410ce4067606ab035cc0d54d1a20800bdfa0ba90d4b4a51114f891eb9698200a2ea90c988b121ab68d3783b76be1a472b2395d086806d606d7846b5132e8e460733838980e5c095b041d820dc12bc05e05cbb02fc8487e957a465da10a8200a23c91624356d1a6f0c8b83b76b37718140788c1cac8e574b3a0207d0dac0daf08d6a265d10a60e460733836fc1b8e0e17071301cb83a3a1f011172ae5d8118eae1e313f0a7205398abb821601d810800847842ea2325d0ec4875803af0f729153405c41b310d3a07b968d73435d235d90ce40ce70675035481ab40d67036701ac819e40acf08b1215e9107c086242a00104815748bde1ec4a2f1816548b7705bb011f90ca2849106630b469e7585228200214890ba88fff0f5e8d5806ada1dbb59bb846b5132e8e56472ba1d6912ce04a6036b036bc1bcc0e4606f107770671e1dbf075ba3ad90eb88a1b04e3027fc0a303d8b466d819b824f286ce46cf2367d0ce40ce70675034980d880d2b0363035ec7b288bab02f08309812cc89b74208020f8409410010ba88fff060782edd09a485ee020884fa4260414892b86d40e1ffe3662055d22ffd1b0cb6601b0f0400423c21489089c089e044f8114011f40ef61e8b81dd1162435601ab6876ed66ee167408d6a265d1cac8ed744b3812980dac0e460eee0ce3c3b7e0eda43b621db9143609ff028c013b128f813da1abeb6410d610ec67ab51e4c1e3f34f39e8c22c2c7aac8b571d7f0766075fa2c3c161c0ec77aa10852160f0a46428503aec7a360e771e8d210b0156e0ab60759a10c0085c3d40477524ed127a076ee0800876043ac01d781d740e7603b203ab878ae3bcb04092d3783b7687624671a33990ce88c96432521cb10ce40ce706750189018ce0db206b181ad01a140d9f06e7023bd11dc8454023202ca93d782d1a0982c14a5928079c6f8707667a2305ba053d885a1164c9279489b0d638757074947a1af26e6888f37e7a0a8eaf0763839dc1d76d11211e489060483bcdc876383aede704d1b00842204a0a4485d447ff819b824f286ce4368219c80cec0d4b06ab035cc0d8806aa055d22e8d68d0856813c9a17880c10887f0add34f84f3d2336c1b3c86d04673819d81ab606b4036301aa9e554f371e694d9c8235abcce132f13b45b390372d0dd091ad44cba1b581b6e0e4607333cc19b39046b5132e8e770200ad9d079828730473321b581b6e0dab06e901ba0215008ef5e2808ee99c48baa820021751192e85ba053d82b6d0adc8411040921078107e0a9f055d21788176e85ee05ef84060168c875a45c503038328c11e10ba88fff054d017103bee0ba3456784b2522c4857a424881120168c8be3184f3c7342160f1ec1cec075e075d03afd0ec83c7d03ac0f1f8759c100108f0852242ea2325d08240411059522b89195c0bc61091a1945176eb995060f818e0344e11fa612c10020ce89ebe69eb0a4645ab82d480f780ee703a403eb868f83eae78d68b5703de03b9c1f5c0faf07bb83a3de0fc3b1c0ebc0764075d839d81d740ebf43ac3c619b622296db6ac14891d66a1dd4f4a0295c69ea3c5503b12f15d3d80d82a0ec09ebd41cf34ff5236b50e8328ad1ac5dbc48a5b434214c8dcc265d132c84ae69d7064c4563a386d1c3c8e1f436b036c80db40e67039601cc8ec2442a1cf44f0f83a74f0f6247a49823be217393bf104c1784f0e2b160f08f245232325d0c98849005c58242d0ba48a2711e202dd855d432ae08f088f24291228bc146439736ab93a0f1dde03ac81d9e8ece0ea32291919c4f0660b50f02a1d940eaf073b8d991744ce65277fa8b0b05898f01c78260ebb781b0f5f47d727ba116ae05a819ae8fbe9e0483b2877d8f02273ae3afe0b501ee81d7f0a46474701dc81eec0f9b03d621f213dd085a805abbbfb875d83b29dfac2d4c0f94bb1e47cb214c814d6dd7677cc0ebe1df8a1569d44cef6d77d88f5f59ae8ea887d743afd778a8b570757839dc67681d860b500b6705b302d8877b687c843e523e5961863bc61a8eb51c875fa84216186ef1a148cb22e116509cc514de8c2b028a270c8479229191ba40dde0485a28ed5ca4291914d6ef1e148c8a6e0c9c90a885872b829b7e89a8519d40d0a0350035b81ae40d7606cfbbbb89ff8a4687ff8ee41774e0ecb4523233881f4e0fda03ab01ec91f1c07f0078303f9877243ba347e322d4c08c0370e0fcd0a4647ff81e5919c41e6a0a44b0c31dcd8cc3014b4bb56050f81440c164c30c77308b0b76ad0478464ba813c3cf40ba64665a1fc85ab8e61d039c3b3d755e0eb747ff8ee191e4c0f9b07e92cd747544e82208f08522452322ea9192e864c47ff8ed3d145e0a5b052f0297c14b4bb29050f8144008fc865145c78edad177c0bbf062383f8d7410937e05ab87e28200a2ea91ffe3b551db0a252c1cfe079649bf0ed6878f43ffc1d9684015dae2206dd6c4ec7d763c8b5718618daac174c8b0e4dc70401447921038103c045102293b458200a23c975543b4442070207808a20452077d01e04748423ae08f088f245d5219311ffe3b131d81a12040920047e5d948ec91177c0bbf031083f8d7410962445a982d5c1ccc8fcb43f1236dc08d40460037408eb85d5219311ffe0bbb02ef3ae987ff83ac81d96bb171d8f0d0b9d044100517548a77053d02058177426bb0f950b5705bb8c30c73042e9e148c8a630767039dc1d940eb207ff83b2d1d7c3a085d2102d5c2cfc8761462f01181bba423c9148c8baa43262ebdd0c420eaa0b1221cc168ac86d60513abc28200a2ea975dc894a04a5839fc1e54040c1d2d3a8785d5219311ffe3ae245dd81808180c07ee5d042186916ae3a3a0e590401452323ffc75800a6f428a0289c75a2881b03a921028102e3a0845a982d5c1d2cb4290e95040144792242d1ba486ea46eba1b581b640db7039801c900e6c0c964eaca277813c4081a750f0fff03842384d0dac0db207338398c29c6396f1d25a3a380fa08f9643e522d486a38b0c373050fff078b03dd80f8893f974150a464299029ac127e04a0075783b1c1d76ea8616ae3efa1754864c5d4e218841d54e95e1d940e77047922ea90c98890b5a2b0e9682d8a0dd74325232591b6e062e039b032ad18ec0eb2075f05e08ea323ac9d2b429190c98ba7146e92374d1bae86d606d7836dc1b9607080398037280e6c0a6f43252325929c60cab44f1818f008dc23ae11e48a464485a289c11e4864c4485a22ec09e48dfe46ffa1b581b5e06e4073381b981cc414e30475a1929192c846e462d144985232145018b434562c490ebe1d298ecf82c51e2385232142819c40ec7073b83aec748e3afe18b4d7da1c8c0e673ab30faa45a90fab85b38e8ec74868781746f0eaf744f0dcb437421b581b6e0e46073383998eacc2c4dcd6436c81f7e8e6372df0401447922ea90c98862107b1a58910e608e66436b036dc1b560dd2037404b482150e84e74463ade148cb6664535b99685899e438725ae8791b6e0db625a504014479239190e488e4b436b036c81b6e0dcb0375036d811dc88ef445d822f88e44148913ac0502076383aedd03c1ef916ae398743bb0fff0765a3b281d7c0eb21cf4a2c2c1d9c0ecf4523233880a140eaf05232da9d0ab41ee845ab816a073ae8a6b052f0272c2cfc8761473b8d6dd6896063e02363753876739e685b384b48eb643abc1cee39d65cf08e70875fc15686dfa0b0f1cc3a2d5c0b5039d045232272c4b767f4e6e74291a738439cb075fa87750b500b57052323b3d0ec28ce2028533618523214d814ce0ebf4767ad47d0b500b5719ae076185232e6f81d9e8ce26bc30a464535814d814ce0ecf45b3862486ae292d246d5a36d922c206d606db839580e600e4b0b110c33852322ea90c988602060303be80fe08ce20285030cd1cac872c436b036c81b560dd20969042a0c46c291914d40a6e0c4910078b01b51b8457976c85a90762823f222c9cbf4291919c4750e63da12d2091484f84e91c23c9148c85062e7f05aa0ec50b0b058702c3d343c43912b46d4426d56d77219d40d5e07ff976782912143915a42ea9159c856642a312e28675035782c442ea918260c1669c3047e4226120f833625f4830e4291918bc0508192d0c0a196d064645e30c8e8ea2a39590e5886d606d91468820021751192e96da5a7fa35cd0d748cea03390339c19e4067e06a381ac01ad40d9206a901b381a1e0d57036902c587262393f064721919420cb4b145e3032b816f40bb75a65ad1a40822082702b40570820021751192e8c6a031b0e4680ca28bb74647a16f018140bc7057121045a65c14890ba88c975c918841918d406360328a2edd0b780a1e257505d4435e0d359c8f41001115608df4bb6020fc431c357c162c41860b780cae15b705d4464ba31a80c6c065146250bb79b5ea1af11af68d7e4339033a819de0680721732a8296b0d0a067736c583402d34c340c17516056325e1c3694b1253f0a6f45232193113d684f24631062902754325d174e91e1174d10074733a39a90dac0db2037a01c90eee43ffc715a38ea436c236c81cd438ae48038ecb8200a23c9148c864c4969048a4272a08ef48568372d0dcc86d606d7837e81c0c0e3706ed037fc1c6638ae42980e2f871880cab46678333871828b4b446b811a808d8081f4485a13a809e489e7441b82cada4841931196e065c166f064c4667833385a7c10051754864c4547815200bc0881f446b8e2bc09d409e746310165819568ccf0b4d064152d1389970df05561c5384b48245208ef4dab383f85d5236ad1b6c952c436b036dc0ac40dcb07190392c11d685e045a38318c2cd4e2286f9237cc4969221a81b569912436b0788c63da0e1b07298d2cc158e8a8f379904014523216287046152c09ca823bd27c210ad06e5a1b991b9c8acb436b036bc1b64054806fd038dc1bb40dff0719839bc1c26081f4537a235dc26c1005148c8fff03f70dff5704612290a9604e5411de93e108568372d0dcc8dce436b036bc1b640dfa071b837681bfe0e3307378384c14deb8381c1f8e13511ae046c040fa13a83b2a2b2e11e4864c5c17032ad18c4269104f5a2d3d126e090b42e004ce56920b3ea6f9b040145d521558155c05e0440fa318c9e742ea90c988a8b1c158e0c01956b3ee49b4382e863102df859bc193119ae0cd3169f040144792235c08d4081f4485a2dfc110cd242148c8baa432624b4910cc04360563036ad1b5c86d846d9a36d90dac0daf06d901b681b6e0dcb06ff01c201bce07280375039a80dfc0e4b0475a56f108d804ea04f3a318818c60cab42f0228fc19ac0cd3271508f2452322ea90c98b7cc496922198086c0dab46d721b611b668db6436b036bc1b6406da06db8372c0dd806f006ff01c201b8c0e2b037501c441cd406fe0725823ad2b78846a02360242d09d404f244f3a318818c60cab42f02d3a5147e0cd602ab06024113452b2134ed2d62452152c09f092b2821b05f6868f0152c09f085cd4e91cb2501e8cc14a148c893a052f824fc094010a84b62837491ba686ea46eba1b581b5e0db206db8372c1bfc0e56039d01b601bf607361bc5011d9085812d20b3a0de7916160ecf4759a3afd161c0b5a0587ac94829123ffc1d968eca0763039d81d740764075701d980ebc07580767a3acd1d7e8cde05ff02d686c781ebd645d0baa432623ffc11ae046c18c1a13a809e489e744b1031886ef686020603018683f742ea90c9885e04655a31f81ffe303d1d9704014475a23bd11ae376b436b036ec1bfc2a9410dd040146d5837e8103e88361a1a237fd0e048daf06db839881c6c0c9342d2059a85232297c2150b45606e921ba90dac0db206ff037edb9fc23ad08bc257e436b036ec0e6004014236018f8282488eb4649a22fc165c086e442782138169c89fb596d0e3a823003178192689e7431f04ea8285342e84792291914cc0a6a05370401d27ca8e67439a239a90e6c86d606d7836c81b6e0dcb03760377c1c56071c072f81b601bae371f1b6d844ecb59c100511e48a46422f022fc11c6090b440fa2e4c1096055817c622c2921d00b4f451d830ac32141005148c8a6605370401d27ca8e67473525acd0dac0db2046b8372c1bfc06d806fd8d0d040fc10010a4485d44525814a024f29cca0a3b01b391b3e86d04339033a80cec068a06a5835ec4d42335b0f0c02639098ca6c845cf8db85105e04aa0f9d855e820021751102489564425017a02af42dfda0f4100516be14cb4b3d8d0dc40fc29191754864c430c028fc579e8cab422207be55d2a18960330a26b917b40a96463104b285ab349384792291914de8a2a0485a113057e213860ba88c9757d98323d191c8636063502edd1894065143672367d1b4486720675033bc0d00067469290b0b1b53a15681d7cd98e16263afe2b8c2267057121050459c10051754b67d04cba265923e83692436b036ac1bcc338f0edf8207d0980883b05f98acb85232372c1c640e3e0477a42a10940093f03752c60d1b640e2f272304601b3e877711b5686d8436b036c81b9606ea6cef06f4437b21b580db40dd206e7842a0477c3afd0b141d820e489227282d06f446f5a1bd90dac0db2036d039181cce072c03990428c2c44186a148c960368f91d420ec30b126cb50d4b46a7219c819d40d766bbf1755055fa1539a96c1001148c85d45b0d03afd6c9684a104a303c6d6bfe1ec01a6a85701142435f86c331ee80f5ea7b006c78af9409fe03ac86bfed8660d788d7b4339033a81ae60d0a06cf9e7a82ea27b00698e1ed805d3a2e992e26867206a59ed182ea21508178c164a2e98658618d40c8e4200211e10a4485d4464ba3ffc0ca28c6a0323231380c00855105ef02d1915ec98b8421101244146c224a6a503afe1d7e87580f7383b3d1d66b53903b125b9069feb50e467501ac06c16b6086a3134980ec3114f1a8c34f382ea229ec15768a9a054d85f10176e8bc641f50976235b0a46467135f9828c0c13514b49e275f290ecf4f5ea5c8c75fc30582a7430ce0b6005546b5135c36b2d0c9742c921749164c8c8a05c5011500ca2847446cf2119019ce06b40b450b2642c9218a0459c29190a14d58a161cd44a18d419460b5c4b4e161cb252192e8c8f46472312ca7fc312d3c9c1751192e8ce3433a233b90ce40cea0677836581b3e0d7e0f0d8323d191c8c4e0625af9786270bb782912115915ac2a2c0aa835af158f0a4645350401d1cce8e6a436b036c80db075066b6410061d6c875a43b201d7128763ade0acc8ace455712ae870da1c391c3c86d606d7836c81c8c4d3a1754989209b124b491b568dae46db21b581b5e0db7070d839580e740e4b0563a4d000a8c105018670a8b1aac2d61910d412d246d5a36cd0dac06da06df038c80e30088a570f02c6816fe2cca1754864c4545816c86ab098920969236ad1b6c86d606db8386c0e240e56072582b1d69480aaa0655a1781182663023ad64c220b644c260a448a0768cb06f45a6e0deb85d5216c815160ac74ad122aa8841c786cdd6416c0a5ac786d81c478c516ce768a1b56a2a6436b030ace66c186009c096140c3905b026c505b209f0875ac986cd501aa942a2cf13452c472b478903b768e56472ba1cb13be206d606d7836c81c8c0de206f5846b5132e9dc3093f82599151c2b2a2f8c8e56439621b581b640e4606f598999a9a8a468253076fc12ce522e16c4d1f6148c8957051305f990dac0dab06e917f682002175110248bb757ca1e768523213880a6c0eb2052327519139e0eba03af03af842823ace41b8148a229e81c616c4d1ba132e9d1d132d05d44f60029ec2d7a8abb42f134d6868381b38f3d4193116bc4272080085d45a7e8d3fd0ac08abf467502a78153e067406bd9e5885d3a2e9916ec0b774f270d0a06bb205086a5a35390ce40cea0683a05a85d3a2e990b8cd3aa0ce8900840f3040042ea21581157e8540053f820490aa02ede09741782171c4b26607210061a0e86864339033bc1ae60da2093c8ba6921f85e0837a24aa46f5c1cc11cc686d606d90399c0e58c0f210be085b102505f0176f0d1b468f219c819d40d070367035d8f61c5dbc5dbc313c0c4cc1de080088124af5020fc46fc338d0ce886720675035cc1a140d9f3d8714b10de90f976959074e023c2148911f60ea60755a3a3d1d248cde2e4706e006ed933786318318830741751191c86464bd682f1862b41de00f200fce07e981fb13caa87d64bb18fb685bf03058abd423c9148c864c452d8297c0a3c0a3b0655a242d182cba5616ccd1ca16160b0f16c1303a8343011c168b6238a0824204a08c4247e1d7e8b5705a982d6869028a4646710401d0fcc8fc6473524f951b6406d82ce90a465a3c81f791f8cb4441a258d0f10a64d13e68e43b3e1c96922946db836d8b3a459d11624788e6888509e245215240a9612c39a25b43c85b31427843f14bb86050314865b418d8b9dc2d480b741df72cf905d44f0d8577d65448c8e426322f3d5cac148910fe0a1f12270400423c2749039d411fa0c3026fa148c87304731a1b581b640dd2070996be85232297c215096c527510dcb437421b581b6e0e46073383998892c59d11b5686d846db21b581b640db7072b161189ab023b911ae1109089191258200a1068106426ba08028833020d023ad09e4846c09d50b5705a9839dda11c18f808d813f227ba10e44a13a1cc90db406de10dd0ec619cbb41a862f011804d22324e08bcd07208d88b1e080295a0123f0a4643262cfc91c8c8e474392239293b6a86d606d7836c80db40708072b0396c0e600e0f038e01ba81cd40718064b2192967e607de42c6042a029860c77031f0538c18cc865e065d029bd0c3486180290a11a889744f743b14ce7c0ec493a867d1189648b908f24523214800a3c573e29cc08c6166f337c085407bdc0ec290e449030509d0e608e624731a1b581b5e0db206ef037bc1bf40e060733837d81bfe0e1319d001338675e18ab19dd0274c0ebc07580759a14891d6c875a59da03add4d42943b050d833a80eb886a006cf811b00c7c1279134304fc8523231782b78846010a00296ca6e414890a00050203ae2850075bc10053c2814ba0200a23c9148c9e14040fa109811d6845e02300242d28cc8a5b5f1906183cad0dab436c248c40dac0db203ef21cc01cd44496670c915819c8a1c911b6406ea670913a8085433828200a2ea9132c899744b9012e093dc32590c948bf2259507de4918b37d8854059d0a0b459d02996935606e5a43bcf78c59d0a13c2c483b76b3610eda87bdc3ef41830080288f2458908ac43b76b36a167fa788c088808870485a4a816ad42c4859fe84440443ad2485d522f4c0bd451ea159c8548630f0ec7075d9d32869781a68a26c118198443b1d9aac10010ba89e180b12826393480131a0a44b302091883abc661433174260814081d740e76075701d901d8c076603af01d601d7e875a4c558286c129c333a489fa509d1a14842c067526a1829122919192eb3144b3f24330284e842c1350a33a80d24069403500367c1b4c1279052d2cc7913961fd352dda9325146c136e043f8194561848cae205b0c3a4fea2181009a49f02443f893244cd429191d6689cf3a65331242161422998501d780eb00ebf50b4ac30d97ec2c2c3d867af61cee12d2284308f2432622db80b700f5f462f1fee852322738f0242919139c1d6a2254174a161c9bee152e8daf1c2f32f70a45073012f98b3f82888899d15b4244e63e08b0b05878161863b432a01951233a81a14069406bb0367c1b4c32a74f0da1af10ce40d9603232319c1d7c0eb2076383aec1cee0eaf65b30db71c17047845232325d3a8c8ece076503afd0ec2b27c5954229ac14bc0a630533827380eb4b23118f521d890b780b7a02b602b5c0ca2847e4816831ac09200eb743ae221a80802b2b2436b036ac1c0c081f446d821384fdc23c91b7c06ec022304b490db08db203750242d08c45a2a644a4b4a191eb0ba1108826396160131a1af606cc63dd0400464ba3ffc0b7426934f0da2fdc17f606bc46bd235ed0d7c8d7e4c70019c819ce0cea033b033bc0d140d3e06b1835cc1b2c0da3069581b180d940d0a03490367c1ac40cee02e92191963d4c792148cb26a45358299c139c0ebf43ad2c16119d40d7606cf8369863d485ba03b0ac8c40ec485ae26c50ebf5911a104064c807615912b23a82002325d1ffe05ba0dd62786d17ee0bfb035e235e91af68d7e4c70019c819ce0cea067781a281a7c0d6306b9836581b460d2b035c01b181a14069206cf833b80ba4864658f502049198e04cc04b503098130e84da4cee22ced827c29190a9005b20f13274d41c3693e1436b029a8ae6411e1192eb21b0eb50dd243752375d0dac0db206db839580e4807362e7b06d84b09123d823c2325d64140761589e01d896330899e182c233a81a140d7606cf8369863d485bc05bd04db80ca2847e4635073250c8c9e1b4bb08d968200210050b741bac4f0da1af11af686be46bf219c819d4067606778358c1ae60d9606d18367c1ac40cee03232c7a8617e075a44092c7b4e6645d382d581e1b191f06d84b09172c89b29d2382912325d61d030c202e92c44032341330198e30bf0613020493dd4096a031d2261d1676677208008522464ba10b062768402021802098104e041118c08c6c13c368bf7026101af11af48d7b43390339c19d40d7306cb019f01a5606c603490367c0c8c84cc18da27c60112685d2428d016f013668cc60ca3052247ff826c9619c136a0a448c974647a36591b2e86cc4ba7219c819ce0cea067b81a441a5406bc036701b001aec04cc186522f4915ae0c0a02e92c334328c3abc1d7c076142d9029191d9c0eca03ad274d4139c3187470da4f850dac0a6a07230399c811c10050acc930d455590028200a42c44794c5e83c3630ca4647a18181b2e968317a50c97435e235ed0d7c96ac4339033a80cec0b0b06930358c1ae60d9606d18367c1ac40646585f8c3a10b780ad70328a40b418d60c6a073b83ac81d8e0a4647ff8c53c0efc07c403e801f610f608f6e43f221f810b64055405050536c2b34c5150f788f5647b323df90f7c85b209aa211802082551a1d5e0ebf452323af80eb8876143b1216c80a0c54e60b5c52d60800852242ea2325d621e1e1b0647a36591b2e86cc46cd25d390ce40ce70675019d819c60d07068901a441a540d2e06af8359c1b1606ce068b034cc0da40d76068f820490840083f041f010840988b0ec186b01749176eb0e55861062b0db6c1001192e8fff035e235e91af68d7e4b56219c819ce0cea0677835cc1b2c0da30689834ac0d8c0d0a03490367c19dc0c8f43232204917ee04c2041f820f861d805d258740331c09980c2609b5047845cd02de826dc9d5a192e85d2586111e08291217510998095649f5a9bd1204a0a4705f1827485f0089db5826222c8162c168a0a4485d447ff82eac095004cc09f5a9bd1146c309a19941f18051b09b682ea2786c176e8c8f44b58366930181312161e7c220a44851006070cb682dd02a180b2485d2459d8b178200236591b348672033b0338c1a3e098e4263212a8efcc10010ba88c9744b5825a8176e86bc46bda35f90ce40cea0677835581b1e0d9606a9833b8191e8568040922548105e082a062b216f0195c15c2085c60f608f0852242ea2325d1ffe30730647a323918963077433901ab81ae6305542c40331c174e86514964a36791b3e851a024a0339c19d40d2b06bd82edd12d60be3136f05d4464ba1af00d9cbe5e1ffe0d964366219c819d40d070367035781aec058840e70c974671a19d10ce40cea069f035ac1ae60d9606cf8323d191c8c4a06270194544cc0cc70ba50d7b0f0d9cd293709cdb87ff81ab81ae65da25b040ebe6077082f09a50478424a05c897c3052282912325d1b2c86cc57c5abe010ce40cea051b014681ade06ce06bb0172060521946185c59fe3b7019321cee302a1d67041a12c705d4464ba341d1a1486864339033a819de0d9606bd83688191c8c8f43132f988757b02185bd85d286e5a37390dac0db207230399c0e585cf60a448baa43262be551d9c0eba073b03ab80ec80ec603b301d780ec0875803ad2b6c818260c1618052336819bc123d18018ecf852322ea90c98aff10767a3388247a1e21472b2395d0e5886d606d7836c81c8c0e6703970398c0bc08cab463b0be692ce81e360ef20c668291229190ba8afaf17e9a337c200ea6424733a39a90bdc06d606d901bd00db0072417d3059d00eb891ad4eee025c81d6e8eb6450d827180a302f8b164e0bee85dbc2ea9247a1e21472b21cb10dac0db20723037ac0bc09674029127790235a8eb7425d025c81436075c475b21460138c2f8b15e0abe510d788d7b4339033a81a7c0d0a089f8a5a86cdabec119de341a3a4873da0a448501050301d711d6eafa6091e859d02e727792148c8cdf0803a99091cce8e6a425d01b581b6406f4036c059d04cb4291919c4324a189e0651431a0bb787672f7582ea22fe817ec2ede0a448501050301ee124ca3d8e11b443960a4486cc57c0233a8093c4b520a302bc155dc01b31227e0cea25a904784291236590d98867206750341c0d40113f217516d05783083b12cd2e1c1724848f45dcc2db217b5030e90e588db206f5859d08d6cbcb90c300c2b061701d815ec20c3a439624a55781c100511e48a4645d521931131e0c3a4e8a039591cae872c472d232ad20d006d606d7836c80db40dde06f3038381c8c0dbf06e3839bc1b9c070a02f0274743b7e095e05ed017b009808853179ba296c0a428661447f02df8118e8b9611e4af300485a222815dc85800854049c852325268a664100511e48a4645d525e3c186c8e56472ba1cb11cb486d606d7836c80db4076046e9037981c1c0e2a0733836fc1bc40deb03850bc0d131e1d1d0edf8bbad12bc0bda040fa12e010ac0b0a57308bc152934057842450246c537c23c95dfe242e0802899744270ba3c40fc100511e48a4645d521931131e1d1d0edf8bbad0bb8095e05ed013011114157a442b02c29172c092f0a240cab8200a2599106e041c041daee483892b27c713423c91754864c42bc2bb304ed2188c11d5a5e3c5d4891c64edf82fcc12e406d606e9038381c540e670585232ad5cc20b960a4d090b85d5219313df2066017590bb0c5d488c2b0b6285e084792291917548c3a472b239690dac06da06e9038a81c8c070a0485a178114de8c2b05f99874847922ea95d4a8c3a472b21b581ba40e2a07230242d0bc089370615abe49750830d90e589295132d08f245d5230ac0bc08e46439221b581b640dcb03750242d12648b960802888602e08247d107455ea0c6c323a080288f245d52193118748e56472ba1cb11cb486d606d7836c80db40dd206f3037bc1bee0e0e070d038a81c8c0e670739838980e4c0deb03850266c13268997441b020c82af4ae5d02f0230ac17e604ba04b902c295cc2149a0485a2e58125e2d8f195708f243262335c126e1486148c8baa43262177017b68cbb0655a30b85ca48a3f028f04c084792526809c0090b426022e581614866c43200ab38523214c014d40a6e03380401d1cce8734473521cd90dac0daf06d9036dc0ec08dbe06e581bd00e240e5606ef81b601bae0c364c462b8b912bc5fa20802881f4be8a2ea917b416740200a23c9235a8853023a2b87815dc957a42c002468af6c23c9122e222a08028a465700a29a80ce010074733a39a90dac0db203b021bd00e240e56036c030d90b04188c57030207d10a4084b132d040142a50257815dc8832132f0401447922ea9247a2ddd430c0225c0898178f061b2207d0ec08e56472ba1cb11cb486d606d7836c80db40dd20713037ac0e14090b44430b6c85bc6841a04af15268200a264d132e89bb041b05268abd430e908028e56472ba1cb11cb486d606d7836c80db407604371037981c8c0e67073981c181c4c0e3f0393037ac0e142db156e10207d10a4084b5b0904014479229190c988813041b820ec12b6089a4abd223f80934092e16d9029bd0cc028ba1424291a080288f256c38207d113488fe024d024d8125c2da64615ad9885d5217810a940bdb56c42291909808a0b04cba29bd5b1e23305196a318c517429191754864c56c422fc80cd80cab56c7828484cbc1005148c864c4419020d8099014482af516740995040144290212c26542919142446b6080288f2475f03b381d668e77075781d810c182d1642220221c5a482d6356b68401c18748e56436b036ac1ba4b596080288f2473521cd91b640db7036c0375c103e889612170a4656ad030d918748a6a03380401d3118895a2ff904014479229191754864c472b2395d1cb486d606d781b681b5606dc06e9037bc1c540e460733837d80e14081f4485a1338200e2d3c4615830b80bc08cab44ad14b98200a29190c98ad3242990296c14560cab5170a2e58c44423c9148c8baa44d52256824d605e0455902c29126e092f0499829bd1324215e080288f2452321860186c8e56436b036ac1ba40df7040fa242d112c04b82c090a46567fa14c014cc1007564da399d0e688e6a439b218600dac0daf06d9036dc2f1e06fa037e01b601bae09ae5658849ac270c30e908028a464326239591cae86d606d7836ac1ba40def06fb838681c540e460733839cc1bb40df6070b838981cde2ca9165b8b3190c302cd504d7212b012b4126b040fa5f0509c2852e051f86258195685784330a625d165e2a5a11e48a4643262296c14540a2b0270a242d195684b804b908b85172c066c51d28b0a8200a2ea90c9884ce1377a4f8813568cab425602568185c0b96040fa178115642c2a0802acb1026709bbd135688962a010401447922919112e044c040fa242d09589b6e08028a46452f814c809ac89ae4267212b024d606182f0506d606d78395d64b42fe95e0c401d59188e6b426721b686f9c399c200e30ea0a4484c115d8a138814ae0a5204e381d916454291914cc60021d640ebb076383b2808028a46432623ffc31568758076303af81d9c0eba073b83abc0ecc075e03b023b2d1d6c860c030c05e3c57ee0c37472b2395d0e588e5a436b036bc1b6406da06d581b901ba40dde06fb838681c540e6707398371c1bb40df6070b838981cde0dce071d81c2858948a5b052f828fc579e8cab422201704312e9ef944d72afcc330c42a0080288f2452322ea90c98ac374515028ac12168cab422602e5809c2a2e14585219b110a60bf3474b04014479229190b980a6f56090138512ce2c1a42220221c1216881f4bc88213810a608560c5f28b850938858445c9815d00cc28c57062f818c00b6808c72a930a4644d72af58094c075c560981428767c2ff95f2c100511e48baa432621730089808970485a207d088809ae4258010681076041c02f022bb93df2180902c0832ad0cd88c7f095c031d808dc05b411d510074733a1b581cac30da165e083b3e0304014479229190c988a2a05158242d1956a2e145cb090a410a6590a57c6262e17e62c2a192e8d1b468fa19c80cec06ce06cd0323d191c8c6b0637019451894638208028baa44bb812f0103e85e0460d98988479229190c988a3e051f8242d1ba48dd7436b036dc1cac07360a988c3786e9090b82ea2325d191e8c8e46278189818d60c6e37050cea1af705d44683a34290ce40cea06cb035ed5d14148957048a530200217511d740e76075701d901d8c076603af01d615c9c3dc81f2e44fe191e8c8e4627831b85dbc100108f0844e044f83b5d1db4894e04c7250a4276417d05dbc234c24e444fd1a0e8d0a4685a19c819d40676068d8352c0ce80d7b0f0c02639098ca6c205dba8a7cc66c14894df889fe0295014900a4c05000503814081d760ec7075903b281d9c07604200a291917548fff13b6229ac0a6c0a5e053183af81d740e76075701d901cee0eaf076301d981d9e875e03ac03b2d1d6e875c44e70272c3fa6875a54fa2204c082008be15498aaa055808624062f018b80ec2988c156ea1b581b9606ec072b011d111d6883205b1019200ec48c3343020ac59170e0b9a05c50accd0bdc05e053212391d0cd88daf0e75040042ea2ac91196c8da34369219c819ce0ce3035e01a3810249e1805dba25a958bc1751192ea8df4328a25a80d9c8d9f4339033a81a360d7b0f0c02edd0950262a1754aae915008abdd09202b0e42f709a7c2f0411e10ba8aafe02e922ddc08fc8d074685219c819d40cf30693035ec08820bb7425404d282ea235cd0ce406bc0f0c02edd09509e4611e48c9742e60242d1ba6aa1b46d78379c1c0e072104fda2e5d558e06620ca30400423c21218123ea9f745b989d550ce40ce3068382049119c11fa192e864c46f3038181c8c0e67146ea32ad3a940b870331027ed558e065145bb017491ae68d764339033a80d780d1e558306ce46cfa19c819d40d1b06bd878613bec23c91754864c554c21b580dc40e0607150399c529e8cab447f022180c780c2e044d027ed2ecc8bf3154d284290b088e624573929285d523168182c2a98436b03918553405e044b10152813d68bdb4380a1b68727430ac2f4e30ce08028dcb06ff011d1083427ae11e484640469811b00ec4aa44153821958550e2a540485aa9646e94100111e48c9745c509e4d0ca2848603672367d121686720675037491a36067406bd81b5810249e1806ff025a813d684a613150400423c2a969090c2a5445c382e2c51ba847e436b0341d1a148dfe0339033a813d68d1b033a035ec094c08124f0c278994a7a1b581bfc073004f3a13e864941218110c29f753c4237691bb686ee45b9836bc1b6406da073101c000e2829110a73157a85d52325d0c988624062d031780c5c07614c460a8b50dac0e4607338a375529e85e04655a2e1c090c05ee033109e2153fe416a0dd80e561513a18f018f6264218672a2543020c33823c223c954268b8705cd02e2c5436090b4243053ad3aac19311ba68dd746d7836dc0e74073603360cab847922ea9192e864c54fb8242d0dd48dd746d9036dc0e48073602f0232ad0bdc066214ff8194516ec14470ba5040046cf2367d19ce0cea14dca19d0153e204a090c08860afba7888200a2ea9192e864c546c0a6d908c808d60469811b0103e912903b1236ad1b5c86d846db21b581b5e0db206db836ec1b9606f006ff039580e600728039d039a81c96086e0477a32ad16cc0662031e030b80ec2866c45c3832490c48062e02f02258c186685ee02792181013e418a742a60a6e519ce0d9e03690194516ec32da0d6806ca06390b468200a1931534e081f545a244a51b5c86d846d7836c80e740e6a0655a18f0172c64ea1ffe293514ac0a5c850e005d245b98a60d0dac0dbe06e5837f81c2c0712071f039580e601bcc4475a27ad522205e105b3012983e0228ea4619a84290ec2857842430307818ce0b76043d8a1d0c5e410051754864c4703039181cce0cab431e030b813f6897b04270178108e88c1306e724f3c619c2ea90c5c296746e5a1b581c0c0e460733817813a94097b13f7040145d5211d111d6884e04278192013f68e074705236bc0db40e4707290629c2f0422ec08c0294f436b036f81c2c0712071f0a4394a4c23c90c988dd207338a37545ba242e0c9885cc06df037f81c2c0712071f039580e60088a02e10a44451d48aef4f80827991866a10a464b2630148cc19310b980b87146ea1b581b7c0dcb06ff038580e240e3e072b01cc0520288bb0230017081114290e14888a3a915de9f0104f3230cd42148c9652df8160815fc09f30473032ad10ae873446d78dba9085218f018f6990a0c5c09df054b0623051d4a748463d825ec156405fa44fda39490db4382a08028478423a223ad109c084f042582d9816c4277803b122e2c51ce28ea4243011f90d088d0a4673833a80d840d7b0f0c260982e601708111415e218640c13058526f310e2c864806d901c104fdc10015170325e0c988e670739832ad0c7864ea11e48656062d0305850ac28a245c382e68515a28b4420f0a3090dac0dd206ef038dc504e076253c9a12181216889609390400464ba372c1cdc08eb4be782d880ec2876245c509e4d504a8651422c18af8200a207d1b5686d606dd8372c10dc11d2080288f2446b0234c08d8081f43b121b614f268db20243268d8200aa26911ac081f46d5a1b580e600e6e4f51040147ff8a1c00ba48b730330a39b91cde8738473921b581b5e0db2036d036ac0dcc0e5706f181c000e180714040fa11d111d689eb442702d98094c09634f8085e210bc205784633830cd10f60c1e0c5c219c81a4c06c4060784d28200a35cd1aec8672067501af01a3c1e18143009dd51314841e02530207d13d697fd1b5705d445d52259c12d60bb742f086f310dac0e4609df17888200223c917548454045d811800ec2a8230485a44a51ba48dd343752107811ac06d606d7836c81cdc0e07038e01c900cc28b731415817491ae686ba43390339c19c606bc035901b2010249e1802a009dd5165489670315227ed0bc24efa170e282703b12a0953c9c2d880c7c5cb60800a80b192f04004200a325d092008d313ea22dcc4fae8b8713f0a9fac500e049c46ef2377d0dac0daf06e5836b811dc881f45b1010780ec4a76345c5010f8315e194608008401464ba2238112c081f4a69a2d880ec4a76345c5010f80ca286ce46cf2367d0ce40ce706750346c1a56067406bd820493c30096a04c52267c4d94100511cc27e5444b0207d24a821ba09388dde436b01cc064b411e108fca7930b78234290ce40cea06b18363c0d609e5e08f0a7c10aa185d28200a19851cdc8e6f473921b581b5e06da06d5837781cae06e1038a0207d11140aef444b012710b0030ce080085d4464ba2ddc0ba48d73435d219c819ce0ce3069501af00d9c0d0f0f0c019451226843e040929e4512d404a804cf82edd0c2026ce0ba88c974de62178418340661508522dcc18ce05d246b9a19c80d7806ce0c5c22edd0c2019462f880b264593a29fc315411e14e9e325e08008d7346bb219c819d40ce3068f0204912d4262a0800847842e9235cd0ce40ce3068389df91024888f08fd275808f105d444b3825f9131485ee26cd1f01054b218b84f5c10011ae68d764339033a819c60d1e04092253c4c543ffc1d968ebe4e970708438521b580db40e67072d1751823c2325d17140b8b0328a1b391b4486720677834380d0c793a1a0e0d120495847e823c2325d1ae60da302e9232d817140b8b2427047e45c585d2937f039dc1d5e9d02148c8baa5321217810a3c063c0723a53e827e43b3d1d6e875c5158842a04e3427324615831ec4e188c37462d01cb141d6324a459408f2452322ea90c989dbb4e8a039591cae872c436b036bc1b640e4607378398c0bc0862e0649218f01956851411e2060f0537c291917548c160609862304e18264242f0214780c780e474b62a36bc0e749bea148c864c463d876ed1cac8e5a436b01b681cce0e730385032ad0a3c26fa14df0a4646710ecf83af01d91371c23c9148c8a5b0513819b1172c242e08008ce306950204912d4136a11e48a46472b2395d0dac0daf06e9037bc1bec090b4267028a826b43ae81d5c9b8236f888460a44a6bd4525814a01d8c9b6a145426ba3b4a0766093ca732828ec06ce46cfa1b410ce40cea033b01a281a960d7b0f0c02639098c8e7602ea273484d8026c205dba8a7c4ab4100133c017520800968244a918cd875903af9351c1180148c8ce2062f02d980b348e324719a1c691c6c86d606d781b681b6e0dfa0373039880de407020475a324d12c604f4427d04ea87ff89a1c765c35ec3c30734a11e48e474392236bc1b640de7070381ba812fc090b446989fb850d8a5a8d9626360ca9c291914de89e7427c04ea8375090b823c21248124e092a113705d2873b268585178a5a876301489148c864c514ba338849748a6b052f0298c14ce09cb04e707f4d1d9c0eca073b83abc1d8e0ebb03b301d810eb0075a52ca096ec1d6ea63e45238287c0a20247343310938116e60b9a13210996019568c5a0330a39bd1b5e0e570731264e85d52399d1cd486d606d9039580e60072402f0218b818668c92460f0319c31788666433901b511a360ce70e6da35e8f0c42ea90c988c13060b15a5823c223c91754864c515f093250eb888f30243098950cac261a4609830c80bc08e474392236bc1b64073a0375039a812168cab45cb260882912325d45609e18435e235ed0ce40cea069f0367c3158296a192ea5f20e692736d45608cea068da326816f60d7206bb019c80ba486bc036082e1c0b90a6024c0f063c0cd9064c52df830cd195690ef1cad05d4432623078185c188c4655a17840c5c0e6745dba1b5812d60a9e05f5a1cc018ce324a11e4852245d52325d0c989e18435e235ed0ce40cea069f035cc1b3e0a5a451b0194516f605d245c3896fc19568e67439a239a90e6c86d606d7836c81b6e0dfe0389038f81cac0ddf036c01c901bae0c3342f02242d0c5c040142e60850011a605c2024e222580b04081f4a730aeb8617018f0318097d20cd9047842912325d1ffe094e050d850ec499288f312d2a17f83c3086bc435f219c80cec0d320362095e10d300c0f4657144d823c2325d39a49cdb5158233a81a36868e4a29a1a500ce40ce70657013491a5c0d3304871758829122ea90bb80c2b12b883add1436143b1264a1d71090c0c7b12bf21b581cac0e5b0398030cd1924864a460b02d98633423c91ba40dfa07030242d13a65f9e0a448d1b0693034f8130e9f0244d78a5a823c223c90c98a504129b8957812168dd2436b039580e600c334302030581956866212398932511e694ae0c98849012a0830cd1cac8e57439621b581b5e0db206fd039cc1bfe0e631214832ad0cac0c5a1158232493c308c7b035e21d7109d40672025a027991a364ce20c988604060b032ad18ec0b960336239cd0dac07304a5708f24733a1cd90dac0db7072b01cc01bae0c334485a181009202529528e1e1882912734945608cea028803698457c24c943ae22dec18f60cb643120c92823c21489192e86bc46bda19c819d40d3e06d1834281b3e047e450f88af814b4875c451b031ec42800651464921d8516ec0624196d0522432621218499285101239a198849c08b73045d893d418668c161278254d4655c19311cac97a7436b03168c2ac1931182c0cab4733a1cd11cd486d606d7836c81b9606ec071581c840db008bb1268891f926c8786039a4a2b0467502e3c1aec174a08f086bc46bda19c819d40d73068507a942e941005110c0aea040fa4164156422e544258584823c2148949841e180e692736d19d48ace08f08522435e235ed0ce40cea069f0342885d4291917548ece0765039dc1d5e0ec7075d81d980ec087580e92890a10bb80c2b0edda48f41cac8e574396239690dac0daf06d901b681ba40def06fb838a81cce0e7306ed037d80e0c0e17071301cb81cde0e6303850911c48d696be4479229191754864c52410242d0a40049a049b832ad16148c5a02fc0c9285232193147880cab433101478147e075c475b21338457ca47303ad218300888135a0a448c974288019451b3e9d074675035ecf0c423c90a448a46475ba42a03c6c0a6f521fa28bc182c24570485a170448b822c40eb504440c4ba55e9135c88ba3e0304014479229191476049a049b828f80eb88b0a475b213381564143b040fa1d69110e135a148c8a1a052d890c03c6c243f45158145921dc193119568c66063b0c9285d52193113360a2e432f0324918f60bf203ae226f8457c3ada11e48a4643262289c0a28090b4655a2e589d7c23c9148ca2b1091e88b28480aa414450d014c814b623be0edda74501cac86d606fd039cc13a68a27028a234085d528c91148c9dbb472b21cb10dac0db206fd0398c09d489d343170324909f05afa11e4852245232175147828a2f052d8297c465085e10609876ed3a280e56472ba1cb10dac0daf06d9037bc1cbc0df606ff8385c1c4c0e6f073185dec1d6c84ce11e881d6947b2090b51f088b3c75bc23c945ae862e023081188122e091a115b09e6852321931147605200655a315c192ca3c5192508f2452322ea909ac89aa4222017b012168c964649228ec0a400b62190f0c16062d01704330c291946cc96be4200a23c9148c864c51d5228a81456090b424c024cc3b769d14072b232ad0dac0c2e070d038a81ce68ea2311862fa1754a3a446490b0a4336210a816942ace080288f2452322ea90c988c130edda74501cac8e57439621b581b5e0db2070d038a81cbc07060713038fc1cc623761073878d8465a237e448d814582af48cab42a502f5c185c081f4649210a008540cd2161508f243262242d145c88d3032901978190e324a080288f2452321931144e051403170242d19568c92424c024cc185c0c770585210a8559c23c9148ca327117228d5d3b768e56516ba1b58143405320513814501cce0e7346810a46475ba8ca118261dbb4e8a039591cae86d606d7837bc1bee0e730713038fc467e96be447922919143405320515028ac460e242e08028a4643ad2266c21501e360537a8cb44660081f442705a2c2a340eb64a1d875c8200a1528106415e211e4864c42e6024780cc0170a46482eaa1754a2fc1191877682f04100511e48a4643262304c3b769d14072b2395d0e5886d606d7836c81ce60dc703930398c21500a6f450d012301216a307432f0325916cc08c7441d22fd8326232ad45c28c2e05cb011300cd88eb6431e08af83ae410705edc76ed17548e56472ba1b581b5e0e460393017811826062e08540100511e48a464537a289c0a2804f00485a2f6d45c2854a254110a808e90a46516c214c916e419311bbc0e67024e22e58655c76ed0e588db206e704748b5f0a4685d5239591cae86d606d7839181bfe18a80bc11434450d825ac14b49e27176f070a436d03968eddc379c1c0e176d13ef0a1b04a70296939940d3e515b898e82912146009680a5a4e65013191a7c97613c311f010af10a1f05bb89138685042e4e65477646e9411e10a448c974e692741c19d40651468501a80146c6d7a17548dab46db21b581b6e0e5607259d0d8200217511a3e0d4f02632263917d4082f157d040042ea2325d44e08946079701010080c0baf05d9857011e668d1b4347234791a3e869045ff06eb00ce40ce70675019d819de06a40367035181aec0d9a035402a28191e8c8e455f22a9d18d40b3e0328a32bc2e941d9844be3b3e08f08522464ba2e6816ee0b760a50047e895b0522823c21489192e865142df219901224296a080085d445ff06eb04462a234112682639098c8bcf02550323d1b2c8d9a4339019d819c60d4f33bd047842912325d1a36868e468f2347d0ce40ce70675019d80d9c06b60350035d81b340c8f4647231280ca28cc703320174914b489120b7d05d442f402f38c6b4175136f82211026328864444e896e10f022edd2ec21a8a080085d450fd8204919c68cee4339033bc0d440d9606bf02a28191c98cc176f05d446a5a353d0ce40676035e0366831882ede08f08522464ba346d1a3c8d1f4c70219c819d406760ca2a35bc0d400d9a064d0323d39d206580657829690ba4892a0b9105d450f9826391a3e98e0433b017d01b34323a080085d444a9020bc157c8bea05dba1af11af4867206738363c1b2c0d4a0647a3239154e8c56459f1cfa82002100810945d4e0a448a4642ea2325d42d28cda0671087310bb40bb6030f0326c1dfc05d605d901fc9140e841e0ec8218710c401d784388877803c807c58f2ac10010ba8a1be43b401010175e84860800847842ea27e1443528807023d01e0917fc1bac10ac085911a968d4f4354219c80cec0cef035e036680d20631a08f08522464ba7c58174e8ba64767a2ff8375821964f102853542b0867206750244816f606ce0350123382002175117fc1bac0fc48859110248d4b4354219c819de06bc0348053a45dbc7df02914148943008a0703f603e980f040f333dc9040042ea285dd14e40a7307cb83e9915768bfe2db1217443bc01e40f844100142da216f43b401011090c7b912e461e0a0ba88baf0b6301e08f7243ab90a1464c50b740a7b082e06ba82ea21581157e8a8a4351235190ce40ce7035e01a38176e8bea098d05d450a6a33a81aec0ba750a50323d1b348676068f8353cf0ec17511a3c0d4e3c3b05d4464ba2f38195e056042df21a9919ce1ada0ebc07584217040144792291916cc0c5e0230048c4192c87304731239990dac0daf06db837481c5c0dff071981ba0215008eb4469811b011ac090b458d0207d144e14e60b350c974657062a829123ccd19bc0a0705ff06eb02b948d1b4347234790d2086720673833a819de0d070367035181aec06a80f6182a282b043b39084429190a14324a0ecc838e41f0841641de11e208008bfe0647a63801b2c8d9a4339019d819c60d4f0f7808128c98a44b0f81c100117fc0c8f4c70013191b34884a033b0353c55fc341c1ace20e808fd0af20ad10db21cc70a9a02e20b3f84659d2285b1076d43dee1e2f25291ee703fa21d903d281f08076303aed068414a80a448a4b0294049e5399406ce46cfa19c819d40d4b06bd9f408200a1489148c9f7e5026a27f80a540526028001408414e8a6b0531827381d940e77075783b1c0eb88eb743ad282a80ec28b66062f01180284a92310b12239891ccc8daf06db837fc0dd009eb4475a10689e04453c40e2209e412b0eca076381d813faa8eb74ed9a453c40e20b620ec504004201015000ac08abb42fe07861154e969f1af5040042ea27a9040f208125044219c80d781e18055fa15810aa00a7f176f0fff06798346c1a4c06a206b981b10174e9eba45bb02ddc0bfc09860607811042694338d0ce886720675035cc1b3e0ba74f5e0ba682ea281a43c0a1ea4102a87860176e8a7f0ac120614683a34290ce40cea06a5835ec3c30816240aa1e18102c2352d1a9c8672067501b381aec813e0ba89e050f338560835e235ed0ce40cea06b98367c174ea03b174d1f160fc28805908201f3543390346c1a961f4046bda33a81a140d9f093c82e9d174c9ebc101b9fd5823c2325d17140b8b2493040145232325d0c988a5e0533827383fa68eca073b83abc1d8e076143ad22d98284e894f09188261d103e8967025a010980eb89444100ba18f80c7807624655a2e280cac1946244a5e2208008a464f52020493fd485fe0f0c21af11af6867206750346c0d440d4b06cf849e4174e8ba645c387af015140abb42a602128130e84a60ff7a298c14ce09ce03b0a1d6916cc094e075ba317808c009eb49bd162487639fb4864b22ccd1cc48daf1c6707f64f7f233a819ec0692034a0354c1b3e0568093c82e9d174c8b870f5e07f450d508cef03480131912d41fd3076383b28fd9c291913963ada08008a4642ea22afd0ac0854c02a802a7c109404c6468da19c81abe06bc058b02edd0bd00bce05e587ea83f6889ce03ad27edc2de0844125d7047842440244826947ec0148c87614f7f876085d521931180c0c070b9aa4b44583423c90a44864c42dc02dc81f6e8fbe47e3a3fa91fce8b5f03fc23fad1fe48ff343fd23fd91fee87fc47fd23fec0ffc8fee47ff018301fde8f4e462f03d7d286894614b46214604cd47cd50ce40d1b06a59ef08671a33b90ce40cef068d8352c1afc7d020a449f7b45038ecf820027c583e741ea40fa5a19c819c606bc0367020493c30127905d3a2e992f52040042ea27d593ebc0abf42a802128176e84c645e70347d0cec0d9a06478ecf82ea21a990d508ce70677835180d2015ef1515040042b02353d0d5086760677836680d2004c644250479c767c10011a3606a206a587d011afc8cef0677020493d748bfe1d9f05d44f0c07880098c8abf45f50bb78f9aa19c81a360d4b0f780ecf8200211e10a448c97468381af00d9c1e18093c82e9d174c9f24023f22dec1224065146659f1c8200211e10a448c974479824a82de0865a052d273280d409e51131d0478424a08938200235cd1aec867206750338c0d780d1e06a7078600ac09efe04c7220bc40947b913c981e5546b9a5d84f6c429ecf0342538b4642ea917b42a5a0a1478da08008d1e06a70131910942afe182c05c10af10e56439621b581b640e67073182d88892c10010a448a0705ff01581105e263a0a4485183a331ee43d7b07640f5ea3b183d801e180f6c07b791a0e9edb3d491ec34f6721b3914fc067206a5856082ea235cd1aec867206750338c1a9c176f02b0214f85dbc10013d8686ce46cfa19c819d40d1b03510352c0ce81eba10250478464ba49e4b51c35ed2d588cea29790b120ec1047848a18c978200211e10a4485d4464ba1581157e85500425013191314852a02f402e99174e8bb746bda5ab019d40a8a46cf914385c7847e8200217511a0e8d0a4339033a81a360d4b033a035ec10249e1802b022afd0aa0084a3c8b04004f33079543d041e8c0f3d2341d3d12342a080086ce46cfa19c819d40d4b033a035ec10249e1832771e710f3d21b391b3e867206750352c1af679e224f21e75174f1e180f39a15042b0449e4249a2e9a0ba89e183c3305d44683a34290ce40cea06a5835ec3c3005604baa815045dbc10010ba88d7346bb219c819d40ce3035e035383c300560455fa5d540a9c0bb742a088128b36861a823c2325d16d605b61747082f0675035382b04244c23f4276c4ab411e1192e8b6b02db03f38174698c13c310bb742f4098a85b3878dd25a48dab436c236d90dac0db206db81cc01cd40e4b3ab31d6b3acf0b660e8c076d40c389e0025291d2505b39e158733a74510dac0c7a24490522466f0786d14b4944b0d7905b209690ace8aa58e1b86db24050ef54769c61d417511a360d4b04c7217a02b044f482ea478602b045d545dbc77fc2ea435cd3bfa35da25a47636080288f2452321068117e0832041b023ad21a4846a081f0242d2cda0a2a306905ba0b2505fc2dd91db50e8c01871204694a6292d05fe02fe0bb78339033a819c606813bed096a10251df2238d05ba3b7b04004471211c1115c4a660dac572e1cac872c436b036c81c8c0deb09301ddc86d5a1b610dac0db2072b039a894a474e8238c86d6073384a510e588db206f5846b53a3a265e1c8c86d6072b1dbb8200a2ea91cac8e57439621b581b5e0db206d5837881bd612d208d6a265d31321dc302f02259917e6083b1595040142a3025783b1c2b2a080294011755058602e20ba3830e2747c61d4536c9d141871207030ea1cee76d23b1619321d5e4b4a3b520c3a472b21cb122d206d606d905e3c1cce0e633ab3108d060983058311818721e4e0f2e0e6515ca85d5236ad1b6c9912436b036dc1cac0730072581871192c864a42fb16058200a20ec117c13ca080291ad44cba256c10ac207e0c989d7f472321c910dac0db2072b01cc01cd4061c461d232590c948cba20f10baa4eaaa1b581cce1d744731a1cc91b6406da03960387c8d1432590c9490a30eb7a518830e42ea9159c9d4e0acd1d6008030401472321c912354464e08029d55436b037481cce10a80eaca1cc91ccc9179436d036dc1c3e06e822d70baa4326232593a98192a17548e1b039802b390acc8c96432522f5c0bf017820c5c0c5a21a70baa4326218f018f643721ffe3b2e0c389d211875050a0e9994278200a1bd01c36099645672159910ac4a8e1b568db6436b036dc1c96471a1cac95a13a57125925a51d18030e252590e6086d607230399c823c39590e5886d606d9039181c3c748e0a14291a119611c2254a100617161686182e060a31190c160609988c8200a2ea912b604ae24cf04b41367108d09d7245a4bc7c48005d3c2ea91cce8e6a436b036c81cac072408418c3a82912325d1a7e0d970dbc0a5a82ea21b391b3e867206750346c1af61cd24263226390e80896b26cd0cea0d4105d4464ba32bc1894630e0800847846cb2366d0ce40cef06718341c1a0c047e4471211c111544a660ba88c97468da347d0ce40676035e01b381b3406514647a323918940636176f098e4254010010ba8898e42632253c12d6096a39970674068f035ec131c84a838c70e560c39041e103f18d3176f14300a4504784291229190ba88c97447b823cc391e8c9a032b0144014b49476069f21a810ce40cea035e0364c1a3c06cc04c721319191c8c8f4253025380950096702fa01890195e1c6342e922e9d0e8c0ee303c601ee80f9807ce07d183d5d38c20b8b05858283c0c7484b407a92272c0c3015dd0c9221b581bfc0e560dbf09eb82912720814b48d3f43502339c19d406c8068f01b30131c8c8f44a71c7882912286814361c7743390346c1b1e0d9604c72323d0950315a192e8ce3068901a441a5406bc036705bc00ca285d245d322dcc16161c6046cd219d81a3e098e425401d780ba898d4176f04601f270c9746472323d18ce0c6a0663031ac0c6806240de4a259c0ebc04004200a29190ba88baa45dba178409500bce05e5026390d1c8ce7033c0349c0d6c05be42b602c3c1346899a426c025a812568812423201040083084540e16070bd1294094b078721e2113d48a0a31371bf90e0d07084e0dc100517548a77029e029e80f9087ca47cb22cd90b5c1bec1c650401447922919114c0edb4e0a0ede87651c12852322ea90c988c4707b1a1ee11414189a3799040144792291917549c00443b821e80e90874143a123a59141405540de621b581c540e4608280584852326f5937d686d607ab23d9914146f3211e48a464326216e01f5c8fbe47afa1ed91f8e8a0a02d701550379893f5169d1bd6436b01bc01bfc0e5604b183add148c9bcc44f52299c14d40a0a07b3a13a91bf686fe46d901b681cd40e4a2469040145d5236ac1c8c0e4f040fa17811d7e8aaf061585fa8378037f812c627ae0800847842ea213190d1c8d1f4673819d80cf00cfb069381ad80d90068202df231590ad4056c056b82eb8095009a344cd226dd0922088f023802049116c10620800852242ea2325d1ffe1b2e4c6c06cd0370684a204a3839ec080815ca468da1a391a3c8d1f43390339c19d406760367019e81a4e0d8a0350035d81b340c8e4647a312c0ca286640663829690ba48a1f02dd0303c0882268e1d5c6de6176e865146bda33a86cfc291914cc18720ba88d734c658d7683af1b5483320c8e82912325d36cc05d24db683239198e065149ba85130367414891b2c86cc4339033a82de086a026d704784291235cd1aee867206778341c0d42136b08fd047842912325d12540a370a1f05d287ff9b5589e88dff822405888da8a65381cec65260800847842ea2325d31c00bb7426321af11af48d7b43390339c19d40d96068d034ac1b3e0c8e4647a312c0ca286640663031ac321e887204398202c136c25be0ba885da05db03a981dfc0bb2321f1a3c03b30100108f0852242ea2325d35fc840802270227c08a008070d46236591b2e8d9a43390339c0cec06bc03670369c1a2c0d3306a301ac81a3e0d4f04c721319351a05944593a17a016ec05ba05dba25590ca28a8745f5017d017cc09db455fa291c1734199a08008478429121751192e9a8a4407021c8087408060405823d811ee1a8c46cb2365d0d988d9a46cda19c819ce0cea033b033bc0d180d2e034f035681abe06bc03670369c19f60d160699834e81a8c06b20350035781aec0d1f06a783418131c84c64d4686aa516ec05ba0328a6ac517560bea02fa012d817cc095644e906ae917340ccb05c502afc14b492b505438275c2ca414891ffe0ba6433322bdc148e058844eda164455f414890ba88bb744a98144814b48a360519896f82ea21749353c0bb744a9817a0165485924459a2c5d0b3c11c20a4485d4464ba2eac096c096b04ab26a4519960b8a052d24ad413ae2c9e0a448c974328a1470a2543138b034323d189c68160ba89a260d40a19c81a360d960263232390be8670e192e8ce306838357c0d7806ce0d2c869dc191e9a3e2e81040042ea2365d0d988d9a4673833a80cec06b206bb0347c1a9e05d244c72131934c2081244b702128176e85e8055f19d082002325d082c082f059322ca9162e8c4b20bb0400423c214890ba88c9745bb82dd808fc8651451b868f91b2e86cc46cd2339c19d40676069d01a801a3e0a5a44c7213190a24895304a9063345dbc32390c68670e0a448c974797057291a36868e468f2347d0ce40ce70675019d80d9c0d3a0350035d81b340c8e4647a312c0c50679a146e62e208008478429121751192e8a72053b03e8810140bae0d02a36591b2e86cc46cd219c819ce0cea033b0341c0d9c0d16035901a801a3e098e44ab218a00b28859244878275c16ec66c20a448c9746472323d189606280cf902558131c8d1b4347234790ce40ce7067501b381a7406a006bb19e682912325d0d148d16468ba19c819ce0cea0367034fc0d740d3b0328a1990198e0a5a42e922ddc289417a009540abe442508128200211e10a4485d24593a1649105c095644590275c08fc892a14b519840ce1a36590d988d9a4339033a80cec0d76068f82639098c99ae2f7d0478429121751192e8c8f4cb0a31381896062805bb82edd0d788d7b4339033a80d380d3e06850367caf9c11f92be01946080085d4464ba3ffc1b2c8d9743662366d0ce40ce70675033bc19c60d0706a9035681abe0d67035e0362c19f606b206af034182c1c0acf05dba162112a60c4e02f4012a831c68812458ba211812d4084a04238171015ee96f1168d047842ea216e832c28d9646cba36691b36974e43390339c0cec0cef02c30338c1a0e0d52035e033ec1aae06b2068f834182c1c056805dba263912a60c4e02f40179809540b2a42b822438459c1751192e8c8e4647a313818960bb7435e235ed0ce40cea06b98367c23c0174a0ba8993c42ec02ec832928d1f4ca2a19d818960d9a191f05d44263263510be85b4a192e8d1b468fa19c80cec06ce06cd019450c68323a0ec8643e0a9c2afe185c19b21ba4917a03752375d1b640db7039201cd894a416e8161e2e9e08d805b00bc4227ed0dac0e0746e5836bc1b5c0dd3096914df86f7837dcaa141005148c8a660803a399d1cd486d606d9037f80db009eb445f081f8236016c02a8c904f2f110dab436b0395861d4100108f0852242ea2325d31c0098e42632253c31d08672069f035cc1b2c17ad06472323d176e8c4b06bd235ed1afc8ce70675033bc1a260d0a06cf833b80ca2881243320331c108e0846052d217491256091208fd05d4435e01d985dbc36bc1b5c207e0b24859445bb88b382ea2346d1a3e8672033b01af01b3417ad176f0c4e02540323d306a263a31a010021afc881246778cee84c721319129e096e10250be7157d0672067501af01a3c06cc05dba13190be8323a0ba48bb74bb08d738589030b8619c5e6c5d542bf8c5a411e10a448d07085c8325d0d9c0da70333065184792173015d68aee424705c286cfa204919d419d2146c19460a44875a42720eb3831709e78615831ec2fd43168330c1478655c23c915d68aee4247189e848d157a8326217301976170a1bfc94f913f51260258704b0135d0444123f064c42220170430b832ae1cd48db2036c04b4822dc462222dc46721754864c4617030acad2c10a8585460cc1d760e77052323ac81d7c0eaf03b02183030f88a261d6f0a4647650615d14be0ec7075ba1d851d9c61ce125e2c2a1754864c485425b141ba48dd646eba1b580db40db7037d039581cdc0df3039b018692f9e0cab4617830a8099c05e044af89aa8ace860ed1b5e06f806fb1770876386150bee4399c655c23c9148c864c472b2395d1cb486d606d781b681ba40e6706ed039bc0e140a6f475ba1d851d9c17cf0655a1480121684623013043010250a3b12170a464326238481cae0a6f466b061a88978d1f826704d48523229981d9417db0c0e03aec30561d820b7c2e9e1d640ebe076383b38200e8e674735a1b580db406fa072b037cc303409aa4ada84ce847921210c0343aec1d9c0eb745d52257c301086d6072b03b1c200e8e6a46d901c90301617820cec347e16240c2b186d04442a990e67076390078200a23c910ec043c048503aa809ac9007487786fa836b0dfe8733a39a90dac0db2037a01b60bf442919215016740a37a265d1bd48deb4be6a36bc1b640df60709826a9137429be2ce8265e11a613f20de806fa072b0265d135497b00b3a213390db08db21be50b121875060c0ec10e56439621b581b640dab06e9037382ce84b3e26e0395a1326884e132f0b7e26df1524132f06f446f521b581b5e0def06fb013384d5418300b1430ea0ba88c97461f8b1784792242d08945ef2174e97a9174d08f2452322ea91b560dd206fb839181216926b02f0228f80c2c13860de806fa0a99899382ea2325d0c3c0c3e0c8d0b7705bb16f0872b2395d0e5886d606d7836c81bf40dff07318279d19248c7b09d5178f0bc11797055fa5e002b04352d1a9c867206750341c1aec5dc6112e097a09c30e46439221b581b640e5607350401c61bc29191bf40e0604fda13f91414274e09c28897103f04004471211c1105c0424102508f245232193114de959d051f032ad121685c1062b86618ba78ba7826704d6820022c3cb6645d48200c14890a1c0b7a043f091382c40ba68579058886f30381812fc27ee1ae696f9433906bc829122a292eae095204c5a2639096c0a4e04e904ec8200220b854542c3815362afe15142afa109c25fa0c98900729511252174d0d964b8c06cc864ba16e8174e8d7346bb219c819d406ce036603239191e863406258651847724f10822c401c823c4a8856dc17100aa22cfe1c8c8e4b436b036dc9f6c2ea90c98860206030c3687ff81f610fc085b22a2f0558169f0dab436c236d90dac0db206db839581cd40e4b20470e760757010010ba896ac0b88a29c814e60abb46a5a35390ce40cea06bb02e9d174c8b7a02de16f08291217510eb016f905d3a2e990b740b7a02de05bc10ce40d4b06c7836582d900bb745fb01581157e8a7e05f385b5d19168a0618ad040042ea235cd1aec867206750338c1a9c5b3e198c309e08f08c97468381b388a0c2a7855fc325d0d788d7b4339033a81ae60d9f2dbb0c9746a5a35390ce40cea0367035d8174e8ba642de105d85d3a48645d345a6464bc10010ba8855005f382049191c8ce343390d968b6402edd17ec0abf42b02154014fc204a0a7c0bfa0ac1053e2d3d0a46472321c910dac0db2038401ba8215029be080085d442dd029ec22748ba7429d015a11ae686721aa50e67439b21b581b6e0dcb06eb842a0475c11e1192e86bc46bda19c819d40d7306850367c174e8ba645bd016f08a0c339c6a541489192e8cde05fd015811a968d4e46a7a19c819d406760367035d81b340ba745d3232390b7847822be8148a2abc100608f088f245b982de8123e047e4248090b867386c082ea21b392ce4367e172419b21d7e8b530ec5056815b70401447922919084c14b84475a28f883dc1005086855720ce40cea068d835ec2c4a2ede08028a4645d521931211a061c4b1ba1cc11cc48e63473321b581b5e0db206db836ac1ba40de606f7837dc1ce60dda03950384c0dd010a80b000207d2c3e04340419820c8133608eb4b202296c197e09be4270232ad0c1c8afb02ee019b113ec25fe11e48a464326229bd293c0a3f0485a32ad197c247e1754864c4b11258911c8c8e47439222f4c197406d606d7836c80e100e53037e01ba80c1c90a82c3f05fe2bdd0a4642850c968523219310a1441ca11e48a4643262305c19568a3f0537a28a8134c090b422604e08a7f0e56836c25238803c1cc01cd40e4b2c110400423c2238908e08456045715e185232284c92ec18a04ab42f4c2f0428f8270c291925a4850a22b10401452321931109c084b0a5c226fd147e153113370b73123f06bc43390d86850d89a2823f219450a240a3714b505e8131d0953131d049c121705bc0a4f847e823c2175108b88b7a048702b890a888bce05e38c8f84092232823f4175129d0263a148c864c452d814b814740a3f0655a399d1cd486d606d9037f81bf653720b7832da121684ea023109e787230399c91a410010ba889462b810cea0d99052243130287865b429691aee8cef0d43040042ea21288130e3c1e11e48a4645078118014de88eb4513913b830c02c4861b4100511e4864c443b021e80ea00eaa03a4232ad0b140a8b0733a2bb90dac1c4a195685e049fe8e6a8a558aee836b0dab8419023ad084c207e148c8c2f051f8186914de8e5a436d070a8200a23c9148c864c45310296c2aca156f040fa22fc1064158245bf02dfc1956890b4617811a80c3493d011d7064c4abc832ad185e061a472ba36bc1c4c0b120af108f24523219310a2c065e0485a2cdd08d40e3349e888eb8200a29190c98884e0425852e109bc8c2f04cda28ac655c10051754883605498207d0bc086162971084e042584de8219081f872b2395d0e5886d606d7836c81ba40dda06e7023c9117e154942350242d110c0b7f123f06d6072312ab8523211d90a6823aa148c8506023604768a758d7384cd89be852322848a6dc386d0dac0e4607338401c955c4da872bc536c9aa41005245211f42a5b073646db8dd7830d213704d54305c655c23bd11dc845e2277081f46d5a1b610dac0db206e581ba8968446b512e41782148c86f4437b249d50dac06da0250036ac1ba40dcf29970dfa07030274c4fbc291917548fff07f181d480efc079603e201f401fa407ee07a3a1f810fc88a12021b01550245214db23df0b13030c01550279a4d520958207e18d619460dac37de162613e10914930c86d78e07836b0e068589852d525a48dab436c236d90dac0db206db839581cd40e4b0803902a823f219c8683c25b8263452fc17f62ede0802883a041d89eb8326232590c948c5a210b0a46450784ed0a6a413a84f3c386d1c3e86d6036d036ac1ba40dcf085414cb86d5a1b610dac0db206e581ba8215023ba0a2c1986080288f24477223bd08d408d70485a22e840fc1931192c864a462b908582ea2263917c4261e1b3e49e608b0244e1096207e145626aa0802884b042704e189aa252b826a894a4258d06d61c8d135449632386d21de401e15a4161218748e2646d78e578655a30b861bc43bc39844d511c8c86d61c370672036712798495a28dc328c23c9148c849604990a6f847922919122c091e14df064c464b219292182862c033401c9119568db21cd50eb644e3075a829121751192e861e061f018801ea68f6f47b123d3d0a3009ff050d827b913b48d3643390d3284792193116dc05b80b3105224671a19d10ce40cea069f0367ca15418300c348e56439621b581b640dab0723037ac961c36fc1bc40df604459438894c072c82912286c129c1453130f040147232392d0dac0db706e5836d811dc88ef446b121b868da1a390ce40ce70697034cc13a4276a14b486721a7d0a1e14b5063c1957066014df0cb6435d2339c3694399d1cd486d606d901cc00e484f260ca291361ae70b1225290522425a01460a1a42ea909a884d645eb04b282912286c129c0987468da34790ce40cea036701a8024f2296a1a668ce70d1d0fff0765a291919c40ebb073b84fcc277a1417485423b280dd48dd746d9036dc0e484e6a1d94504e1c8c91c3436b11b288eb92d88479223b911de88d60469811782446242e08028baa46e5a373d0dac06da06d581bd8235a899744b9812e893dc1428141e1eca1b641c92148c850a05090f4a847921931142e050c26ff06d61c6f104f1c8d0baa432621884277a325a0a00051814b506f406db12658348834a89d8410784094100110b4085e10250a464537042b4803c4f7c5234386d21864b86182e0a2b09ad064c472321c91213286d606d901cc01cd4064a464b231dc83842fec9bb436bc373437391b641cb212c427ae160c92c71c370548045f8b3285d521929277e325a0fcc85ac0fbd04014477a23b9117408d6103f0c5b063d85e08200a1cc11ccc86d606db836ac1ba406e8085412d98200a23c908a2045208ed04cc13650c760cd90e56439621b581b640e67073190d986e92375d0dac0db7039801cd8892c2ea9159c8566455701558233805e042f50c3a839b10d985d522b390acc8a8f25830dd24911a1b5811ae42a6117e11ee08ed0a464535814d814ce0e77271304be0bf50ec7270110ee02aa04d511c3686d60371038a811342c1e1d764de21eac8c5e02300325913ce8e6246d78dff898da4cd89b142fdc5dbc11e10a448c97450f81440909c1b58739c3188330c14890a340a36242f0a1f14b50daf0737866182ab0318c2f0412a05dbc413c6d5c3b3d0b581d86080288f2458984d5121dc0e1b470fa1b580db40dab06e90373c87f4399921d4446216264b120b140baa4567215990a8c4b061cce0e73073781cb01754864c49a0030cd18560c2e02f0232ad18be0b7e0cc30baa43262304c182c05e04655a2e4895c41700330c12984c3c111848fc100511e484510453823fc175488ef43732373d0dd08daf036d036dc1c660e3f070f83998221e0f0642d601dd9261211e94547817810aac0b130acd0401447924c4508a20eef45a9016a80eec8f06490308ef8985a16a80b5812e80fbd0b1309728baa898384c203f34162894444c0c3264193116a412e807e322c4c25f6119c08c4045e4192c90a308388c338555845b90acc8db2070fa1c580e44072c073501b681b9e073204772428c20b2906f18670c97432d032c826942ea9162612e1056721599151e0aaa0bc10401470da387d0dac06da06d5837481b9e11db2439122f090301005241c48720d40296a0aa82b1e21961006258e395a215011db21710baa496012b2873381cb0811c17b02f0411e1255a325e0dac38aa1626129f02aa056688d6a49ac4cbc15582f0438790e208db206db81cb01bdc46e218140c4a196d0c7e0615066c82888cb682002175114ec2c5e0b5c0ace4200a16b895242a3840fc2dd816ee484e1c368e1e436b036c81cce072c25290ace48ef8152040fc2b7d10561512112c207e1c368e1e436b036c81cce072c208f046610250db21c3d0a4644e78eb386d90deb861d2413830e436bc1bb4247e175491ad44cba4a1d24fe0bef056522f682f042a2c56741005235a8997493f82b291614883b0429081f8200a2ea915540aab02f02257840fc1489192e8cdb03370651847921bd10dec86d6036d037481b9e10a80485a11a8477410051754895a02560178112ec207e080291ad44cba25cc12b6207e0802886b0433881f83262325922c210710c350b63246305d4464ba1760176419461b5686d61b7704784471211c1121e092608fd0478464ba2e380b8c047e45bd865186d5a1b611b6c86d606d9036dc1cac0e6a07258401c91a436ad0db08db6436b036c81b6e0e5607350392c823c2c4c823c19451996296a1b6c901406d5a1b610dac0db20398039a886cc1c9123ae8db2037510a8836b01cc0325410051ba486ea436b036c81b9606d80477a22fc40fc1b586e942e2c17140478464ba2de80b78047e4328a1a1919de368a090c242e240c08ee48eda23481ba49082036b01cc086cc372d0dd086d606db8399c1ccc436608f08c9746b9a1ae90ce40ce7068381b381aae047e4328a2dec56dc1005175491ad442b025d821b42b2e0b1405480565a47a5168e2c6a0c9885cc217b0522464ba281c226a8bfe0647232bc198e194617548566456722abc86d423c911dc88ef4469107b8200a23c91c8c87244725a1b581b640db706e581ba81b6c08ee4477a1178117e090b4469081f85d521bd01cac46e208028e464725a1b581b6e0dcb037a036d811de8997420e081f861d21871235a899745eb02fbc2f0410051b9606f404772214c148c89cf132d0cae0c1106d606d90372c1c3606ea02b3242a0085423ba0acc8ace430e230e917dc05ea0bc10401472b21cb10dac0db206d5837481b9c0e1e22fb0401472321c911c9686d606d9036dc1b960e1b0375036d88bec10051cce8e6a439b21b581b640db706e58386c0db00dd705672207d215045be0dac395a080287304399239990dac06da06db836ac1c3e06e82089083a11df040146e70387811dc842a0acd0e56439621b581b640e4607338398c851c1710579c36ad0db08db6436b036c81b6e073007350392c851c36ad0db08db6436b036c81b6e073007350392c892c11e1192e8d4b46a7219c819d40d070367035d8227e0ba745d322ddc16ec047e45c78651823c214891276049e08fd046a121705ba05d3a2b6d20a21aea0ce41b3a0a448a0705ff02ae9191e8d4f433b0d9a82be02be82d341ac919ce1aea19d435da080288f2445f022ec858c2ea921c01932080288f24733a39a90e6c86d606d9036dc1b9606d806eb90fe8200a23c90e608e66436b036dc1b560dd2037410fe85d5232590c948c77063d043e82f04100511e48e4643922392d0dac0db206db8372c0dd40db60477223bd103e846a21490baa432622f5c18ae0cab4733a1b581b960e1b047722d28565c1b58733c235c155c08ee4820856686db8235c81fc29190a4005ca09390b9309390baa464b2192918b64212192c864a463b831e819568c570bc10a8f0bc10baa4326232590c94862c062d841ac655c2ea90c98861a4851a30b8185643262144193210cc086a103f0e624655a17811b5e0c5f03930bdb836b0374885442ea9192c864a462d907385992166919762e1a14b4851a08fd04014479223b911de846a022f022fc1216881f4375236c836c4399d210486d602350372c477423c9148c893f0250090b845d090b883d064c872b21cb10dac0db207338398c192c864a431610858326239190e4886d606d9039580e600e6a030d232590c94862c20f1064c472b21cb10dac0db207230399c1cc641ca18ee32ae18f417821826178211e48e67439b21b581b6e0dcb06eb906a822f090b8325241dc0cd032ae17548c9643252315c0bec1782192c906f065d0cab85d5232590c948bd3063b05e08485a1178477c37490dd486d606d9039580e48103e18750c9746b381b38167e8b8a0ca30ce703590b2685bb06518200a1730085008d70469010a8172e2c2a19d4359a19ce355e185617820dac372e1754864c46098305880ec2e2c23f430e9206618721874903e0c3908d31217081f4477a20e85674373d0db4387e0dd023ba18560baa43262178118240c2e19570c2e060b0cab829121460096826de1754864c430b030bc0bc08c1219570522450d8253826942ea91874861c4305018582f041489138e406e1754864c461d218710c140c1702f0230a8655c14890a3004b41365040145d5212b012b4400e1b6e392e08028e67473521b581b6406f4036c0265d132c84ac04b9881f86750d0a85232193119be0670195705e0440fa392d1b6e36da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17879 21974 == pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17879 21974 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 11 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116)) (b8 : f 8 = false) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = true) (b103 : f 103 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 97, 144, 153, 207, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b48 b72 b76 b103 b116

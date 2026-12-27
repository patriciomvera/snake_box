import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46731190542357))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 47830836371463) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 88520954929289) (.fork (leaf 101715094462601) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 123318403422882320981606548)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 698225385127853240133640929290))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112224777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 101716168319113) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 130304812884139)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783085)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 64324987412517)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 101717107859607)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 98531217821735768226848834)))) (.fork (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 110514274869385)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59928820162573)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 48933972254741)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 118211661586583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773255855))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816731) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 38119047188)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39327498320))) (.fork (leaf 5210681) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 44162933309) (leaf 44834103871)) (.fork (leaf 5472915) (.fork (leaf 45639508545) (leaf 46444913219)))) (.fork (.fork (leaf 5751477) (.fork (leaf 47921488455) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffe26e2148f0a7b88506073381d401daf486e1ffc4dc4291994b281fb607ee03a081d081d7c0ebf03bc81ee40f900fc703f481fa81f768fa669e0a5acd0a3c8fff66f2225e809fc049c298953ba828f23ff81ffecde4432d148c58bf83ebe147c8ffe029f14ddd0a60052a052d028180a0007a4696803d590a3c8ffe07ffb37910cb44f78291e026d8a71a04340437047d108f008ee036221b191b1e86c506c701b201b5e0df7036d036ac609485d90795ad5f48d0e9cec079d216a05e74126a0a3c85b047ffb37910cb414ac432f21991197c0665067f81ae01abc219a27138317d0c220c2620dea2db9147e04b27939051e67bc148f0136c53704839a77a86d5c28f90b628ffe26f2218b09ef0523142c3148f0085c04340437047d10d8886c646c7a1b251b2c86c506c701b200d940d970368036bc1b940dee06fb81b681bcc0e16071b836ac0e4206ee038902b68a63a07a4427003cad151c304a42ec94cd08d0e88df02d4016150ba841a105bfa315d171e05c6028d0e1fd132e849a44d3a2b2847b21479147c8c6e47ff03ffd9bc8865a27bc148c50b0c523c052f014400a2237ca0242219051eac88df0854ad5f45e743cea147c8fff66e2137919ef0523142c302c3ca47852d6452f4249828f228f91ffecde44316019689ef004d802990295814b60a5f2355214f81ffc4f780217010d023e886c443632363d0d9286c506c701b200d940daf06fb838581b5606ee056d14b580f4884e00795a1479147c85b147ff03ffd9bc8865a27bc148c50b0c523c2343a26dc11be0f3a45470c1290b5005d902c2ad5f40ba822b21ead4f782918a1618a47804691b783666828f23ff81ffecde4432d107703d254a78a58652c44395039ac0e894a4ea5754b021d3e07ae07bbd293a95b94acd1cae0e8f076d83bde929c18200ec20f96a4d50e7e075d01f181faf494e9b884f78291e14a90a554526a475381f059d1c1efa9b884f78291e01d880fbcce8e1f4f4dc427bc148f008b40eaf67470eaaa6e213de0a4780bce073f83aec1ddc0f6e07eb01f719d1c1f46080288f666e2148f0a4d48411043b821ec10fc087f0483039e80e800745073b239bda502043aa1db136b0217149cc0e72853e056f839799ef0523c02f888ecc156e98805b9c0700828f23ffd9b884de4432d148c50b140b0f02a8c360851f337109ef0523c292ea39980ea2076c07b781ef01ece87b049c2ce46a6e213de0a478525343948395c1cfc0e87039d33a38737548f0a4a08774a3b10fff66f2348c50b14523c2923949151f961130a0f7523c0898523aa921844c291ed37109ef0523c03f083ed99d1c3e7ea1be8ffe270f07e487ff03ffd9bc8d23142c503ad89f883afe1ffc4dc4a45d0ffe26e214891093c072c03a403b581dce077603bc23bd80ee2d18c0edd11a907ff13710a42a8506073381d401dae07b403db01ee11eec0f6667bc13a387afc14791ffc4de4690683f6c1f8e07e92657519ba6e213878a4048bce073f83aec1ddc0f6e07eb01f71a3181f469b8851f8430401d100ec40ef707bb83f5c0fbcd18c1f4f4dc428f7239e81d6c077407b501f841f960fb668c60f9fa8eb81479147ccdc426f23476d1ccc0e9f03a881db01ede07bc07b3b466d09fc078244dd93de09c8c1ec2a3a88e8703b0844c286fc23d9120c07450200a1479147c8fff66f2218b00cb408e728cda13e80a480525027f131e0a37a8411043b81ca80e80072e439ca26ec15b727220800851e451f23ffd9bc8862c032d13de0a35a51b244074c58a7bc1437d08b40eba2724874a8200a14790b628fff66e2137910cb404a0025081288128c0e57074781d241dde081b03b93432e616444c01ffc4dc4272b1462d10ee0729072b839980e780e7e03a0a3a1c0e748e6e67bc4e8e87ff14394a3088e5a03b603ba8a1be1de60a3c8a3e47ff03ffd9b884de44316019689ef0511803a103afc0f7207e403f503eed1f4cd161426c0297ca2c0078a635521544085c11f4436231e200d8a0df71d4e217641e56a50e04db8f3aa8afa25e8b59c3ff80f148f2b47ff01640a2b04e4a1f5f0551029f01479147c85b1463723ff81ffecdc426f2219689ef0042e08fa210d010dc06c443632363d1b2c89b6239bb1e200d8a0d8e03640365c0ad40daf06e5037dc0e000e0e036d01ba41b5607210389041cc753885d91a1881309130ca50e02570251c1e74c6f545d382fec16fe864142f902e381676051104cba15f10ab4c68763428135011d6781618dcce1e2889a31fc0e81437ea1fa897a051f337109ef05108286fa1d441ece87b049c2ce41847b228f99ef009060737b43980a3c8fff66f22196887fe1ce611ec8a3e67bc143b5137650f34483039bd9bd64e4a0e734dc427bc1437d0ea20f67672087b0a6e213de00f08872e03c103a589d1c1e1a26d537ae18dc8ffe063d818f80e8a07ee4200a14790b628fff66e2137910cb408e7283da1280094204a204a301d241dde077c040d81dc9a1964fb90ee10ede42c802b7c0a7c254c021d014791ffecde4432d03b2d76f684fe04db0f1b0161e042e0547142081d9c851e451f23ffd9b884de4432d017c44a5824ef184ba3b3d0bb2509f450b014a40a1c07685e8009af90ed28a2e02388f72d18b6f81a11ec851e451f23ffd9bc8865a09caa37291b968dce46e7a1b141b1c06ca06cb81b501c7e0def071781c980e041c02429a2dd7c4974048443b4214687a001da6147c852e0839a1b510d8a0dca09ca8ece82d8a31b99b884fc4282fa183018340c1b07df341910fa88590029f13de023e886c4436321b141b1c0e0e070b02bdd11d6dea60a3c8fff66f2219689f721f660a3c85b1463723ffd9b884de4432d1404d179e05e802f4817a80b700fba6814941389f723eba0fa4cf7802c811d1c15be053e0c8531d28147ccf78022a14105140cde3611ec8a3e67bc021b823e8d02143622363d0d8a06c80368036dc1b9407000717036ac6ebe060642422297811be1395423ca11a44adc28f914be04de04dd01f49a0348adf029f13de010dc11f4436221b140d9c07003269051e47ffb37910c58065a27bc10d547d753fe00a3c8fff66e2137910c58065a27bc1401d88160fab674707cea6f23400c8d46448f0f9d051e47ffb37109bc8862c032d13de09d1c0fab62fe11e0e26e41479147ccdc426f233de00aa24fe7674702b7c9fd20786427f13fa86ee537ae9ef13f36147ccf7899db0a3e56cb814799bc8cfcc44bd013f80a3c8fff66e2137910cb44f7807cf33f510ad4473744db0161a733c14791ffecde44316019689ef04c3842c34e74a7bc01e118e78856a0e7485d2039b21cb38ee70401447b3371008b808ba045d811780ebc0ec603ac33ee2212517f271c41479147ccde444bd013f8136c0eab42c813df515be053e1c33828f918dccf8527c5a28189baa8a67029713e4c83be09d6461b13e5d1c3e871063d3236380d900a9a070b01c863e6d3de0203419200c4491c8a7bc037791bbe86c506c7038781c7e0e2f3ce7051e47ffb37910cb44f7820a60e9ba7bc01b410da486c50364038781c7e07183db3051e47ffb37910cb444771d5d040142d8a3ff89b880a6a0537814e00a72053a05bf039a80e6c0ea603aa03b681eb60f5e03e201f141f1c0f8f03e4a3e5c0f98040e0208016e80b7807c24898028f974c60f7e67aa816427a9414799bc884fe870f4387428f23ffd9bc8862c032d025e8136c4f482145ca7287ffb3791161e4e90456f810b89e660a9e46fba1bf11bf486c506c701b201c7e0701038c0401c9d268c0e45efaf52828f228f91ffecde4432d017640f2085f1276c213889e424f224298014009dfc0f4f5abe8799a773cf1a8803a18001c7ec96103628c8911b6e256e0a3c8fff66f2219689dfc07995abe93bc91e9ec16243150e9c91b1c0e1607178ea110c0c86d4436b236b90d8a06ca06cb836dc1b940e47037203918a2942fe80c0c8e2e4717a1b141b1c06d4036c836e80dd007011bafc80c828f23ffd9bc8865a02670d5f41e9e8471275d811e52518e9ca147c8a670839a23bc08ec474a436a21b59377806c50365036dc1b940e4703721452851f231b90f448a060234814389d4807996762a299c20e6847623a5272b81b549bbc0320a36381c2c52660a3c8c6e674d8401c395c0641432613aec1e9e85149d6b0a3e4238818a8146c0479481a1c0c82d823ff812bc04c2467fa32f81a0c0686034481a381ace12ad44c7087e1137c04f042273a64851f231b99d344e9b0803872b80c82851c02fe1c408ebd08f6851f231b914ce047623a5272b8377852620c0c855a459daf52a6f2317403e0428f90b20430145330295814b604de026e0800c086811f4436221b191b1e8d964362836380d900d9706fb8367c1c0e0dff0389015b8640739920a3c8a3e66e2026d89cce0f9e47d5a2b7c9cd48a668c470a3e6314a2959c495398c1cdc390181c50550844b0a3e672f01ce09c8c89ba0f250adf100188584712a304e451f337910c58ddc2147c8ffe022d01ca81d1e0e9f075301d681d740ebe43b0888f6723c154671c428f9137643011d5511a92721a3daa180d39051eef0c069c7ca00318c5ba9c82b7044c09c5a4e32271c010e83c2c14791ffecde44316019680ad913860a3c8fff66f221968851738a20a3c8fff66f2219688bf807b26c99051e42d8337910c4241c045b721430094a41c19ba108f6428f231b91ffecdc4059302ca80b2c0b2e039e039ec0eb40eb7077383ba80f680f8703e281f880fcc0fce031e03edd0938051e47ffb37910c58065a03e82164008740f0f66fc215a815be466162f787d6a6f8214f83bce4de4431601c001c1c071a632b051e47ffb37910cb444770fad051e47ffb37109bc8865a02a882b7e42a43ff89b884dd303f701d081d7e077903dc81f240fc807ea07dda3f790b22113088c1040158a588f6828f23ffd9b9f36c672049ef6147ccdc403b603ba81dde077c077da1dc9711a0ede42c84da087ffa15c89b3a858602c403ff89b6807ee03a103afc0ef207b903e481f900fd44b9d1fbd4da8028f23ffd0938447c23bd910c08ef841d222fe8ea4c1f3711ae147c876c077503bbc0ef80efb5c4683b79178e050512a63afa828f23ff81ffecd0e4657819680a420a47029302938149e447c229a12dfc8a9a4d7c474781d240ed80edb03ba03ba81ddc0eef03bca3bdc0ef80efb52a6028f98ef2850402f2444c87ff135009af0c46f0fd34d5426ad31dec8b483a932238910c08ef84470229a8e3981f36200c148304719970286bc465f0ed0d6400040066ada2b7c2958313f422ca1764130ca13e4343455c0fb50ffe03f703afc0f7207c903f24d3c87ff015a89a920fdb03f703af81d7e07b903e401f240fc934fa8ef645a41d49910c08ef84470229a917f41f3734e21ffc41d20fd50ffe269c03f79752e8ffe058d8fa69d49911c44018139c08e3235e90d7c86600663834380d0a4d2a03c6333b87d5428f91f54922a58ff828f92958313f42ec840690bc00bba0797a26191c3c87105c480dde00be20947036281b200f58a2b946e5037b81b8e05000288aa37823d214790c6c8ffe07ffb33910a0c0a0e050781cc81cce0e9e03a801da81dae0f5a07ad81ed01ed607b603dc21ee81eec4ce743160127099d8856a07afb33b80f0284fe8f050a3e44ddc62ba67511e0a6744147909fc47150f03051e47ffa12722a6c11e90c6c8ffe265c22c98164e0594073b839e80eb20eb6077301dd01ed40f8603e201f800fc20fc747e503f2c1ffe91302238a2d6d0c5806a84355232f80cc4065e035601a040d744cbf265d225ea384428f90ad44cba44dd918ac7cfc3c393294fe9a0a3c8ffe2615213e80a480525265681d088ab6851e427f16b382d8b32a50b7c49d27e85051e451f231b999248640039e039ec0eb40eb7077501f140fc40fc603f3110c198f0062c027f01f591e1e89bb2333a15aa4e7c1479147ccc34261b93205179c073e073f81d701d760f6e07c701fb109fc078844dd93152333d31e098fc0ec798ef051e427f131dd0e540ea625fb875682a8c63b828f331cd8bfa84fe881d0a3e6635111f01fb40f9b03b20ed0d0adc31ff7e93051e451f216c109fc4c5c45b583a180e88076207cb83f5c1e2c89bb262a465f851f3314d10ee0e6a073f0396d1376471542b54949a628b29fc3c4c28f9987a856a2624226ec1e0c473b03c2a2b7c3c25310d14d40e6b075391ca078351cec15b6469a03e001e151d5d18b6147c91ca261c118708c581e160aa3273e0a3c8efb427f4427851f218b019763a9343b603bbc1dbc8bc79857461c0ee1254c76a3051e47ffa127008008ffe07ffb2fd108100409022d01ca81d1e0e9f075301d680eb80eba075f21d800ec245a443161302d0ad43a42451f330300e9489bb23158eaa84bd4c06a394b2fdd12f44c06456f8eaaa5ff81479136c042e19542176462643aaa147c84d8053302958085c32a842ec8c8a4755428f90e9489bb8e4d0a3e42d823ff8946a4bcb45b5816d81d0c074403b103bdc1eee0f9703f303f5c1fb6c4704e31a1ae10d748cbe03310197897a24bd765eca26ee5ec51cf029583c5a97a4473c078b21479136cc39a09b0c136147ca23207ffa15b00fb0c6291f4f0400451f216c11ffc0fff65d121028093c093e049f839580e580748076b03b681dce0eeb03bb01de18a68862c25d803b291376466442b61272876fd2ea08e760edf42170ca10939e84d817b604c082b5028f91ffe856c076fb138a4e7c3ff89664447c25bf92e622accea5d4724872143640363e07e428f9970c874903b603b6c1dd40eee077783bed711a4b84076f22f1c97128a5f96af0a3e63bca14125a6517f488612e0e15b72dfa7686856e96fd442f2333878c872bbb39828f32d2c96d4446f20e90ece47526453523be03e6c96da078c65b812cd03ed428f97686b1ff8c470a3e44dd918adda1c1005147c85b14250012841cae0749076d83bb81dde0efb5c4692d5d96b289bb02f211c7c263428f94a891de6147c8770476f22f1c96980ecb63bca1360137404dc2087320da2a18a3e851f2297c96828e5703a483b6c1ddc0eef077da14123bcc147988de41d21d9c8ea4c8a6a477c07cd92ccc0fb4922a239e01e31136d15768c523eaa1ffc062c2593a2f381cfe0ebb077703db81f1c07e2231007e984738100108f4cb1a4407810f010f4042e07372147908740e5b44db3b0f88d483ff81ffecab703a103afc0ef207b903e481f9096148551239da2b5888dcca5a89a516b344bd0c87887d20ffe07d321479147c8ffe23c4026d829581fcf42ed08669176c1e691d8921ab11ab486ae4331032f80cc00cc7034901a581acc0d6a06bd81b041b0e0698035001ae019be0d1e06b78345c1a7e4ac408eb01638151c48bf03d2226f8140c48d807ab211c4086811f4436221b191b1e86c94362836380d9006ca0368038581b5607060839815c408f28b0642d410b1823d214790c6c8fff6167a16680b3208fb5da7818e9145e0630590f8528a5279296c94ce4a812558a3e3e53952a30954a07d603d901ce41d5c0785590f12a080f9cc89442ecb132856d927210e68075103c12c8780b62c89443d82176423e886c446cb22a380b1c06c506cb837dc1c5c0712054f229f816fe9cee42f88f1e82d8a31b9179e074003af03eb90f12b21e244a21764c85415aa3a3425e894fc843a0fa508f66539129e094e0890624a1873982b502b6c0fac07b2039c83aba33043d7894d81f0294d688f6424083ab915b7273e8cce856a225a1250e316410050b6284a0025081db01dd40eef03b83296594b88bca1dbd471d61554a151fff43e988f1040142d8a1280094204a2072d01d240ed80eea0777c744851f2136014cc0a56052f826ec1374074c076701e401cbc4a3f03c9311b98844bb4b4b950f2a021701df96550879142ec82b7c1e3c0f271914879182d8a31b91ffc0b7b02df018200c180c1a060d8183818f6063e074381d141d8c0ef607cb03f580b7207ee5fa1327401e2ec3e9250d2154415b728521ffe87d9625322b5888f111ba0ad91cee0a3c842e24e803c5d0fa891f4443701b110d8c86c506c711e20136c31ac46db837781c2c476824f02c0316550c3e923b91223c0d588d5a46ada1ab90bb40bb6065f019800cc40cc70f3481638151c0d2a034c01a800d6206b806bf835bc1af60d3f02c22475811dc08eb245f88db83d343ef90a3c87d4429f0164023e886c44362826d81bee0e0e057ba11a46f6ec8960a3c84fe8495043a0fa949c9439601d201db40ee72314876e88d4810050b62c9554537814e00a72053a039b01d500f8a040e02dd02aec1efc851e451f210b808740f0744db013f88ed0499703e121640934c49924298828180a00309743d123d3d0bb2bf42147c8a670297041cd11de06d44362838380e34079042bd22bdd0be20b3b117c861ca44a217640b1c0a9e4a11b09783e121640930a8e3f4362837dc153c85d903c8294380be2079945fd49618803925dd08d2309742ec81e414a1c0799451f231b90be2050e0e5708d64e18c28f918dc87a25bad217645fa0343107a7b05890f20a50e0261211c40c5405f103cca12b80c828519028885b6d0d8ae9aa11ec8e3f4390239190d8a0d8e06cb81c001c0e0dae1baf8ca2056741479928684fe24a3b12d8080288f664a4a21ec087c087f24918e6fa260918ae49d41cb81d2c0f0f23148784a42a215c8085c48a7249a839bc1d56493944bd05d1d7b6c1e110a3c8abb04db36258200a23d90b62c8aa248d221ec087c087f249181cb9643c489442c7017648e8647e1248d85ea086f416c51794474323f09246c16fe85ee053f47df82fd30e78200a23d923e8845c045d022ec08bc491144bd389b828f228f90b628e96590f10fa48ee4486823c412251136c474642ec81768176c219a644791d0c3cd23b124356235690d5c8662065f01980198e0a8e02c701a581acc0d6a06bd81b041b0e0698035001ae019be0d1e06b78345c1a7e373948eb029f8917e0b7f474da26f80bf40a06246c121790e9c8e2e462b200b828f218d91ffc0fff64642184018b4063a4515813c509e084b104af0236d17de05a60ca30400431b23ffd0c608c3f031d2166415d491dd0aed063647ff03ffd09c40c270318230ec91668c3f05ed018e90b3265360a3c86364623b04290c9c04ae02942130109487eba1b2cc62e46cbc3e0847b231b9165605960597039ec1d6e0c7a03e8247d10d8c8d8e0703838581c6e484a0547016389122495e0a3c89b60a5632a88583211c462bcec680a3c8fff44db052b06550b00c42ed02ed8859e86ac46ad321e00b580599065f01980769e06b8034d01a880c6085458ed3047a428f23ffd136c14ac19542c031859e8d5a42d6016680cc008fb4b29819e845a8e1f225561e4e0ceca19c1197c06ac035e0866887da1e503c8f0a3e4302a303914bc1007471fa1b141bbc071a0de009d6847b231b990908b2a0597039ec1d6e0fb743e8214fa424c2a3e33147812331d1f788fe8480903c223aac1f3c879142f88bdc1111c0446122a8bdb50bb205e105dd8926d3c448e1e4388292640c0006c503640921c1b940e4706d58371c0e42328e03c8a11e911ec851e451f217c45ee09c02532482238167624ba028881e690990048447a32325d272a8490126403078128e08fb43192285c0d70a4d219453e4a847b212114720d0c28fee0786429f0c899203485e005dd0dcbc1c3c8710436281b201b6e0dca07238371c0e42375d0efd0bca0bd4119ca317c100511ec887b021f021fc0e5c8e764737a14f8179447df42f702f7c0b62c7430ef202dfd151e0ace47032e884703c92ac55bc100511ec897a23d7217648f94887b043f839d91cde901a429f038790d8a0700055ba17c472f419050b088ca7160d051e44db11e208ed014ac1b12a40690bc00bba1b97838790e208712436281b201b2e0db706e50391c1b8e072106cb094388f6091f45bae874c879331b9879b414792f5047a70737826d88f1047846c4b462e8f350c6e470f2387d0e2086c506c701b201c1c0e2e070b01c846d9d0fb2080288f6451f216c58f0c887b043f839d90a7c0590054f31d0c151e303c45bfa32dc197405ee31f90fff456bc74688fa2ea703ac51da0a5646c547d5c1479136c123350dd086b529f434aa75261d920b6285be7e85040142d8a1280094204a203be47449c7c85b1835421aa9197c0662035601af00d743b1250cd43ed85730afe823d214790b60863647ffa1979197e866143322c878197c06600331019941a5406a806b581ae01a9c0d7b06af086684ab206324318a2db96e82373b030f0890c30a428f914ce351220e70bca3215051e427f47379dbd8ecb870f21c410d8a06c8071701c84200e83fe12f519920aa244e14e000bd3a29ec1479136c46251d99219790cc28664465f019880cca06a806bd83578433518a289c21d5a0ea40f868cc90ffe022d03a7c0eb40eba075f21d857bbc36f92844c2a21b7c86e0436281b201c7e0718080382b6d268428f90c6c8ffe2384218200c700639074301d100ec40fd707eda26ee333c3ff88dc084c5237fa399c0ea007b603dc23dd97bb43ff88dda07ee03a103afc0fd446f648d9a4005b9b43ff87d3428f98de0852902880bce84d7c28f98d0ec685338b0bca073791b9d0e520e7e0743af768755c6e482f882fe8e2dc1f508dc287e15eed46688ccf0a3e47ff11a4c8d3446bf236b21d400f708f7604ddc6b9a367a1ca40e900ea7075b03aec8cca3aba147c8a07021d11a8c1cdc0f9f08d491aa9137646b947eb03ff81dec0fcb03f7313443ecc14181ccc0ed603d703da81edd199a147c8c6e4503810e88d460f5f08d4839b81f3e46aa6352a2f3818fc077621f88fae87ff01de00fc807e921aa8faf873703e7e33243ffd161e07be07cf839b81ebe07d103b7111b83e7421dc0e580e670735839e81cfe46650e7344b4051f23ff88d108877039481cf01cfc07414743826ed7bad1a08b59c23d98d061212114c2f3a60e89cec851f226ec8cde4679233aa2c981cf40eb607e5af75873381d400f680f765eeb4673421d0e6f821d467198250758875581f52333c1d000ebc1aaf436221b141c5c0adb37ef0bca0fa544b48cc907b262fe44e1a25b466097da055a82fd0acba26887d688d4919090b0c461d021d01479147c8fff44738281c8c4e865a229a014791ffec64c432d0162808740fa783b13a9307ef810b808740a3e44738281c5eee46275d4287da828f23ffd8c54463c432d010e9da1d18e222d4147909f405248c39062c231921db96e84900761850721a310118b50aa31346236699ed70fd2f77021d07ce85e530dca2408fa7856fc6239d7d86328ba403e9d78341ae129f4c13623e8a00310b0a1af851f2880886021f4608741f4611ce0ffe22d8216188c12849e072b83a3c1dae076c076d81dd01dd40eef03bca3bdc0ef845fc12a63b7f87ff117ec8bdc8506073303a7c1dac07ae07b501ee51eee45fc1d498f7ba2f80fff87ff03ffd10ee072a03960399c1cd60e7a03a121d10821a862c0587c3de87ff117901d7c0ebf07e381f900fd445e522340fde83164595828f23ffd8b6c862c027f027ec09f80b0f229c9172c8bae8b2603e245c5a2e8117150e78075a077381ed00fcd11ba1cd40ea6076d03d6c1f2f11ba08b4072903a401d401d6c076288dd45bf473f03ae80eec07b603f0c596a2cd116e108740eaa07af839b81f4f0bfe0f020f16893b3f4220e90ea4c1f36076403f4446b8200211e91ffc45a142040102408f808fa074783af90ec045a31d498ec7831606c56270c14791ffc459843ba03f1d88e284fe0787210e87cfc3ffd0ad916261faf0fba1ffc0fdb03a081d081d7e077803bc81ee00f7207c803e481f921f741005147c85b162a0911f08a68454d22aa225e88ab6c56e42500128409440e5703a481db01db60eea077783bdc0ef83b7b5796826e809b8410e6e9b3b391fa1107487686c4701d498bcb41f340f9b03b201fa01ef640ea451f213701e7cc10e731f410e748314ac74830ffe03f703afc0ef207b903e481f91fc143ff88aa20ebf88b50a3e62a60ea4c0ec9116a1ffd11fe0ed80eea077781df01df68ede4765ae2340bc8059204ddbafa828f218b009fc44f98a7945300ee34537229c85ab6270c1ef908743c1a0f02843a1ebf3a931f350ffe024f01de175263bea080085b047ff01278127c093f072b01cb00e900ed6076d03b9c0eec0778477b01010080c05b4028f23ffd0b300b5f435421aa50d548d57465f019800cc40665067381af019de0d3a0359019a01a5e4509427f44f9828f218d989c608e72274818e989f68a4603b7313f1086484c142ecb771a2721959a27b913e089c83b2a12f4781a08f4851e431b23ff889d405284fff8193811f686304443012290bd91396361c10ca0c20063242ec8ddc43b7415d0557c10e83b7428f913741d9a89b88e57074783b798948ebe21ffc44d103a081d081d7c0ebf03dc81f240fc844a42205878aa266221dc0e540e6f625216b482d8a31b98960c4b1226122dec18f6063e074383b1a205d130108743aae0b628c6e625ca2de818fc0c7f073f440ba25ba10e87bf512d508741f428966843a0f6144830737440b821d0eaaa247b128d894c44892252211681d3e0ea603ad03aea24743a1c0ec2431588590e9603c483c3c1e2e07820783c48e828f213e80a4809fe027f027ec09f80e5b03a503a580f120f0f03c103c1e185ced203c25122415f40a3e6237288f6180c100108f4851e421e021e87618396e147c89bb05e5015b986e43b5c0f70ba931ef5040147ff01044821a1d0a88e63ffe1ffec42c458786c5618ac1660859f0d0a75263f3e75263f7e75261fb20a3c8fff432d442c851f2c7fc81d43eaa0a3c8ffe07ffa1fb80e8407c9058f01270752ea3924390a1b201b1e11f476870a3e47ff1112d0ed80eea077781de50ef80efb5c4683b2d0bc809bb102202c79d7d43ff8887c07ee03a101ee40f9207e403f503f790f148b1e1d4ba73791c9510cc22603a931fa110434885e0fda07cd83dec1f54b8aa86c3051e47ffaeb003f44ea4c3f4428f9752609bb0f19062c21ef10ff9884cc28b1d7c0edea20fb0a2c1d56843a1d2d0f0f03c103c1e1aac1479882e84fa027f110442d6a173b22074355889803ffd0ad8428b179691041870e3dfa2e76440d4b5b07b0a20525ad487be28fa147cc3ff03c230d55140c41db477fb07510bb2042e1cc796d6a145872e87ff01fb80e840ebf03bc81ee40f9207e403f510a2c0f148a3e4503c29b851f2ed2087be1e2609f50d5637fa18da0c829007085b8c0e831b233a90cec866203328ed854b8cbb1246bf1bfb8389101a8503c35587ffa16180b14058802b610d3c0a3c8fff424e010050a3c85b147ff10e29094004a10251025180ef28772476f210e81d9684fe02b703fad0ffc0ffb028f30d81136c37370a56221780860065e465fa1985198c8a8e065f019800cc40cc7066b819b819dc0d2a034c01a700d5006b1066f819e81a1c0d1e034d01ad019d4068406bd8345c0a8841ef04df03fa90ed0846403fa23fe808d207f143fe01fd91fee0fee47f7b0e3d1fed0d5a0ff407f903fc03f9912f61fca870a8f7e61c3010e8783c10ba1b0428f91ffc437603a103afc0f7207e421aaa13e8140e0a0603c521479136c373784110a3e421710d750874435f21b210d9886d84355452fc36ba1b00f0fa1aaa13e886cec2441e2f200386c5051e61a50e96828f30d2839750d802326e26e8694147a0a3cc34a0f05051e473783aac0f6007d003ea10d2a17dc26387f3c3ffd11ce431361a310d250b1007d2428f210b808740789427f424483e9210e885161e261ffe8b0f03e9215b218bc100108f485b0431b23ffd0b3042b5590f0ec6876963b2861640ec940c64a5c6616aa80700d728662065f019800cf006aa06b501b041abe0cfa035082d6d767e8b47032282a9817ae08fb618602ba916dcadfc023102bec102c894e85b94315021d0789828f213fa16f41479853e85240292813f813f604fc861742e50b6142ff861106c806c791b387ffa10b88494056c0b59a472c8600a0036ee31748646b0fff42c3016200ad90be6147c8ffe85eb0a3e47ff1092885e40fa643c2226ee0ec428f923e8843a036223bfd0f00878643629094d08d204710368014c823cc188016dc8636461f0dd040c748bd774f342a70862c2a9828f23ff8433409660260a2e9909b217e20b608fff435001aa00d7042cd16b742a72164219a8318218c90b9c057e192d8b6e823d214790c6c8fff43562356d197c0662035401ae01af60b5b45a382d1811f6863a450d018407ea018c208f48fff5da5816607650a5c64331019e00d5406c105ada974c817c88684334ecba19d486764331019941ab625c65db0a35f9ba0c2be884c0429b6145c24aa14c30a2c23965ace850a843a08fa21b111b1e8d96436281b201b2e0e2e039081c488510851e47ffa1271dab43ff80f14901a2315051e47ff03ffd1f4cc27f424e3b4883c2214791ffe849c02b6109d8085c08670b853235828f213680f22879a4d57a219c086c06c443632363d2e1406c506c701b201bdc0e2e0727836ac0e42107308038bc3dc7e414791ffc0fff42c301620085c424221221092884a60fa6424e015b20ec43ff80874043408fa21e290d888d8f46cb245948c85074c3ea428f909c404690c9da14a5b92c1479136d086a147c84d82109a1378137604dc211cb08e184343c5e84341e12086811f448b281b110d8c8d8f46cb21b141b1c06c806cb837dc1b3e0e0706ff81c480aa0421a0a4ba23d90b628a8e02b70c89514fe0b7f42fd02b3915968498114f051e47ffa12700ad8366a1b6621389bedc14791ffc0fff47d3210e80f14849c02b60d9a8841084e26d990ffe03d22df6d2958865e465fa1985197c066003310335c19dc0d2a034c01a700d5006b1066f819e81a1c0d1e035a033a80d080d7b028f218d91ffe84e21d7425e8d0a2c089a029421430131c063a42692d4400b4c0bea7a090a3e450f818684eb415aa0e7c28f9140e05000f010a3e43c225d20140ebc1a38008e0e08743c5e75263f6a119c04684b61051e47ff03ffd0fc841c842c5026da0e2c3ff815b43b551f5f0fff42c402c3c8369067a13bc13060c6c8c3f1e37863a828f218d91a5406b802942317d14560c261e59863a87ff0e1dd0aa20abb0b51adf6d2958865e465fa1985197c06600331034a81a1c0d1e067501a101af6d5ca147c8c6e43292f59a0ba014791ffc0abb056d03ebd6fb696654a5621979197e86614332232f80cc0066203328335c19dc0d2a034c01a700d5006b1035c034380d68068406af0eba1131c219a028b0226818be852844cfa1349184c06111ecb012c05f743ff81876410a43170316c095c414602612f73119fe8662065f0336808b2845853d602b682d463ebe08028a3e42d8a14e00a7407cc02de03d3d0a00058e0238816111c2c8e174386236380d940d9706ed01b780de804e073ad0fff42170dedc70ea856c19138eae828f218d91ffe94ac4218100510cbc86614663228fc0c9c0cbe03310331c8218866e034601ac41afe0d7b068b812940c7489bf2095a27390ad8705208f486364a5621979197e86614663232f80cc0066206638335c0cdc0cee034601a600d3806a80358835fc1a9c0d3706bd8345c0c7489bf04e7270518216231e6e8852b275263a3a26ee130611ee5106147c8ffe1fe202be881ea07ee03a103afc0ef207c907ab211c40a0040fb08fa0fa6836321b251b1c06ca06f301bb9d4c4239c7fe240e91fa10ea4c1d1c076407ed03e6c64003b4342b73f49851f218b081c2079143e9039bc1374042e6eb3047a428f228f90b628636463723ffd810685880613897190cc40cea03420343c0d2c06aa06bd826380a508a1602860285c0c7488fb464d0326c16b68b5e4597816600ad440980f0e10278817240ba430701d16025502ce056428f91e9e879942c7014000a32fd3a147c85b14637217a80f54beb5428c879c8200a23d9813a887b021f021f810fe0e5e439ca397d2de805f1080d073a17d9c5ac051f41638626485d902f0010b9bd9c100511ec8a3e4209022e81176075e076301d390e988eae4280026e813de86f246f321b141b1c0e2e070f81c80f6cc100511ec8a3e42c7101a9082408ba045d81d781d8c074e43a621400137409ef4379237990d8a0d8e07170387c0e40101a0803815b880bc100511ec8a3e6028221ec10fc074003a2810300e628e5e4280011c413743a9a4362836dc1b94134d4953828580a523f2e10dd0397d085c9afa147c85b146373011916f6060e07aba140008e21e7613df0401451f216c518dcc032200ea2f3c0bd405b803d523ca90a00047104dd0ea690d8a0db706e5079e10a52d91a080288f6451f216c50a70053a03e123d3d7f4a850002388295c0a343a9a42c221b141c2c86d006c7011e51b54412a147cc01a452fc015851f3005514ac09ba0f3c0f1b9ff9216c12958c00c4332230987f7a8665030f26d3828f216c10c6c94ac4218019790cc28cc6433224e71197c06620663819940a180a17033701a301af60d1706af0231c0c7489bf030f065104e7cdeddbb8c10050a3c8a3e42d8a128009440946072d01d241dde077c03b4a140008e209ef4379237990d8a0d8e06e5036a80e40107308038ff35085c254c1dbda316c0c5c3dcc4767219885e6806961ed1b89a877da3b79147c8bc702c9031a975f4871c452b25c8828f218d9144e0a3f03270fde5183cfece197e86614332219800cc4066506b7835ec1abc373b188d06365fd02316c0c222f46431d232f81af68cff035c019880cc20d5b0a5630c7851f21f091e9e859002803f4e8200a28f90b628ffe1fc42128009440946072d01d241dde077943be01da51df6b88d0280013d90de486c5038e018d10b0c254c76f70ffe1fbf81fb80e840ebf03e481fa81fbcbf411f4d3a93074701d900f588f9b1fa2bb4382d82fd0d0b9c08e71fb5018891adc8d6f465f019800d18068a06ad026fc5ec62dba0c6ca19a45db018b80d588d5a46ada1ab9197c066003310331c0cdc068c0358835fc1ade0d7b068b8311d0c7489bf04e7213997ea025ca38290fff42ccbf3f8200a16c50a70053a1fa20f4f821a047d122ca25b61e5f3f0c147d04716c873f187e5f3a930fe105921c3b3a978200216c11ffe8698035001aa01afe2f6a45ada32390afc0aea42bb21060170c0aa614f50afa7e490c6e5f5e813d909c08dda46eda36380d9006e90390beb682d8231191adc8d6f465f0198019fe0cbf06ad0f9d90ba414ac0985063647ffa239c7df485881f882fa3c7db418ea0b60beaa42d90fb69f85c1400f3c411e90c6c863a52af235e91af68cbe0330019880cdc068c0693834584bfe851844df81291f5fc11e90c64a4c812e321ae10d728d764331032f80cc00cc7067b01a501a9e06aa06bd81a240d580d6e066f034680d04388944df8f941139c84e65f39812900a3088f7116a08c7823d216c11ffebe921f55217487d808cff434021a0926ee8cbe03300331c094806890693033781a340d7604df814610c6489ce447b81620463c10b82614273911ee231e18dc8de646f3a36380d90072003750f1b8320c28f90b628c6e42f401ea90f38850004d5a11c40dd486c85e610fff5f5021ab11ab48cbe033001ae01ade063245878c478200216c11ffe8b6e5f3b21294161e1377031922619098286b844238dc9825a414790a2c3e774200216c11af48d7b435f219800cc40cc70687035bc0cc20d1606ad897fd6f8a868504df8129012f6098e1f2822059173e042209a33e717cb50c475f0ca4ed06b7419781a0cf9220b608fff4356235691ab68cbe03300198819ae0cee067f81a600d3806a8035881ae01afe0d6f031922c3c188e85d21f1184c29f19a32f80cbc0d06034301a241adc09bf1f282f915f24416c11ffe8b6e4623a1294161e04e657bf863282d821748173ef8ea080085b049bba12940948098e05b7220590ba40b9f044b84d182002ca49098284a404c70205908448bfa1ffe8cd70677033fc0d180698034e01aa00d6206b806bf8ca490c648b0f1f0caef3c08f48fff467501a101a1e0d3706a7823ed0b383e1144f705b045b72311d094a0d6f4273219800d1426fe0b608ffe02d901748173e04c142520263817b484d1445594418200a11e911ec8a3e42d8a18d91ffc0fff425001288128c0e5a03a483bbc0ef2877c03b4aeded0b0c3b7f42c401dc90a00047104f5a1bc91bcc86c506c701b401b940dea06f7036a80e4010730803811e50a68842e045f02338090884901ee62198819d4067806bd81b0411f6863a43210167044f68a26424522f59949c356dbe2c14790c6cbd461ebca1844184c3db44513827ad1bce86c80375010b853ce0ecf4517018e90d788d7b465f0198819fe0d5b6525051e5ed421af11af68cbe0331033fc1a5406610294227282958261a0c6c863a5ed103b3d17f4f54e142c14a20a3c85b05ecb014a11a548cbe068301a180d580b6e425802fa92d4414790b608a1704e50f62c09828cff465f01ab06afe8bea16dd047a42d823ffd0960095f05b7235691ab6866003310337c0cf40d860675011b811f685a60ffb0651823d214790c6cbbad462fa19880d7086b946bb233a81a1e069606bd8361c197c06600663819780d1206ac066f034680d0409bf1ea7014a10a180a17031d223ed37c6065145f38f54c1d9eb29252f5a5aac463c28f90a3209eb44d5a52cc6f3c1479144e0a3f04f5a27390de48de6445f1bb6851f21764433485da062f01ab11ab48d5b465f019800cc40d2a06bf8337c0cf40d0e035a0361819d4068406bd83b39131c3d220767a146413d686f246f321b141b1c0e2e03900401c754085f0181f051e431b23ffd7a228a27051f828b813d6a2c4431d21bc90b38227b436282f581c5c252c181f047a428f218d91ffe852842860285c0c7488fb42d3019450bec089a0200296d11256842608dd3c961e62a176443348c5e0356235691ab68cbe0330019881a540d7f0687034781b0c0cea0342035ec792e847a428f218d91ffebcd8031d219080a1821ba4513828a86eb088fb43628167044f68e2e05eb0303d4a583b3a08f4851e463723ffd0c980a2b029423b39142c0a17047da16980ca28be7126e830396eb68e2e42f81cd0828f216c10c6cbc98430883098796a8cff465f01ab00d780b6e431d212c814563c9c40192af45e55a16c10d788d7b465f019881a54066106adbbaa828f216c10c6c863a45158f27d197c0d2a02942f2710964256116dd05b0434701ab1dd4c2718139404f0514c84c19e130c5f9ab90ecf823d214790c6c8fff4317030fc0c420c5b1e37818e90c84050c1e382198819d406960360814a171fc0a27051503b3d779ab758447da1b14090a059c113da1b381b940dea05eb0289909988439022422b7d277cef1c2d84f1586bdc28f90a3880360a3c8a3e4298814a814b40a06028001da10ed289b6031b2f0140adc3c584317030fc0c420c5b1de68ef45defcf06c78a686620330852b1dfb411e90a3c863647ff03ffd19d40684068781a581ad40d7b06c3818e914560528450b8263811f685a60328af07c784c0c5f461302718786214ac157a2d5f419fe8bef465f012c80d1c13c20b60865e465fa1991197c06600332833fc1a3c0d5e0a0d0b6e835c235d9197c0cc7032f01a082958820a4334ba7f46ad2ed41a88411e90a3c8fff4321018440a183bad4331033a80d2c06c102942e3f814540ecf447dadd6117f4059c113da1b1417ac8c1608f4851e47ffaef6077be3b981dfb2198819d4069603608efcd0c84061102863bba83408356c4334820a0a3c86364637235ec1b0e063a4326028ac73c08be702fb03b391d9e89ab437421ba50d8a0d8e06e501c81798c18d90c5c0c3f03108316c779a3a6b55e906365dd7218b8187e0621062d8ef340c748d7b433101984a56414790b60864202860ef010cc40681068d8356c16dc84a51ba2a13b8260c11e90a3c8fff467501a580d8205285c7f028a81d9e88fb5bac2167044f686c505eb03728132e3b3a773052b21ab606ba10cd0c5f9d3e3ba585b7212c8098289c709e10400428f218d90982882b04e382728102c85284423028ac09e4a6450c75051e42d8218d91ffe865e465fa19850cc88cbe0330019880cca06b806c3035ec1abc219a062fa1844184c13b1431d22db90b4a0a2a37f10efb5c468811070f0ebea76f23adc76df051e451f23ffd195e065a077da3b79178e05920282bafa828f2ed75711a84fe1db38ed804b18842e4b5b051e426c83b391d9ea52c45ff24dd86adbb1c87ffa10b815aec6b20a3c8fff455d83b7976a884fe12c6215b06e88ecca1df68bc7102201649d7d4198068f416c10c6c8620061f200787ffa16600c20eca20a3c8fff5da0a19681dbc0ffe1d978fa687ffa15b1d9dc11e91ffe8b36113da34e87ff0ecdc7d343ff876141d061dbc0e6e07550bd0c765e851e44db052b18d64ea4c7d5470004b729bd64318a1aa12170dd060c6cbb1a031d23ffd187c0b4605ada1aa10d548cbe033101ab00d74219a0c6306bc46bda32f80cc406b806ad8ec49433492920b608d5b190725c6822b2c0313812335e09fc3b090a3d3a930e8d09b60457a335d19b48cdb465f01988198e06ac035e01ae84b8c8d5610cd0dccc318c18b075baebde08743b2e0802851e42d8a3ffd09383a9344130128009440e5a040d82dd81dbc8afa1d5fbadb823d252b108600cbf4330a19800cc40d4e0675034dc1af652de7578856e1dbd0a3e47672eb3d0be23a465bada38bd0a1c051106c70e77d1c6c30ea18dc8a8e0a348e299150c86fa46fb21b141b1c0e3f0717838e80c828c0f46478c6b824e3a9382b901630757611307527051e47ffa12781cae0e8f076b83b6c0ee80eee077b8127070f00a3e4843095101d9c8ede5d2301dc11ffe88e70217015b07544398f71010cda5d3daf2d8637219056eb085fc5ee9053e056d3225837601bc809c027be1ffc0fa64ce225d99c3dc1005147c85b1465d8e98914de053807af01f141f1e07cc1d318e9e10adc3dfa7476147a11ec88ce0475812110b502c1a0b608ffe05cd8bef82590b6e858b219886a3c657c7ffc28f974e6050507bf21649c5342f1c7bf428f918dc8dc60390013200c8285116c9310b919ff0db706e5037b81c5c095b1336860685cf8bee84dd079082d8a31b974ae8bcf02f401d000ebc3a5945e387d2851f24de0c3d428f9742a8bc71d26239ec1d6e0fce028281648147cb1a4746105b146372e8e50c18074507633a44851f226e8e4c41648405a696e0ad81d5a1ffe856c1bb70c8895e5a11c674750526743b38bd08b30b1b1d17a1cd00ea20a3e428283c79147c89ba02b7387d851f2e8a913740e5e03a619c490220e8910adc20da10ff881f472f467110e98856e6fb906c506c7038b80e406fe60a3c8fff432c019640a420a4705270a4196a94100511ec8a3e46372e484733485861c8083aa873c2845c045d0117809020482076302068103e047e03ac214146c7c39bd023ca11500a5c3640043b217905450937e103721c711c7486c506c701c281bec0e0f03920e7994cde0641485b818110ab005590af505b148f421505216805c90c09204473b12f441fff0c6e471721c610d8a06c8071f838ecd81c1ec00fa8e75608e270220fa039bf1ce801e110bc8a1f2080288f6443b821ec087c087e03960399c1cd60e7a073f81d10103c08ff073b29c7c085c9e5212f40e6f736d0e3f4390a1b140d90071c038809c1084f43e9c0a3c8fff43df03e790edc07d107af83e7c1cdc09b602170ac710f22856a02b602b5c725425f543e72d89520e605dc02f8827e813ee0f4651a607a89cc6828f90f6011ab03ea03aac1cde07d007cf21e110a08bcba0a3c84da4b9f097a03e883d7c0fa0076e1ca101ec01d5607be03ea039bc1f3c8f9f073703aa81f4e3901021701479147c89b6028281479147cb95d44fd027dc1e8c87a842c881e450a1c223b5382238790e2087114de4a1b140d9006ca052b81b401bbc0dee038e036ac0ddce50e6c4ab20710f001e6908b284584ca08226c089813fa1329232f819fe040042c88e529105c098642eca6e18200211e90a3c88165118271e9121ea69e710428fa0ad407b0073783aac1cdc0eaa03df01f501f3c8f9f07d38e4040a3c8fff42b6026d815ae07ce5c95041cc147c85051101a1771c84c1b511b568dae436281b201b2e0e2e0388039197a641f50720085e4138221c410d90072107af83e9c0fa00eaa073701f440f088a3e43df01ec01d560e6f03b703e7c0a0a042e16cbaaef8217014796c4a89fa04fb83d19712c1ea2273852b25b2e28fa147cad9771fb13380a3d0b1e71f10a3e46372bc6829a449651dc43e7c71de856a051f21ec00fa00505106d087fd4dec3e9c1d5420441c73a3aac0fa00e6f03d8287c821738e48330a87b17b2ce3690f7c07b00755839bc0fa0076e03e883d7c1cdcb6820fa038b103e881ec01cdc37290200214790f088e6f03b7026d8718c8521052381498238c939c14830e2ddb12cbd945f582f6c17be8c13408b084595c5e8c3143e743ffd0b3011dc022102d7d46bedd5608b08d7e422601994102c867643ed040042d8229ac0a6c0e6b075381eb8890c3ff82684078c45e50fde863722a791bee8dfa46fda1b140d9006ca071f81c600e3c82560874784a147c8534427b25ab86f748cc11a6428f90a64362d20e7043408b2b229851f2299c3d0441ce147c8ffe03bca32ec77dc11e90c6c8fff5791087a016bc8650447f26b34294993b89ec8ecf846f09eb856fa1af905591f4846d092b82d8a17780bc42dfe178e3b7a15b43ebe3bd68e4a08a8383002c70e14070b20a3e5c3323ab90ec8b1fc465d8141437a2b15944dd074c90b08e18c33881f6a70c21bd163f90a3e5c2d83cbd137425b60bd43156851f2141587b428f90b628c6e45e7817a00ebc0fda465d861e0603c28f90b628c6e43160c6b1708a8bcf03af03eb91e5489ba32150a3e47ffa1620707e0eae1be80792851f2e0e90e98b15544dd17a8851f28584433831fc432f232f819ae0f26422ca110188bc100108f485b0431b23ffd0aa237ec17968bdb037621bd118268c399644499f0022ca47700cc40442068f8c31c102c9618444b01094084804a5047da13093c788ce7433a2bd850b9c0cbe033001aa01a9c1bd605afa93510b30064c0328027980b1c37f3051f2dfdd0ec8874c590621d611976050504dd02fe9ba6428f942c237cf44dd3004851f216c518dc85e807ed232ec0a0a97ce147c8586055d8df6c6fc6875e0795226e830f06fde147cb7d343b221d311976050504dd0993103ec3ffd161e05880ac021108110c19a210cd37be851f285846f9689ba62650fff42cc03cbd6f8e3c9a33883cbe147c8c6e4238b7bb851f232ed03dc16c10d0206ba04c32130918be84a546df16a352e7a4d9194944aa008f286414288b63a82ec81780178e058e02d8a31b96f3a860c060d0306c1d8c07f059540dea07df42a382c2447d115360a9a036221b190d8a0d8e07070385815ee88eb0b090401447b231b96f1a845c022f01d780ec8901a5954038790eb086c5070701c6815365bde147c85b146372800d179e05e802f50dde40adc11f4443701b110d8a0db706e5038b812b60606452f0265c79544de051f417c4131c1c5b45f382fe843f03cfa13743c9a0adcc4ca14ac0a5f62f10400423d21af11af68d7e465f019880cca0cd70330819d808b091dc022cad52447dc1678111c2aea0be214523c451cb0181f3096644b0abb6c4b0c6e4374038fd345c100108f48fff4ded823ed0b5c889609b786a892e78f1a863724218392c06044853217c039a01c72184c139a1ffe856c5e87072c5f4505b0431b230f80c40063a460f8b6e82d8292ec31b45ea054f4509080d4dca828f416c5177c0bc616ff063647ffa2d7d22462d7a0bc00c060300018041774788a136cd9aa0a3c878144db21de865f067e847b214791ffc0fff5b78047d10d888d8f4364a1b140d9006ca0217010e80da00daf06db837781b5607210377011e56de288df0238832bc200e23920242213841eac8fdb03a083af80ef007b803e403f1c0fd20fde43c5213a913ac84fc024e026d8186c2f624e7603ebd0ad8366a6d9936e16da3054808fa216c50d888d9643628365c152e06d0070701c4808f28b7f457f830d857bcdb04087411f4421a021b80d889e7048b281b14435e25b606fb838ac5e700a9e453fa00a87ff01fa86d82da6a0c340b3b0af904004ac022218088415d5040b2585c334416c718732bd398d4428f90b628c6e48fa210d00874054e02a601b110d8c8d8f4364a36590d8a0d8e036401b281b2e06d006ef037b81b76071406d581c840ddc0712023ca64ed08e204e104eb21868186c064145bfa14701956065424a708f6451f216c518dc91f4421a010e4087406c443632363d0d928d964362836380d9006ca06cb81b401b5e0db706ef037b81b3e0e0706d5837fc0e4206ee0389011e5327688df02388121109c204ea44eb21868186c064145bfabd890a380cab02a4073b0114e506e6cce94ac4ab2af438ab299f0847b216c523e8886e021d01b111b1e86c9436281b200d9406d006d7836dc1bbc0df706d581bb808f28a9e446f811c4090884e10e7607884275447d1086811654b770401436e0372c13348997441d895b82c2213e14b8e1c320d98b63c63fd06d05443a1b141c3c9c12080288f6451f2233808d00484428d014d11bdc86c5036205b6d10ac209e0da88dab46d721b140d900d97071701c40f3d41479147c8f7e075581f500fa0345803e72d7e114ce052e1b0b03ea96a8e85216ad5051e47ffa196811ce1073436a21b591b5c86c503650365c0ad80dca0372039185b3485d919540560108800442044301e453344345d42670d7e85e9cc6aa1ffe8b0f2ccb0a3e47ffad599144e052a02960d5a86a8e0faa44738d6e80ad835dc52e7a976d19ae8cda42c402c3c197c06620ac021ab00d0204420443086686524585e147c8fff43cd214640f50b5cb42ec8b669646a8e3f4390a1620161e06c5036401b301b1e69061ffeb2a80ac021108110c35c2557a2bf41161ed56608008fff4aea82059096204c251cfa2c3cb0bc2b783d0a2b0b5148888440bb232a807cf2d6701e8c84691ace8d6ac0f34b5710f2335a51ad381ea1645888ea12bc239f09850586023ca235c08e207a844af013093c1c33fe3cf21b420800851e451f216c518dc87915ab6a285c0a18357103cd2d5f40f508a360320a17c00c0c8be705d382dfd0b80357f465f033fc130c84c259492129012be798637c6255e3c3d2af4467fa1a05197c06620673834180d0c068e035e01a58131cd442147c8c6e45fd014711c2428f94f7a26be5473051e47ffa19600cb2d5720a3c8a3e47ffad4dc1f548cbb1aa3a19600cb2052105238a418362ab54a0800847a428f233fd0d02a6d9065f019884018865e067383368142e08fb422ca1161112c0442102d04004d8a8b6805e862f2d19438bd3808b2845843c8a11086544081656cd210940bb2130a0a3c8fff432d0d4ad433486ac465f0335c0ad811dc022ca1108cd14caa01f3cb508451f23ffd11ce0a06028003d190f50aaf457e8233fd0d028b0f065f0198819ce0d06034301a380d78069604c70d441a88c932436a4d2a47ffc11e90a3c8514080e225780a508a170e4a16bc851f2d28d142c0a5e03c8a28f90a1c0510028883d1908f488f647ffa239c6982048442480d3740f3488a61a778932011f6856c044315808200a161811be05a8115ba12690d8a06da46db21b401b1c06ca023ca1b181b8c072006eb05f6489f4147918dca6be428a01ea111bc25db42c3016a069980641439026ef11b1c0468036d0924424d418a84594a4d143628393d0e508dee06c701b201bb40de72551051e463721b511b548dab46d721b141b1c06c806cb837b81c5c06e906f30376c1c8c064145fb8d2b467901e6a1ffe84ce1a5422c3c0ad85e8e650e1c0242648c889089426ba147c8fff42b605601110c0440022101e45692886d446d721b141b2e0dee07231c0e87ffa239c68f49007471fa1c810e4287224362836380d9006ca0368037280dd20d8f03720d175099c0bfa1a1421804646a8b0f0b0ba1388bd1c28f90a688dee46f7a1be10df286c506c701b200d9406c4037101ba00dfc0e06071f8372c0da4071902a80b66968ba8bfa1a30a1809a14416c50c0c9c3e45d5146183cd2132027bc899644a3960b851f2154415b6341d4657814b014bc05310533832ec200e8faa471fa1c810e428e464362836380d900d970368037281c5c06da03748363c1b5c07914200a23d90be2343642ec863f9a10ccaa01f3cb42403cd22fe9a14489c1172c16c5114c05a804d7a126949640bab047309778200a2c68356c2840104f0401447b213384780888e02230cfb82424100511ec851e451f216c51ffeb2a6431601968665433c3450b029680a5c079142f8814380a20051111ac83d1967d88e3f439021c850e448e464362836380d9006ca06cb837281c5c06da06c781b901b5c207d43032121117f41de4426402e3c099884460413a9245259423d90c6c8c6e47ff03ffd0c829c02432602fdc1c5c86c5036a01bb00de40e060727012110b540cae59e281e696792a19a45db01ab11ab6a2c4465f019880d620d7f06bd82f680c74859c329b051e535f2145025501ea2114c23eb456f0791451f217c4656e339842ec8cae865500f9e5965a38b91c5e87194362836380d9406c4036c81b880dd00e1e07270372c0e0206f90de12100511ec8a3e42d8a14c066688bfa11d8826bd17561c1f45c78266d111c04460242292c8413c100511ec8a3e42d8a96ec41fe8e2e4717a1c650d8a0d8e036501b641b7406e20374038781c7e0e4e036c01b701b960701037c8b66966568530199a2133817f423b104d7a12b86690219a1954013091f3caafb467fa1a093bbc0cbe06638339c0d780d7619b001211111c059e0e7625f911336883e05cb895b8200a11e90a3c85b146372124011f68a1710062cd3c0c82a2b742d50216813ce0cae45d78977831b219081676063a5915a1938183c317e080288f6435623569197c0660066b833fc19ac04c044a38266d0880088e0223011590908882742480108444fc100511ec84c804cd22238088c04844413a114525946f0851f411e911ec851e451f2289c0a52052a052b81e450be232b71978883fd1c5c8e2f4362836380dc40e3f036c01b701b960df6038081c90660204c804cd2223809088490194da33fd40188cbe067381ab011f6a19a050b8caa0eb8c28f90b628c6e45fd014704720864144470880549521dfb064ba266d172e0542430d095b851f231b90bb232a807cf2cae865968e2e4717a1b141b1c06e2036c01b701b96070103920cb5909908bfa028e08e410c82888e0e76288050af0bcf211ec8a3e42d8a31b913349395444701118171e04844ea3095b82d8a181938048bfa05d382cec383e8b8f030c8325d1c8e8726436281b280dc40dce0264139582d8a38fd65661c8a0b6286d4436b297110d8a06ca06e5038b80dc8060645fd02e9c09901c1f45c7939587ffa1620ffac3ea90f22a044156da38fd0e4286c50364038b80e20270440fb0a3e428d028dc0f50879a426402578242c4e56088013320b6089864261212951b84147909b407915325079a865f01a244dfc2298242415a80adc0f7e65050edf456f876e856d8c9605e302f2103b703b780f9cb23b10f7070005e9c325642ec818082e90898642612251c095c325e07d529c111c3c8e1f43882116508b086c506c701b200880044a03c8a37280dd20dc7441105b043192abf0318c16c114ec05c115d50a3e426e2f278200216c10b62876e17dd8116508b0af2743c2211080f22ad9a45fd020591c7e87214a54a10940d8a06c80261238b80e2005c2030222db917bc47a6147c8a66065d830181f5487ce50f70bd0c38002f4e03b70c3995f76066218638784858d0f9e85ef85dd0603c1638151cc5c20a7c17a8058b91fb8803a8ef929643ffd0ad82f2d08b10c27143705b0431b219790cc28664465f019880cca06b806bd83578433406324318a18480c2092d20c242dba4bb63c6a08b40ebb03b103ab94bb63a6a1ffe8ad702270878022c414f8151c317f153d0a3e44dd0f2f83662c6286cdc28f9639e84fa052f814c463d4204418f2096ec23e8851e47ffa3aec0ec8865a17be8bdb0609ac28e147c858602828c790436825bb62ad08f6451f231b916540b2e03f101f981e1e87e857dba335d19b48cbe033101400140c06ac034081ea51e8ea19a55e908f6451f231b91ffeb187459502cac0b2c0b2e075b81f880fcc0480031e031e81e1eb1b2465782998197607e858daa16180b100fb74547319c97be8bdb0609ac3960a3c8fff58d18c69c0fd0865a17be8bdb0609a30e6433130c7851f218b060a089ba1e4f058607ffa2a38632807e842c403edd0a7c0a9e437e236380e020e0f071b065482ad428f923e884340363282ad1b1c04dc06cf8381c9294779c6fbc1b140d940e1e27450a3e58a4a161862a8315942990295862bec5e21bee86fc46fd21b141b1c06c8070f122e8200a23d9151c3170422e022e862aa902c08f305b14ef5847d10d8886c646cb21b141b1c0d9706fb838b81c9e0712054f2487814fc1035180f0401447b2c3d908b808ba1443847992dd886d0438011f44a2214948200a23d9147c8a670803a38fd0d8a06d00ef5a1170117411e60a3c8fff589ea32bc0cb40a3e589fa26e81e5e874c61ed208a02c7210b97be8bdb0609a30e64331028f96244312618938c4c5440425bb23e90a3e588181165088031291836a32dc1974c362147c8a66623930900a3d0ebb03b103a59618e1d92147c8cbb187b23aec0ec4304b44dd01d3061ec077e58638f2f82d8a31b90a7c05900ef5847d10d888d9643628365c1bee0700071701c48153caf3605478190516fe85ee3c492fac187eac31c0f0c853e02c8190c87dfa14f80b200a8e0f0a22a7927be1b12439e05920ef5847d10d888d9648d6044600d8a0d97071701c680e38071210838c0785478ace86752af5986da33690cc430de1864a1fa1618e3c3e12f416d812dd91b3822ca110008740c6e58692c3210a3c87e858468f0f8ef3823d918dc87001864a2ca8165c0fb7429f0ab68637277ac320c147909fcac0a15b605b1585da2dec0b7c0745076301f5130f01c981e5d040142d8ac28d094004a2077503bdc1dbcb0ad57d601dc9162e053e05473097822ca1100614c3b3a147c8a07098d0dbe57ab06e082f88133138f67262080285b15846229bc0a7007c507cb83df96128afac03e122c5c153c8df757ab0dfa822ca11003c0685f10f210f1647efa13f8e31c13f98064c1b40fa025c4107fabd601c5c8719436281b281c7e06f9073783aac20e62fbb07d3814790f08ad96427d013f813f409f707d523d190f50a34742fd0313c46448616447308f658258c181120e074410da086bc41feaf58071721b141c3c0e3f609308f646372c13916540b2e03f30c14c08740f0f57dba33690cc42b0260a1051e5828213f8b6c41fa15f6247d2435e47d20d70aaf80d75076260590b1728890401447b247d110f6043e043f8c0d81d1cb03c073b210e80e5cb033601905b142c8014f8153c98804547904c851f214140b2483320a3c84fa027f027e81d1c873042c920908200a23d908b8045e0241083fd5eb00e2e4717a1b141b1c0e1e071f8383c1ffe843a074b2c02c60208590029f0880c0af48af743b222cbc183c13cd4b8d0a3e43ac288280ec8a19a3feb051e427d013f813f40764474da164906cc100108f488f657f50bf4909040eae57968116108b293de08ee0112808840e9a440b22fe827b288960717223ed0d8a2f61437f038180b44882608008401423d223d9087c087f039cabcb408b0845949ef0477008840e5f440b22fe827b288960717223ed0d8a2f61470301688567cbf3c0facbef2473eabd20800847a57968116108b293de08ee0112808840816444b023ed5ec285a217de23cdd17f413d9454711f388bc11f483e881ef80f6007d05f4d045942200becd0be23c9e181e93ed0ab906c45151a1b140bf40e2e181d0fff466ba336d197c0cc706ab1c718e7483e9c5f40876e42b70927c8d9c10e80800847a47ffabe215e5a11dc09ef0116108b2879143cd2110817f40816444b023ed19ce8cbe035402d7d2272864c0e59af7397c32bc617c04116508802f8257b787ce83c922b6c493e6abe1a3486600d7306ac46ada32f80cc406a8067524d997baa736524dc2b6d7b6c4480607431b90c0885f039bf0adb488b0adb02f8a44592dd9aaf867faabe0340c3ffd16be8b5e42cc816691af419852010888e0b84139a499410061ffe8ce7433b232f80cca06a806bf047185af4195029a41c711c7686c50364038fc0e30934218dc870a071f85264320c33fd5e961a064e086fe6197c0662067381af00d5487ca184c06114abd05a40ca3065e4330a32f80cc406a80675035ed0f9428f90a24485e08a408a64b610c36030d0be6859d82f7cbf2428f918dc852954df16f9132f0ddb06f396d982c8a64b866ba336d197c0cc7067381af12e741db80fa207ce43cd2bc609ef4884c7ffc19790cc28cbe033101aa019d40d7b5e23051c05fd16fa866ba336d197c0cc7067381af01aac0adb10f907ce851f231b90a5205100288896c10c8285a805fbae7e87ffa1db80f7c1ce9172e03e795cce862c058783ffd085c04380d57a219c086c06c443632363d1b2c86c506c701b201b2e06ce0368036bc1b940dee07170393c1b560dc7039081c4820e62ebf1760a15445d408b2f059b02cdc16ae2e87423d214790c6c8c6e450b028fc5cc08cd7465f0339c0d7808fb431d212400c9825b04320a2338123e84794224a235c523c235b444d17a383e722b6d088c1479147c8c6e426d01e450f34aeb303e7217c42f7886044288949882a881479085c1aaf443381b110d8c8d8f426d01b141b1c06c803cd238b81c9e0721055d82fe8343418125ce0057207ffa10b8355ea87c036221b191b1e8d9647d521b141b1c06c806cb82c3c1b940dee07170393c1b560dc7039081c4820e60791451f231b95cfa852902888190517ee0b4f08ec96e6828f228f918dc8534571ea289c520c84fc04fd81ea11e8c8a36148f0641828f23ffd142c0522172d8b9701f3cae6645878992c7d54b9755cc0ae36421706abd5c9eb8be085c1aaf5727ae3d937d8faa972a0fff823d214791ffe8a1a04878b9481f3c8588143e0faa82170116539bcb93a20ec1c860a3c863646372335d5c6c8cbe050b81af01e8c8791431d2253c08d2064c0320a6abd0be072a618dcadc112e7819052f46879142f81cd687ffa335d19b68cbe066386f8c1aac16ba0a3c8a3e431b231b91ffe8c6f0321019640c82adac42a882cd85c088a16050d014301e8c879142810253c5c20ada007d5216201f3c9cc7023486abd2dcca5b645ff9ca9823d23ffd16be86a846ab232f8198e0ce7066d823ed27d2889608b1047a451f23ffd5bb088f704738281c5bf688de110e51ea147c85b047ffab6801f548b0f02c403e7923b88886066ba19b119b68cbe03300331c0d4c06ac067781b001aac048a48ed816b9117c0b6e45a722e682962079143cd25e8d0a1c094f0e261ca196e6028f91ffe88e705038b6d10b0c2da007d522c3c0b102dc11f3d047a47ffa335d19b6a906465f0331c19ce0d56047da24a82d7428f908b2845852e78110008940bf703cd25e8d0f22851c028706f04ed2c11e91ffeadab05afa86590d508cbe0673a6c096cf87ce823d23ffd19ae8cdb5483232f8198e0ce706ab023ed12542d7a0b0cac7217ee079142f886abd399e5b9a147c897a16cb226e83c8c10010a3c8a3e42d823ffd11ce2d36432c019640cb405210523847191f54a00c148304e700d788d7a46bf21414197c06600332819a40cf8068c068f019d85ab2894716a901f3908b284584220020b80f2288164222217c4588408970212084f9090a195643cd26c3531fc8bfa056d88b880b9c0e2e51c80266d13cc06c5028888da83d4416c1130c84c04f08217045a9e07ce422ca47700884660e0800847a451f2b108102c8459422c21104082c0791447da13a00be2089a056d83d194612079a52678303d0a1c10730717a14d124e477de0a3c8fff558ca161856380faa4587816201f3cacab467fa1a010d028682465f019800cc40cc7032f0339c0d1206ac035e033781a340691035281b0019b406960355035d843342cce167f0abed5a16861102860317d09cc937744eda00c823d214790c6c8fff431d2b3fc0b5ca281059d226fc142e090e13972c3137c7047a428f218d91ffe8551167b8662565f411e90a3c85b0431b23ffd09c42ce502d72b13411f6ac31050b818e923b6061105b72317d0c424dde08f4851e42d8218d91ffe8b57059b82cd811f6863a45178b35142960b6e52af0786117d45a8e118e14a546130317d139e8c3f137f047a428f218d91ffeacba565ea1294597c8b37059b023ed0c74a55e05178317d139414a259763ffe1ffeab8e0ded85ae820021f395962ab8a040b2abed09c40458444b9931823d23ffd0b5cac4d047dab0c53694100108f4851e431b23ffd58562c6f10cd065d10984894702570ad1c58fa0816432f232fd0cc28cbe03300198819ae067c069501aa00d620d7f0693833a81af605ae5626823ed5862063a450d0b20c55f684a50308ac3882d82476c16dc894e4259012c0fd2428f90b6085b144b3012c412be0b6e43d421e690b8004a50280011c40a32afe208f4851e431b23ffd0d588d5a46ada3579197c066003310199419ae0d2a035401ac41afe0cce034d033a81af6066402d72b13411f6ac31031d2286823b80ffe162582619176c0c5e5865047a424a045882002b114102c84a40ef0076d43c8cb108098485da588314a60801047a47ffa1309176c0c5e161c023ed0b4a0a8744f5051e431b23ff85862063a450d02f68647411e90a3c86364328014a1121e11660800847a428f218d91ffe8b2f05ab8acb857ca840215f4ab0240984a19a462f01ab11ab686ae465f01988198e067c0346034a81af60d170cd1224380912059c0294218e9145609bf44670a3e42d8216c5095c04b104af82598097c07a843cd2140008e2051915f582db90b8004a503c8a3d193bca850e02a886f2416fe8bf6062b071510d8a0e2e0d7f06048356232f909f465d10d588cbe066b94a982002100508f488f6428f228f90b628636463723ffd570686ac46ad2356d1abc8cbe0330019880cca0666066b81a401a5406980352033f81b0c0d7b03320205908282b8a026022619290004ae05db018b857268b37059b0ae3911f6863a427101240451c064c0294219450c828a1605f381e450be006044717238bd0e3086c506c701b200d8806d4037101ba01c3c06dc06e581c900da40827483981211192e847004670186408f28b7f44ad814a908c411e90a3c8636429e08a3114c411e90a3c86364cc48fff823d214790c6c8fff425201e453312779608008a3e42d82866832e884c244a3812b8568e0816432f232fd0cc28cbe0330019880d200d2a06b581ae019fc0d7b15b402db956be84b2028007a882d8218d91ffe85b2025281e453bca8b37059b223e851f216c10c6c8c6e45b7212c8096005d203d421e6918be8471028c83078190e0614431d213880c9816db43c8a19050d8a051138370a3e42d8216c5094c04a405b723d193bc0079145cd012c809600469028701ea10f3485190de482dfd17bc0c360ea22276920e6913d1bbd04004673a33a9197c0662034e035ac0d70066106ad8866832e88791509f02059105c04a40a9e1de5851f218b00a0aa40a147cab104673a33a9197c0662067f81ae01ab6ac0e1ffeab09465f0335c0d50453e15bc25bb355b0a3e43560abd50cc40681035d0abe90b60a19a0cba297190c6284c242e2236f8ef2879187d52141556dc32f80cc40ce7035524d982d8226190984a0824252a6d6828f228f918dcaadb4292027e813ee2a2747a321ea10a520b1e0314028d8430286415382218581c3c99940c690a3e4d870a89d144e0529052b8a9484e082ad1458f125f94f00ab350df086c843f505b0554a217005542079a555883e790b18282e0856a98fd0e3886c503710132052c68cd7466d232f80cc40d06034301ab00d020b6e553ba12c0173696a255560b1e147a8976c550622270f9d040047ffa16243c5c91890cf18976c334c045944171c7a847b228f918dc8a37028e012110c828bdb058f087fc505c2887141b0791851f216c518dc8b7f45cd0a73d55040b1e10ff8a3d45506079a428e02fd80c82860445ef9aa392eda96294ec03e790b1810ad438e238e90d8a0d8e0713839380e48a9b6147c8c6e44c321309128e095e03c8a1ea1132e8a362df3040042d82a97c0f34a963466ba3369197c0662032f01ab00d020b6e552f25a59336079194b1a33690cc4068102d822e68189c05fa02a4878f10bb085c2242b0e1e470fa1c410e2287124362836380d9006ca06cb81b401b5e0db706e5037781bdc071c0723836ec0dd20e4f06d58371c0ddc0d96546707a8428c879a82f887889132ea66d09911aad1515a2efc0bb80b1e140629a9c0990a406392c0b1e0ce62825894c10a6950fa1b511b5686c5036401c700e20270443f329e642ec817704e088e1e470fa1c410e2286c506c701b200d9406d006f7036ec0dd20de6070b0393c1b8e06ee0383044c0085c29f907cf2163020e61bc953cc89ea84df40a16027083d194d6c079a5482a6be82b9015c4163c10730de4a9e644cf20a1603d4213841e8ca6b613deaa4154cc217d904c7825dc17f426ae0a3c8fff54cf812705374842e53bf056a539f29d042b502c7820e628870ce60a738a58414791ffe85890cf18a731148e0b5f42cc296294df087fcdfcca3f5142ca3760a3c863647ffaa70016be8b5e42cc8717d23e20cbe08f3234a88a8414790a4267ae163c67321ffe856c107f87ce858f031b9535c8e1e4362837b80e34071c0a48831ad18748649534310ad438e238ed0d8a06c8072701be14d3414849ce428f918dca9a143c8a14453b1428f9514e14d20a3c8a3e42c604534210c12980853298fd505c071c471d238ed0d8a0d8e0364036e80dc406ec0379039381bbe0e26037c0a4ec1e8c84e004fd044c0085c2961029a2a5e517f4079142d8a31b927221b020c09047a447b214790c6c879a42640a4600f22a963466baa419197c0a1702860339c0d7808fb431d212400c980484448ba70392e782b6c3e7428f9142c052e02002100511ec8a3e42d8a31b9085c07915330814400a22079a42640a46009088641535f28030273805a9031284764195c8b7f45ff84f2c0b801e3c4a402251c094805cc426622059083c803a0c300a3e42d8aa46d0a5c292654940a4b416fe8bfa0302299110b9408d613b50bf61322279c911ac04b829570c6e548f276282d8a31b909900791548e02dfd189c26c142f80776c30242f78ebdc28f90a68850e0f23047a447b214790f34a905428a0145817340c4e03d426c7513dc84ae047306c3509088cbe024293b2939d051e828f21e694db4a3da11cea3d6147c8529135989ac03c8c28f90e388e3b436281b200da806f8378505140f510a3e463722be84f76280c14438a2a1142c052e02948a1f00f08a8dd470f21c41339806c5036401c680e3807210635a52440c9230ea0a3ca1ff092f8a2f90e388e3b436281b200dd806f2038281c281c7e0e4e037c09e640ae2267903d423d194d6c09b6145f88030273826b8022c21e45505026610f3527c00a3d051e42d8a31ad18d4a88b0314031381e8ca6b603d422dfd0b90060444db0a2b90a28a2a64018139c135c0116150500bfa0f3528a3451f2295c20e69bc924bf0a3e544d86f240a688dee437c21b140d90833e144e28804ce60497c5116871c471d21b141b1c06c40376037ac0e0a070a06ef815c53f2416c518d68c6a4617904d83682369d0d8a0d97070f038fc1c7c42b60a3ca87c03c2226d943a46abd0d888d8f46cb21b140d900d97071719e184bd0a09443fe125f141701e45080285b1541e81e6950ba0b7f4627031a90e3886c5036201b881bd607050385013200ae29f46080288f6451f22f780c088be7088c0a100104e842a023caa1190880091a022ca121119ae851a065f01ea11a0c068604c7202882d8a2669133684c845cb041643714100508380836133708f6451f21338146e0484541b217c4d7f4100511ec8604488c013501334a614048d180986e52372d0d8a0d8e071f838e8856c100112bc0897328d0e1e470fa1c410e2287124362836380d9006ca06cb836bc1b6e0dca038e01bd81c2c0dab06e381c840e0c0d960a48831a90ae20c4e4fab051e451f217640bc80bbf09a1217704e088e1e470fa1c410e2287124362836380d9006ca06cb81b401b5e0db706e5037781bdc0de6037b038581c9e0dab06e381c840ddc070606cb041cc0ae209b613e4a14a44faa8401447b228f94fb60827421509a2908f28a3720550401441b8107008f284ea423884e183c8a10054f9e04c8134509850413c100511ec8a3e451b870f84d0812120a3c9bc9450b09e644cf226b603d423d194f7a851403cd299843c8c80302738820a0a3c8572137d82c590f088d4646a3a32f80cc40cda04db0116508b0a6fa03cd2225c1134994a147c8469050f09e794e088e1e438821b140d9006d006f7036acc9dc23d92530112d092f841d023cc18a008e209ee423ca13a4270414790c6c872e42f204a60214ca1ff089681c711c74871e4362836380d940dba037401bb00de40deb0713838fc1c9c0dcb06ef81c580dc22723072fa9cfc4ec00731427089d540a282765039829d9d19aea6b8465f014300d780e5e431d21931381c973c44781ce618dc8469125c019050c4a9346147c86280238827b9441684e044c38186008d209da42970479828f228f90b628c6e4398a138413ec07304234849454bbca4b802970261c09540641423ca2dfd0c4a05f908eca16002ec428f90a520a3e539a228d93904335d19b68cbe066381af01a5c4d0e0b628c6e451da31d819560604460729c9916de272744cb2261c0a92413a15b62f9a0b628b7f425e1b98851f2783d0a3827031cbd051e451f29c440e5c85e4094c042990e3886c5026d01ba01cbc8e5f4b73a703828f228f909b20e5f472f25bd04e0810a6438e29c0d0d8a051c02fe23a088b385b1863721c711c7486c506c7038fc1b9612a70c8305e44c9705b15370a2efc0bb80b7f470f2387d0e2087124362836380d900d970368036bc1bdc0e4706dd81ba41c9e0dab06e381c841b2c10734d4f12980853287fc0e3886c5071f89939329c18a126c4147914560a2a4da506644259019941abc2dba08f48fff467fa1a05197c0662067381a9819b406aa047da116108b284881329216b908982d3a49a2190608b0892711f7040049ce08030130c84c242522119828f24e847ffc147913ee09fa1e7f0618023488b6031a410054c28082744ad810a8132e847942f8823389c6c23d9147c8c6e534e014d10a380a370320a1211167c08ce4cf70401451f214a42fb20827441b811e511ec8a3e4637299b011be047104c78121112ee0512100686418200a11c010ae0b0642c2218a1251c99f808f2a67b421501238381a209e11ec8465048d14458200a602848fc23d9147c8c6e429482878143e265942422190511be42de16760c2b3fef1cdb147d08f6451f231b94cc28529028e028dc0c8284844615817c090bc23d9147c8c6e429a214400a2204844cc78641847b228f918dc8534450f0287ce0c42fe90f14100108f4865e0673a0cd856d883fd41b487fe229a6abe0be20adb121722238088c915624ee347a147c9c274e15a14a40a32656e4bf804541301225e8080288f646372989516540b2b02cb04df8181e8c0e530921b141c1c071c0841a387d1b1c0e1613020209d08d0083a0af508f646372814d0a1005090285023f824a2137e0607a303927080f1e42f88985027289382271b0401441b1c2082d8a1c281c3c10a6471d236381c1e260742d8a17200b924e9a16fe85d605d7125782380152858349801355e3c3e355e97f61a2c0d1b26e3078240a706c446cb21b141b2e0e2e038e01c4893ac28f9137484e60b628c6e45e781ea9180e8628038c288c4635410010a3c85b0431b21430139e863a42528129016dc8816425802fa91144186018d6924d13af25d746ab2331c19b6973e1ffea5d202b604d890f94973428f4339d197c0cd70d8a93de86ab21f2850d089ed154e122a1ffe856c4b7316ae09ed0d970de90d5b035d25b7836a236ad1b5c86c503640365c1c5c071007231bf986c7a67b08bc470003762219a0c650d8f4cf61bf3828f23ff8133ea5ae09a30401483c88f685170bee889803ffd4b4ea19a42b61bb184c704d08ffa896892ca42619098484a64233040042d823ffd0ad8214b0e0006f442b0088164319222180b88160b0b0c045882d823ffd400422550261215b038001bb144ad051e47ffa1dc1361c049c12a3295304ac4255a0767217c449de0ecf42d8252b110bc0430032f232fd0cc28664465f019800cc4066503348335c0d5006b8066b0343819d4068406bd835780c62898e05b722e7c282885d2045584d190cd235790cca0664295905b0431b21ab00d7892d22958863647ffa19790cc28cbe0331034a80d4806a8035c035ec0c64a54b0c632544147d0c1f0309018e944ee0c9b16b70a3e52a1a26e8767414791ffe8ece42f8893bc1d9e84d9129601270147ca50e42ec88669181e86ac4717a32f81b1c0cd706950372c132e852e4a510a3e452f0401d39c0265e11ec851e451f231b91c5c8e2f4362836380da806d9071f8372c132e84cc450b014a40a2005110220014a109088641428a011590ed2844a46b5040042d8218d93f9e24f1100108954130c84c242580257c16dc86ac46af232f80cca0cee06b581ae00cc80632440b21290105e082e030a21910190e048a45890400527185b0851f22fe849ba06064717238bd0d8a0d8e03740372c13568529132f227004c3213090b8804a604af9e20851f214b0200e98e1135721e11fff0401427b227b910b425da08f48494169d24b10a3d0bf735ff20e218dd06f95157a1b280bb8071941ff041c12b511200c0d05b0431b2339d19d48676465f019880cca06b806ad835f80c6286324308a4b5851f22f7d172428f9143e061613ad0c26031d218785b7411c881c414504706a37b035d243140cc447f20e00a3c30e030401422282cfc123e883f2fc906200c6308f6463721958093228ee1b2c917846cb81c480b628bbb47690401447b21c410e2486c806cb836ac1b2c9226080288f64390a39190d900d9706c7836b8104e845109090401447b228f90b628c6e4717238bd0e3286c506c701b280d8806d40371038181c3c0e3f06e581be4104e848442640401c48d485fa05fb82dfd0c8284a928c50401451f231b948c0852e0294814440c82a2b742d51dbf847b228f90b628997425482dfd152c0568424c824b8098814d2080288f6451f22fe8488e8e2e436281b100da806e80413a121108a2096b338b060545dd9c30851f290b90a580a5e0803a8f011c7e87204390a391917f406c506c701b201b2e1c5b06e501ba41b1e0dae04cda8f54238226be484223bb51dc21819181e86c5038822fe80bc20dca0364077911b8e859208028a3e42d8a31b91c5c8e2f4362836380d8806d4037101ba01c0c0e1e071f839380db00dcb06fb01c040e4823cd11ed88fa917f423f604cda12a0095211c10413a2dfd391c89af45dd814a80a381dfb0320a2ae9192e9dfc42bc0542847b228f918dc852902880144409088641515ba16a8195c85810ad1040142d8a31b9099022f14953813310c8284a8025482fdc0b54082745bfa2a582b44100547aa04c81178a133108a25b5e080288f6451f21148114c08274242212a1171c1005147c8a57029702669133684c842540470417f4713a0d8a0d8e0717a3bb8803a8ecd0e4484c8436506e4870f038fc200e05b143032303d174e05e116ff0a3e452f1ce28200a23d90b628c6e4453011480908882744470266d0958042005bfa2add44020aca08ec8641837409ae831b233fd0d048cbe066381af01aec06324318a30fc0c42063a460f9e69851f28b68637423d9147c8c6e451b81470090886d446d721b141b2e0e2e072305be4303416c10c6c86324318a30980c220c3f0310a00782d82339d19d48cbe033101ae01ab606324318a30980c422dba09602dba0ba42dba147c9e0a44eba14384ad423d918dc86d4071f88d914566121218dc8e3f0727019050c4c7a1a2c181aa208f4863651a80fff91a9847a846f22b886f721be50d8a06ca071f81c64e014339c0cf2092b11f70b4605a39134847da2d1c5adc23d9147c85b1515788c4c11ec8a3e42d8a31b941fea0240717238bd0e3086c506c701b201c3c0724071d82dfd185e0c67431301905143e22bc0e9a0534851f216c517be05ee0ef208c88459c8b7f451b018981c3e9bc946c70393d182428f918dc85dc0627883fd1c5c8719436281b281c7e0e4e037c81905146c23040a690bbf05bfa8ae51c3c8a1f0362814d11c8e051a115e0484836a28aa50d8a05fa07170606847b228f90a520a1e0657216a8242410010cbc0686040b2257c268c1b511b5c86c506cb838b81c8e0e460e551c02847b228f91c5c8e2f4362836380da806e206e581211099005101335200244ab0a1f3955051013370dca46e5a1b141b1c0e1e071788a510bf4181a0cb80cb60c830a3e429a2275909e8138608f48fff42490249c1254228916b705b14637217b817be623211ec86d4037601bc8090884e039a9047a428f21ab11ab68cbe0331034a819d441ee17be0616059f8c978ef21e2282d5049a863721b641c7e049a42d5064186dd8379812ec27ae1bdc86f9436281b281c3c0719452906d446d5a1b140d900e2e0388229482d8a1b111b2c86c506cb838b80e240b7f45df817b8607c82bc67fc23ed1674a28e0323052882d8a83fd177e2dfe0e248d9706cb1aad828f228a8ffc411e9121c04880835047a428f218d91ffe85ac02cd0166427a623ee0a3c8636431d22ce914560a170a5111d70a3d047a424a02498214411e90a3c8636431d22ce90c9c04890a51047a428f218d91ffe8cff434021a050d048cbe033001988198e06bc035281a580d540d760319218c5183e063a464d8193816b6852842448b3a8f240b6e823d214790c6c8fff467fa1a050d049e69465f01988198e1e8f435301a581aec0c6f0319280700c880c87029422d6d12542d3a3f5818ea13743a5e15b6889e0b2285ba08e211e6147c850518cf0b5f46ab2331c19b64772139c655a13741e5a0d9038ee08f48669066b8478508b08661444d81988d83c22784d342c7841b421ff10df11c887ffa19790cc28cbe033101aa01af60b5f50f58b5e87ffa1ab11ab68cbe033101aa01af60b5f51080b5e8f3c8e2e823d218d91ffe8b4605a3919588a01c548282a1f982a80acf851f21331133684c842949c19902221d084dd079485ef82cfc55d438b90e3086c50364038fc1c760b1e215b051e428a2028823d2116508b084414235047a431b23ffd238c6e9e1ab69bb14331147b823d218d921923ffe1ffe91c605afa3ffd238c119a16bd1aa30c091c9116bf0cd749ed9cbb823d218d90a0c0a0e05078399c1d3c075003b503d680f6807b607bb086810cdc16450e24164823e886c446c7a36590d8a06c806cb81c700e42071241212027106d03039426a4722163621b3471fa80910d8a0c4e227f051e47ffa19684334852849b806ac8bd60df7858d88368215a933a3ce70d9648062111828f23ffd0cb40528469521a59197c0662035601a040d74219932e9082e102d0f5f456f828f90f1c89ba3bdb21920f63128d0b6105b04f2ea1710319414791ffe85284ca18b5f828f228f91ffe856c10b1a13e813ee04fe04fd03d391ef487a0465d828f90f1c89ba0287023d9147c8628023882c7818d4871c471da38f90d8a06c806cb81b500df00da70839811e50a6884663a6906280238811a418d4871c471f21b141b2e06d406d39bb2826412a787afa85813bd6401e42a8045942210856d084285260800851e47ffa20590cbc8cbe0695214f828f23ffd19b68cc70697014a10cb40f7a458d99c4825301108a5b428f908b2845843c7211000894089704dd01e6117f4056e42690400466b833fc08b08425098520da101383039202e93e0277b0401451f216c518dc9bf309eca209d1c5c8e2f4362836380dfc0e06070f038fc1b960550056722b3d151e0b7f45ef012b03916899b42d517d0844d88fb84af881684cba266d0990844005fb026bd0894115a0d888d8f436281b201c5c0721239120f9451f283f50a0a3dee0b628c6e42f702f7c16fe8c3a0320a1890633430394054303e147c8505074708114f0a483741d1c0fbf47bd01d181ef60764076383f7c0fd811c6435e235f9197c0665066b81aa00cec0c6e506001f693bd620e006072408c607c38b90d8a06c43c2920ab1056882f1413831ba41960c0f471721c61223e06c503640716c1c7e0e3b41210e3f071d90ad8e4a88169063a415c0bdc0bdf0ef20c0e8607a62011c5c911f054b81b141c0c2b3a1ffe859802b606f6c5ad482d50e388e3b436281b201c7e071822a30c6b4635282b91c5c86c5071f90ad865f068e904f85b1839a01d448fa416c50d888d964f3821b141b2e0e2e038e01c48181c8c6b504e8c6a86072303d0bac671a1c3c8710436281b201c5c071c039083039181e8c6b46352323c823c16c518dc8c6b4635230bc0c2c425a147c8ffe103d01d081d7e07b903f2081ec7ef410010984898642588129040b430394058303e0a0a816e080288f6451f2816908b8045e02408120808fc0764458f8141418dc8fff45ab0809c181c8c0f49dea1c711c7486c506c7038781c7e0e0f070d8472027960af6432505a188d611f4847b28131120c0907074722c7c40882027060724ef50e3886c5070f038fc817428f94086a048428287e8902203dec23e89bf31e5f0505147d20330bb3080e01ef611f443622363d0d8a06c8071701c8481742c7c406a202e181d07184364137983f422c7c26fc0c0e4bb30420d3bce1c720be00bde3bc90bdf02f71de484af04d0882b84995223e716e0b628e3f4390a1b140d900e2e038804130607c16c10c6c8cff4341232f8198e06ac035e035d80c7486324318a307c0c402dba0842209e0bf826ae2692147a267216121b6e0dde04ad09da85b7218e91ab686621af7043422cb05b043542795c355411e90a3c863647ffa24a8145e135b16b7051609690bdf192f099e1257040042d8218d91ffe9f480fe7a2dac0c120c16074301d8016cc0b6a0e31a79a40d7086b9435d2261909848cbe0330019880cbc0ce70335033e80d420cda034b01aa83dcc9ee902cd01660102c8444021284568200211e90b608fff4fdba1024116c08b7040387e7d0d728d7643300331c19f40699035081a08130c9fa00577215d90b8a059814f50400423d27e750878087a040307e7d0d7486623c750a7a02720aee828f216c116dc84a5050d814a1145c0a2b0969051e431b218e90a304db60c2467460c6486123e2105b04f9907e51197c0cff035c013090c6285d23db10636432f0339c1a7c06ac035e07d983f1406324fa51bfa8200216c11ffe86b9435d235d90cc006620663819a80d420cda035501a0816b68986426127dbc102c8966021287b0816dc861202e282bbd3926115a0800863647ffa20bc08320aeb4577a15c10c2040e60800847a428f216c10c6c8fff42cd0166411f6863a451787d290d7286ba46bb219800cc40cc7034881a580d04052844c321309143684a50252079785b7418c50c3c7b620a3c863647ffa1de832b28cff434021a050d048cbe033001988198e06bc034881a580d540d760318a18c90c200c273ddf0400423d214790b60863647ffa29ac14dc07ca020282d9c3e2086b8435ca1ae91aec8cbe033001988198e0ce7035e033e80d420696034102619129c8c27057722ba9121c04e402cc9ec4828f218d91ffe8631431921840184e1efc04a70261919fe86804340a32f80cc00662035e01a440d2c06aa3ddf051e431b23ffd0cf88cfa467da32f80cc00662035e034ac0d520692031d219381936052845ada166850dc1001105e041915dd0400423d214791ffe8b5b42bb22ba90830094e42310139011f6892a0a5110073ce7047a428f216c10c6c8fff431927a790c24061006138166816dc86ac46ada32f80cc406900695033a81af6661e11f699840c75047a42d823ffd0b301e9e435c21ae51aec8d774e00232f80cc00cc7033282b580cbc0ce7069b01ab019bc0d3a035081a0819cc19d9054f82db9130c84a5030901714170e04a60577a2ab9090c231a0b60863647ffa18c50c648612030802db90d588d5b465f019880d500d7b08910b5b831b233fd0d048cbe066381af01aec063a430f063185fb8cae8390a1b201b1e6ab60da8912006d5a36b90d900d97038803918f39c39188e4461d8d56c11c409f08de646c701b188fa440688e441b880dd05eaa0d888d9643628365c1c5c0712080d0c0f82d8233fd0d048cbe066381ab01aec1c6316dd0d5e440b219943324259840b416c11ed607ba0919a34a90d2c8cbe033101ab00d0206ba05b727920261418480c6486b846bba32f80cca065e06739e1b82e9063182d8278dd197c0670035c0718c16dc8d5b46af219880cca78e60b608ffe331b0cda08ad0cea033219d982d82197819ce06ac0ceca2db919cc9c6343328d7782d827841197c065e067381ab033b28b6e4339273bca4042b6c17ee301e38b816c6171e256a102c9bd30c65047a4f0d051e844d04d2867319d98673841e80c6c86bc03610194431d43bec0ec847d21d960e9623e90ffe33270bfa135d0cbe034481a38137c4a9a0b628c6e4306018384eb46520cacc159024d4779c380410050b62853903e607439310094220e01088e123f0c6e444702cfc3ada190611ec8a3e4637228dc0a3804844320a1198111c0b3f123f1deb08039de88390a1b201b1e47d237e647d20d8a06c423e91de03b7105b1463722fdc0bf46232147c8a061e8d0401447b27760637416c50bf40bfa3afb056a0607a6fcc1c5c8e2f4362836380da806d90371038181c7e0dcb0392072a80c828bf70edf21118111c08274242216a808a2049a442d85688200a266913369da5426422558e26c74b00f600e6f051f23b781efc0eab03e7217c43b5a850e1e8d0a3e43e9075c514ae07d403e803e793b223d1a080285b14302238b91c5e86c506c701b100dc406e8070f0372c1334899b42642255c12ac09af45bfa12e4413c16c518dc90734de481b510dac8dae436281b281b2e0dca07170391c0dc80e460302272a80c8285fc02fc8132016fe8957132f0e3f472326ef10d8a0d97046f836bc1b5c1cec090907d403e803e793ad03d1a300e1d3346c7037181b96708608d21d650ea89d58847b228f93a669d5006c7018111b5406d8038ca73b00d940484437c9d2d86372190539548724456d836381c5e303e39a638fe0b628c6e4e99a32ac0bf20d8e0de482dfd1bbe095737b90a3a0e55064184ed228f91bbc8ddf437821b141b1c06c80371037bc1c5e06e6029a21811132e84d40991051a09090a3e4637237bc1c5e053446558604851d0534851f2297819740cb703e9074950be21f3a11ec8c6e4e7f874510a12050a03b603d781ece87a143d9273f4132e86e6436401bc008d213aa0f9c8c6e47bf03b780fa807d03a15040142d8a29bc0a722ade0c828e3f439121b140d940dca071701b9039fa09974c7f04c8847b22418e7441ec00fa80f4642d8a255c39d686c5071701f40200e8721436401c4039dc2dfe198e1a0a15b605fa0c0b088e2f5b0e3f03e810078e6f10078200a23d910f6087e048381d141334900748558dca8320a1c850d900d8f355f0997426a053483892365c1b2c6abe129e0469395708de13dd06c5071702b6c607c42ac320c31b90d888d8f436281b201c5c072108080604823486abd0d8886c9436281b281b7c0dde03770131909d4896e09c30fff466ba336d197c0cc706738355823762d7a1c5c86c503621aaf8717a478c4cbc2cec0c341824248f1ca9355f0b3b248f06c446c7a1b140d900dca0def0371c0990265e0b628c6e4def21b141c3c0e3f05bfa190517bc5be20be20adf181f058c2531044111f7049111f7047a4243044487ffa33680d54453a11ec848442281c6f851f272110d8a0dca07170266d14bc181211ec8a3e436a038fc09089007028801811133691e31c5f047a47ffa2d7d16bc848808a5a111119ce8cbe0cd30b5f4e2f8b5e847b228f90b6286c4036a01ba01c3c048448e082dfd146e0bf6135f05b0431b218240c1418c21ffe859a02cc9be385bfa38790e2086c50364038b80e4210070c0d0a3e437601bc809f084f944ff84e084d7a1148413c28f90b628e2e4717a1b141b1c06ec070f0377c16fe8957061b195e829a26008303428f90b628c6e45ef017c016fe8e1e438821b140d900dee03908401c20ea19060b6286064302a401d0bc2622e11ec8a3e436a05ea4080286c4037101ba0104e898f271304c81335041c132d05b142f322dfd284838aa0be00e47192f0bfa135f04844320a18940b5232ba1ffc0fff42520231d17b4059c191d10070a69041c13370dba0379025d827c432f835641005147c89ee44f7a146410ac25da18dc900727d70fff435c26fa835d418c50c64861e0308063a8803902e82fa065182d8a31b9179e05e80c0b06c446c7a36590d8a06c806cb838b80e420712202f0cbe033101aa816be8b5e459b82cd808f4863647ffa339c0d78431e1bbc1b28461b09da823d2116508b08886024a08fb87ffa2d7d22782d7a0cbc8cbe0d710fff432f21985197c0662066b81aa019d4453e147c8e1e438821b140d900dee06d5841cc29a42fe8dd1c16c518dc85c806478c37871fa39190d8a0d970368036b8dd941b141b1c06d006d5041cc23cc11e90c6c8fff43562356d197c06620354033a81af60b5f45af22cdc166c431e080285b14dbe2205c10ac0429042b867bd0d8a0dbe0dcba1728263423d9147c8c6e46df01be81c1c0e2b026321504129e0be64cb901928191e057c423501211146e05a80a2b21ba51bae8d8e06cb837f80e0805500ad304014daca1b140da00dde06f7038381c340e2b0db50209d1b1e86c9436401b281b5606ee08399a048200a28f918dc841c041b820e836c01b28464b014385f3416c51ffe8b5602e402f6c32d81b36360d040142d8a3ffd16ac06c4037101ba00dd80e1e07138209d08380837041d06cd416fe85c805ef02f6c32d8098f04d5a25a809c209d746efa1bc10de28d8e03640365c1bde070e0384815f1278e168618dc84b60263236fd1b1c0ddf02a4817610c520c560320a1384192c13aa0b628dbe06ef0131909d484b604b502dfd09c28711436506ee851f21404362892980853213810e3886c50dd9056c1fff0a3e4280813d9253010a64cca06f284db051e87ff033fc0d6004c04261212945dbc33a847dc1005106e083a0af9104f18cd05f005bfa4d70320c2d3c657423d9147c85b1463723ffd16ac08e70d55238fd0e428e46436281b201b2e06cc06d7837781bdc0e1a071581c680e380d8f06ed81c401b5c10730d5686abc35988cbb0282831a934b685c8064782dfd17cc8c4f027084da40b400c3a4287014d1146e048442330247d099413aa0a3c8fff424e014791ffe87ce47d381ef80edc07d107af839b81d540f9f07d521e110ad8065a02c402c3c348289b633a10401447b228f908541456423ca28dc82541005086c5f1608028866043588278803811500a3c8fff424e069650ad81f3a08028a3e42d8a31b920ae0c0e4d36a1c711c748e3b471f21b141b1c06c806cb81b100da80dba037101ba01c9c06d8038b01be01b4e10730cd78209d344a0436041b820d8131e04794d3b214a4192c09ab44d72190517cc8ac705b7832b913d425de11ec8a3e4637214d127a2051c0242219050c94247e0b628c6e4d1a2696d1c3c8e1f438821720191e06c506c701b201bdc0e2b0374836ac17cc9073344b0a3e42828c6b83e723e9c0f7c076e03e883d7c1cdc0eaa07cf82fe80a3c8fff4d18a1b201b1e0d9a0388038ec34680faa432d01620161e0abb028f268dd10ce078444db013f82d469580427101108cf8c1005104e843633f50a3e463721414820c28f91b560dc7037501be00e5010730cd782aec3434850503c8a23d9147c8c6e42f8019050a380534428801324090888a6135d0401428f23ffd1f54865a02c402c3c34160827420a010d80f0889b6027f067ccb51c28f918dc879142f805b990c82851c24310a3e4637211a432768529028c8147009c20641464789d6828f21e1110ec89b6027f05a8d08281580427102218b0bc670c94dc1b880dd066be1b1e93b5200f11c649ce01af11afc8cbe0332819c00cec67660d5099de0d55071c039081c48ce9c32f80cc4065e0673819c40800847a4475211d1117e046032ed0a3e428211b08613894e828f23ffd09fc0b0f2acb0e1e438821b140d90071c039094b082e40b7f851b89af8cd88a3e8200211e90d508d56465f0331c0cbc0ce7066d8116508b0844204430226c089808fb43b503d6840b447d10a0a441608028a3e46372215808521456426b214702df2263e1ffe8cdb49ec0331c9d9c100108f486ac46ada3579197c066203328335c19d40664022c223ed112c205a0d8a1c7219fe06b00a4002edc4c3416a40bf847f616dc8bb74356232f835842cdc166c08fb431d2286c145e14a20800847a431b218e9273806bc46bf22059197c0665066b819d82d7a1162102c846c11f705b04a8c898686d521b591b1c06ca037481b90825c28f918dc85290295014640a380641471fa1c850d8a06c806ef0376ca55c2cd8647413b113b489ff09c304e1023509d68200216c1127e64fe0b6084c24260217084a7416c50af2857a42e4011a430e414790c22050c191d051e44db0f0e828f226d87654205909481302094a2dba1aae86651a5f04584226145d8200216c1127c04c01d9508f6451f2281808d20534423ca287883a41569156e859e111f1919072f81e700f3c079a456f847d10d888d8f46cb21b140d900d97071701c840e241007239105b1471fa1c850d8a06c806fb81c40c41428f93178852c0298832dc197418ee0c7e06428320687d4456f814f823e894430d8905b14637217a00fa48adf08fa261dc302c31b90c828e3f4362838b817f40adb0c0b0401447b231b910f6087f03a001d141cde8641456f814f81c7e8ab7436287008200a23d90b628c6e45e7817c417fc18df421f021f80e8a09ae4320a1ba51b1c1c8218dc98d80320a1c850d900d8f08fa17b282d8a31b90c180c1a060d8183816ee07d4421d014f8086811f4436221b191b1e86c506c701b201c1c0dbb0374837981b8e0af744c7823ac135689ee12ef08f6451f216c518dc989e43060306c0e8a0c7703ea247d115be053e03622363d0d8a06c806f5037b81c1c0e2e06d582bdd181e9073023c023380be204844513107c8200a23d90b628c6e4c3fa21ec10fe07400737a2b7c0a7c188042f702f7c31120c0e42fe02fd80c828b7f499d872182d8a38b90e3086c50364038781bf40b7f42a40a9e89f70ab782d8a31b930ea8bcf02f401f490c0891f4471721b14362428f918dc97c8436281b100da80dba037101ba01c3c0e3f0727041cc30c88bdf0320a147090f4100511ec8a3e42d8a600030a4883a02a005f3d104e8b7f4295028dc08e00bf6024221811119c5fb6080288f6451f231b93042852a05038140008f01836459d816780c82848442fe016a40c08945608ec838bd104e897706c701070106c09ab46e58266c4c7c1005305a8e2f46c701c042fc888360413a2fe8a2b416c518dc860442fe02fd80c828b7f4bd8a18640e4a857c4364070886372601c0c828b3b09aca100511ec8a3e4717a1c610e328d8e036401b280e0206d2037c814d1146e0adb024222ae9119c0836023ca10a8413c28f90bf8051c0302214d10e3286ca0df30401447b228f918dc8a5a029485f3c2fb208274234020d82fd88b3b02cf01905090885fc046f81811251211e618dc97e30320a17f00c088e2f46c701c0415b62aea11ec8a3e4637214480c92048442be2237c1c1e928c08f30401451f231b910ac04290a2b226a90bf8098f428886418200a16c5107405400413a2dfd17ec515a1c5c17c40bd9177584338827863722b7c23e88c0e4607a363d0bf80bdf276d05b143622363d0d8a06c807170391c0e4206044bd8901d82f887918637217b80c0885fc2443059e123f06c5070f11d184c789ab851b848486fba1b141c3c0e3f080391d182a885a8c2d5a1763420a011082ee6173b07ff05ac908028a3e4b8b839bc1d560f7e076f01f480fa8078443cd21ec01376042e043381165104e8cd7433621b111b1e8d96465f019800d8a06c806cb81ab00d780d3a071701c840e24100703c8a51e417f41812248638be0b6296b34ba422f280bc00bba078381e241e2e0ecb039703a5816fe871246cb836588fa410010b6297400b54020590cbc8cbe066b81161089417464b7f05acd2e908bca02f002ee81e0e0789078b83b2c1dfc872e05bfa2a3817f4056e284307844433970a8b59a5d040f0887d00433973a8b6c171787ff010842e2616b24b9d25b603e841005147c8c6e4b8b839bc1d560f7e076f01f480fa8078443cd21ec01376043605fd0209d0d8886c646c7a1b141b1c06c8071701c500e421007030221e452dcc85f002a4812d80bb086290c83043a03c101cb81d2c5b5a2d66970a45e503c1c0f120f17076581cb81d2c4596080285b1473783aac1efc0ede03e901f500f088bbb02f0810d8801c3ff80fc88f0f45e507d08302217c0320c17f030242bdd0af486480c390a3e4637238791c3e87104362836380d900dca037481c84254e064142fe136c82d8a1b111b1e8d96436281b201b2e0e2e039081c48200e49da0dd806f2027009eb821d0f0f82540827851f23c1c0f120f17076583bf909b811f443622363d0d8a06c8071701c84200e4f6608f486b8435d232f80cc40ce7066d0116508b08886044b08fb828f218d9147e050c04f3230fc31d410e83c1439bd08741cba1ffc078a421d0fa6826e026e878d41b1437943c5908743e9e0800882b041509cf8200220590864865e465f0ccf828f228f90b60863647ff013f82a5696654304018240c140c1703a201d881dee0f7707cb81f981fae0fdb47d3a3ced0f4a89ba0b3f210c02958865e465f019b80d1806b8062fa25fc139e84e6450b88c78b3ba11280adc0a8e05fd059c52842406a08b08cda433101ae818be85d902b7047d10d888d8f46cb21b140d900d97071701c840e241007204305b04ab2856fd0884088602170585d2c5a84a50b23a594c08b08cd7466d232f80cc406ac0340951e8200211e90b608425044b023ed19ce8cea465f0198819fe0d5b25170400423d214790b608816432f232fd0cc88cbe03300199419ae0cff069501ae019ac0d5e022c2227d16dc892702ed014a1098489ca02e90c5f8200216c12c1604584b0c020590cbc8cbf4332232f80cc006650337033fc0d1806b8067f03578118e14800ae10b6e8b08047a8200211e92baa08164b028582c08b094a9444b033fd11f68cbe19cf0cd7466d232f80cc414a5434094b48200211e90b60863647ffa578024100458447da335d0cd88cda465f019800cc40679069b035b819f40d3a034081ae8153e094e42d902ed80b880b8702e28130918be8554425881098188e8b570327092b8200211e9084a0896047da339d197c067c067f82539176c130a08f4851e47ffa19790cc28cbe03310335c0d200d2a0354033a808b088fb424a0249c0b5c8528459b0a1b82d8216c8094a563e08f4851e42d8218d91ffe9580442f010c02958865e465fa19850cc88cbe0330019880cca0cd70337033fc0d180690069501a600d3806a8035881ae019ac0cfe069b835ec1abc08af454f8227d11ee049404938231c0b5c8528459b018e9143695860ac4a16c8176c0c260260a273d18be84ee09690ffe053d817b0555c16c112fe156704e502db90c3c317e080085b0422ca335d0cd88cda465f019800cc4065e069b01ab01a7406b6034081ae8153e151b4ab382db90bb404c244b302059094854f20b608b87270d040042d8218d91ffe952d0a97054a808b28cd7433623369197c06600331019781a7606ac06b7033e81a7406b6034081ae82a36953c04a7220590b640bb602e202e1c0b8a044c02612317d155e84b104278311d16ae0c9a0ac3040042d8218d91ffe84a6020c82db90bb404c242e90317d0c288c86059b0aaf8a65847a820021108a7cc1e40a89c16c108b28cd7466d232f80cc4065e035601a042a30951b425282db90bb40966098505b04a5b25200a5941001102c948d425202ed8a5b428f91ffc074c072f03c691e540f2b479703b380f228f27078f015b817f404dc08fa210d00d888d8f48b281b140d900e2e03908401c60744db8a564221829b614f3422602059279851760800847a431b23ffd247c1208022c223ed19ae85a5065f016b90cbc0679069d81af00aa40b36040b21581157e863a44270327c957c11e90b608fff442f052b111540cbf491f048200cc008fb434d01a780b4a05ae42a912418218052b10cbc8cbf4330a32f80cc00662066b833b80d30069c035401ac41a9c0cea069b835ec115e889b0a2088fb822ca4d904c342ed84c341b2037542ed85b741138a55431b918d68c6a430b104f89000400827089d6896213368200221780980842508b10400423d216c10cbc0ce703560205911f68b6e442f0225812cc4d9a28fa31ba0bf819061ffe878642c4078c87ffa1d610b101d9218dc8c6b4635230a8827c10010b60945d466ba3369197c0662032f01ab00d02081645b7212900b60898645cf04c08653032a82c1435ec8e341184245416c10b628636463723ffd17ac05f005ef0190516fe864c05cd018e916dc8b36053b8aaf85fb830391c5c86c5037f038180aa0514e0a22265e18dc85fe02f80514c320c100108f48459422c21108110c089b201704014214821584d7c2d3c565c1005147c8c6e45fd02fdc09900641459d81444254e924704cba20d84adc256c4cdc14f88fdc1b141bee47ee0b60863647ff03ffd166e088602d7222bd28600a9f055521559170c05ec453da31bc161c2d3a0a3c85b0431b23ffd0b480abe031d22aa90aac8a1a05c3047f824541b1470f437dd2156401e1c3e871046c701b201c0e0dff02a80ace82d8212c8173604f0462fa271c260c18d91ffe8b5f45af24668281885a6089713fe823d218d91ffe88fb42ce012240910063a4457a32780ca0089f4268225f89ce411e911ee0494022208af8200211e90d508d56465f0331c0cbc0ce7066d8205911f6844108b30c0f4380a3638717c190517ee181a08008fff432f01af0102c91c6022102d7d2428116621561c720d8a37de08b2845842211284865f01af08e342fe8939c3ffd19b691fa0663835585af424ad145e18ea11ec8a3e424b024bc29a442c85afc4db866bc16c518dc8c2e06159011847b228f92782057c448d8245829a423d9147c848c048f05348637231ad18d490834615832980e20864143640721865f068c86ab0b5f867388fb823d214790c6c86614331033a81af608fb431d2285c14564e7211ec8c6e4595016582bcc1c788534336d26b08cc7032c834b8294414790cbc8661465f019881a540d7b268705f1132f0d9e036e0372c9c5430b817bc0c6b499d06048367036dc1b940448269b040144d7210b04d5c1714555c26e878f437291b9686c506c7038781c74420e1c5c8718436281b201c3c0e3b214d09ba1e550cff4340232f80cc00689068d026fc273432f869542059197c197a0a1814a20a3826ba147c89ba1cbd0e3f436281c708534116109808cda43310681835e24849197c0442066b84a1022c42d3c935418e921701aa215b647220a3c8636466ba336d197c0cc7035e034b8238c063a4515852882d8a2659133485ca12b70cff4340a32f80cc406bc034b0471829443ff8267c078a45e3878487ff0179017963e9a0d901c42251038ee0d8a1c2a13ee05140a510400423d214790b60863647ffa162826108442044304c2d197c0ccf066b835fc08b08432442382118261e08fb433a233a919d68676433001988198e066506870356c0d0a0d7e04c70267d09a28a3f051704918925c14791ffe85a5028b1274832f0339c0cf24b420800847a428f216c10c6c88af466ba19b119b48cbe0330019880cbc0ce7068301a180d5806bc0677834e80d8006ba04c704b750a2c0a3f0290028b8248c08fb4245218e923b60b6e45f58134512ce05d205cf0205918be841806430aaf82d8218d91ffe92ad4269217440bec0b6e431d22f5c166c05ae42af05568200211e90a3c8fff422102218102c88fb42d28145812568426255b0400423d214791ffe86a846ab232f8198e065e0673819e419b604584457a1108110c0816447da21180b4a051612570fff42d2892b868301a18935c100110be0431102d0471254312a3147d051e44af014504efc17c00a22266a147c862a051b027b90a68850e09c10fff45af21694943c31b91c3c87104832a1b140d90071c0390831a918d68625207f0bb624910d8e0da30b6e42ed04c2836921b2038c43ffd16be915216bd0400423d22268112e0816432f21985197c0662066b833a808b2888611f706601af510370c091083181d12711257056e181d0d8e0db1067a467ba1980198e0d070344026384cfc31b90c0885f00320a1890657438b90e3086c50364038fc1c7642720da88dae43628365c0e380e46215b0c0e42f71035847b231b9165605960b0504ba0bb108a70acd06180234831ad13ac8e3a46c70ddf85f5818e923b62dba0bb42dba0c34325e0a3c85160517113986c701c9064bc1581157e85d00a8d0400435423559197c0cc7032f0336c115e845842210217840b411e90a3c863645070283c294438fc1c9c0724038c122887ffa15b03ed416c518dc921e0603a17e817ee0b7f4320a18641676325e0b628c6e42f702f7c16fe864145a791d9859f0c9784a384c0825704c0866da331c6ab410010d788d7b465f0198819ae06610457a1165112e47fe08008ce74675232f80cc40cd703308116110bc0430102d0ae714f70625195d06960a510a8e153d0cd7466d232f80cc40ce70338919f8842840182b424788717411e90c6c8fff44930169808e8863a485c067085cd0b7f87078386c893c11e90c6c91d31fff0d8e1b9706c51c0d0400440b21130088822ba083029ea110c116617ae0c1f191d062902fc8cae850d0c8e8200216c114dc15c20b32059a22690df746fd21b140d900e3f038c11c8851f226e813761dfa181e9033181d051e431b23ffd0cb006590c75040142d8a12a409500b7f44b7882787ffa335d19b68cbe066381af01aac119a16bf04014437821a8413c31b918d6911808200604858f914d83c2217907d543ff814d40e6b075383b6c0f5c0f8703e301f211f2c45aa08f488ea423a22438124c23ee08f4863647ffa16940b4808fb42ce063a83622363d1b2c86c503640365c1c5c072103890401c8a8c14790c6c8fff432c019640a4c0a4e031d21af11afc8cbe03328335c0ce006760475245bc23a41b111b1e8d96436281b201b2e0e2e039081c48817411e908b0845942488121847dc42a822c491650f7d0bbf02ee0b7f8200a406910dc400a08028a3e48438209d0d888d8f46cb21b140d900d97071701c840e24100703df215b88924169089cc15b88174194029442d7d22962d7a1b2c900c2291047a422c2450822cc1b111b1e86c5036401c700e4242720928048811f706c5038e0c6a82340827836286d487ffa2d1c168c047a431b23ffd166e0b36047da18e90cec86651afd051e424e0fff859b063a83682369d0d8a0d97071f838f884e431b91ffe8b5620ff109f205d0c87064d863a82b9110f83628e2e871721c610d8a06c8070f038fc1c7641be0d888d8f46cb21b140d900d97038e01c840e2441be0802851e47ffa43f10cb40f9a43df210d010dc082743622363d1b2c86c503640365c0e380721038910ad8200a14791ffe87be421a010e810dc0827424e01b110d8c8d8f4364a36590d8a0d8e036401b281b2e0e2e06dd838580e280721038301c480ae210db0860015b8607c2a3816fe8a7e153d0a3e42d8a31b917ac10be07bfa40cc15be0bdf02f7030390c828b7f426e018a40a9005d8485f858482cd0166411f685a60c75047a428f23ffd126c093711f7109f147d047109750fff42cc02d7d0aa890360d53063a465f06bc86372329819542c1e0ac40ac6160d06620d550401447b2233c08cc41e60b6290a518dd06c51c7f04340f7d0a3e451d016a424d442382d8c31ad18d4862506270190518542dfe13743c7e212a108b02d8a31b918d68c6a4615830b8207419060b628e3f4390a1b140d90071c0388031ad18d48c2e209b0c6e470f21b140e3841a210dc1efa20dc31ba0868086e104f05b14635a31a9185c410a0af48af7432405a1851b853482942145847dc1211104e8dab43640d8f828e0534846f8484847b228f91274093b0909104918dd0e2e438c21b140d900e3f071d831ad18d48c2b209f0c6e470f21c410d8a06c8071701c700e4206044635a31a91856411e0d8a071c18d70c6e471721c610d8a06c8070f038fc1c7641060c4a1906189c1762189c2dfe0bdc2dfe131e135a119c121218d490460653064182d8a31ad18d48c2a02eb0b7f8635a40f8191e19060b628c6b4635217200c482dfe168c18ea0b50126a17bc2dfe0cc034ea0bf42dfe0d8a1b420b628c6e42f702f7c808c2d1c47dc303d2052303a1b4c86ca1bf70466090905fa02d8a31b916fe8bdb05fb864185fb82f7c320c16c5181e8c0e45ef02fd85bfc147909b2403e0b6285e005dd0b7f82d8a31b9181e8c0e45ef017c016fe85f90c83051e428a025784cfc365c3894205911f6866143310cea851f231b9196e0cba0c830b7f4413a1c491b2e365a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17381 21476 == neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17381 21476 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 6 1 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b68 : f 68 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 137, 153, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| neg 68 ||| neg 76 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b103 b107

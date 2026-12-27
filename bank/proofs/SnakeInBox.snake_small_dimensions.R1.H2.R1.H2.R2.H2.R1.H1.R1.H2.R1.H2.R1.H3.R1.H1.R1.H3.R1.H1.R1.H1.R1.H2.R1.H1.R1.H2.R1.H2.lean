import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9866109059) (leaf 13087432835))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (.fork (leaf 113811198828687) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (leaf 114910844559503))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715094446217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 123708011454623))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 126945623549545180858433668)))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090)))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 59926403964965) (leaf 59926672416805)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (leaf 130303739076749))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 105015105872015) (leaf 131404458745999))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (leaf 35737416622125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282251414)))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362575929)) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362477601) (leaf 12953575613))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118210990497927) (leaf 127008023109831))) (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (leaf 57729796874309))) (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458688525) (leaf 59928820162629))) (.fork (.fork (leaf 44535388872717) (leaf 59928551661581)) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 44535523156041))) (.fork (.fork (leaf 123709085573265) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (leaf 141453323896930263275028676)))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 119311441649815))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 123709622395033) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 140202699579551))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 6913024035)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 16309346531))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 1908841)) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 139104396091621)) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 141303419347177))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (leaf 139104664330421))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (leaf 69826975162423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 122)) (.fork (leaf 250) (leaf 8389615723)))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (leaf 139105067245805)))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4325683) (leaf 4227381))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4325725))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4227433) (leaf 4227445))) (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4292987) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4522399) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440501) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4473273)) (.fork (leaf 4440509) (leaf 4407743))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4407799) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 11543085067)) (.fork (leaf 11677319179) (leaf 1531915)))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 12550537232) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 14698020880))) (.fork (.fork (leaf 123154966773776) (leaf 15771762704)) (.fork (leaf 131951059927056) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 10201751576) (leaf 1335443))) (.fork (.fork (leaf 11275493416) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 1532051)))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13825064979)) (.fork (leaf 14228283476) (leaf 1794195))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925267) (leaf 16107331696))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201423896)) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1532067) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1794211) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 12550733864) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 109962706092076))) (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 11677687854) (leaf 11677818926)) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12550832180) (leaf 123157382692916))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 136351522422836)) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 14698332214) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (leaf 13825957966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1532011) (leaf 16107659376)) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14228676692) (leaf 745539))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 13422518344)))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 116562057658446)) (.fork (leaf 13825171534) (leaf 13825302606)))))) (.fork (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 16309141582))) (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (leaf 15772319828)))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15034179680) (leaf 876635))) (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16108052592) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 17)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a7063383b9c3902132906ad82d6c1eb608db068d83c6c19360e9b056d83f6c1a0e0f6705048342422aa0963073185d542a5219d48beac2b4c12a60b65069182f0c167919d5850083b741626086907f28254c1b860b3d04818380c3eab0bc104c045d5611120b1307d4838cc1aaa0ad304a94455611120b13067687e541cba0fa904a9835541cca08b08fcac28042f2b0981076e8344410d209e507f282f94312a0bc104da83ff4167a09a308cc462561dba040307ac47c561dba0ffd05da46c561dba096d063682ff4085a0b3d06de82ab22c2b04010215824ac1b660d7304d983e2c19020a210df2c26641db113e58444837fc17fe164505c48619414fe0e7f0e32825441a221765070d8286c2651176585008746435e20ea704c083a6c1535116587738379c1c360f1b0c1c8746238cb095b086c854e230cb0889058983fd42a4a0aa90754826a412a2095b06ad83d6c1c360d1b064d83b9c144e0d070593872041eba08dd06aa83b4c33a115258da286496284a0e1b08c2478961a360c9b051382c9c384b099d07ae450961402088907fa8216c12b60cdb06ed8281c12a20d510504834241a220da906f682784130208b1058d831941e361ec88da2c28041476093b070d83c6c12b60b1b0e944591631721c0509ac86a14330a0e1b066d8376c39b219290504834241bda08b08cc2c28ec230b0ee70e4085a161dda1f588d42c22241bfe0bff053f839fc247208c90e6c8386c1dce1c810a9c87a641aa20a7b05e48326c08760a088e02c3b741bfe0bff09ec8720426f20a7f073f854e437b20a1b054d8386c1d360fbb075386bc41c720a3904b18398c14fa0903059e44de611121fb90464841e416b60f5b078d8326c1fb60b270776861e63fb20888883cc76e414011fb98500828ec1c36095b0edcc25441aa20ec1077686ae23d730e9b069d82322357314b9080484f64390114b988188280231730e6707b3855241c360e9b050d8236c37b1153984ad82d6c22730e1b078d8229c18f61e98891cc24ec3bd20f1b0c1cc2a9c35e11039876983d723fb30b0907e48337237b31ad9050044f6614020ee706f3867661c360f1b04ad82c6c35b3095107608260239b3088904ad8376c391110d98b28872023eb30d0907ed83c6c2811135984448229c154e0e1b078d8256c1bb6093b0944449661d4e0e9b054d8670230b30edd07318333414c609bd07fe8110a3b330d550434839943dc1119984de8298a3d331af1051c843041c7112998fb88349a39330e1b078d8286c18f61f198500828e41ab20980898cc374417e11d19844483fd410b6095b07dd8281c12a20d51051c838e41b521cc1058d827841e360bb90f64477a61476093b070d83c6c12b60fbb058d84ba639820a388e74c3b7417b20bc107de83ff416791769844483b7416260ff505c4831741922095104ad8356c1eb60e1b068d8326c088e0d47063383b9c144e0d07059382fd4390208dd046682b341eba0ded0701826741d260ed3075182f941aa913298500874a612a2152986888260232530a01044483fd410b6095b06ed83eec12a20d51050482f24119209e1049d82c641e360bd9058d863023d930de70e408355235930d5107ed873261e360b5a8a64c37fc2e920b05044282d3a2e930dff07ff82f5c1e0a09568aa4c280411120d6707b383c6c1d360fdb046d8282412a208d105b0822241cce0d6707b38386c1e360e9b051d83f6c11b6128984648722628620a088a44c100415ba0d7505ba83c0c12420a210da84742611120d5104ad8356c1c360d1b051d83cec125208c88a04c2d6c1a4e14608804c22241192106105e48349c3ee20b088af8c7244119119f184a8823741eb60c9b059346bc61dba0a8306c182cf229e309530c78c370c167910f18499835523ee30f1b07ed45dc61ea6087d021144dc613020ec10504455c63c22094a8cb8c37041de91171876e83fd4146a1a71863e82ef412c51c7184fa83bd418fa0e03059e47ec614020889076e82ffc19aa0ed5072f858c4133e0dd505cf837b411ba0e27049382c9c1c360d1b064d828ec138e0f5b04648354417921bd08b18c2fb415ea08dd09e882e1a28630bc906a8460c61192103184c0824ec1e360b1a8de8c2a74115913d1878d8349a3ba30cbf06ea8277a33a30ded04ce44746114e0aa7070d83c6c1c4e109107ae4534614420c808c68c2b84119110d185318398c137a04228da8c320426a30bdd04b9835cc1ed51951849c822e222a30b130cd0856422ca30e1b07734694608b20c808928c3b7416260b4307a18298a20a3088907b3863841d360a29046d835422b23088907fa8256c084e0d5105148267225230c9d0e70472461c360a3a8a48c2804164209808848c22241626093b06f385f0226230e9d04a947446161a0aab0c88c36cc1e55111185f4832e23c230db304654584624220b8c8d08c36cc155512118555870461b66042a8a08c22241626085d07ce823241d3a0a2904a98354433c3158107734478619a609528f70c222416260a3b077387386119214e1852e8254a31c30889073383d9c1c360e9b051d8236c11920ba904a844586114e0aa7070d83c6c12b6093b0a30c25441aa2106184448237419ba0ba90514823223b430bd5069a87a8233430e1b07738254a3d430f09056e862841b120ebf07df82f7231430add070f82c7c17b91721876e825f41a6a0b3d0726826f414460a628f10c3bb42c430b9d046e4688611120b1307ae83d34119a08a3064885f0612a61bc1874e8232227830f0905f782f7c1b1119c18d608254223830edd04c18320c16791ac1850084b061e2209808e60c280412a218c184e08260221830a01050d8229c13020a01076e8270416b20951059e8236c14fa0e9b07b38258a28830a9b074d83a9a20830a0104ac82be413020951050d856061c36095a8cc0c254423030b1104c047a0619020d890439831cc14151c818589837fc17fe1101053f839fc12fe0a1f055f83ccc196609528880c2c4c1bfe08b3055983acc19fe0d1f05df82dfc12a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb89022486caa21771adb0bad85cee11120b130752826941aa9153b854f822242c760a490d35458ee14020889058986b6c2b1a18db070e833741c4e0d2705938386c1e360c9b050d83f6c1eb617ea8d6dc2654172a0b25063f8572a31b708890816852341191175b844482c4c252216ea8eadc327429c1155b875087ab232b70a0104448234419a20b4905db82a041f120e49049b82c941d42154905848376c17b60fdb021d8386c1a360f1b064d8296c114e0ee705fd82d6c120e0a7b0d7886c34299a095106aa828e415f20d908d0dc386c1e360c9b050d83f6c1eb614910bf5c6b641a111beb876e83fd434e204348af5c389c1c360a1b0a488580a2dd70889058983fd41f820b210a488286c16360e1b078d8109c1276099d046483b4c1f521a0a8b35c3e7412a51a6b8c558237419ba0e9d054e84caa20d70b13050d82c6c15360e1b078d83a6c1c4e0e6707538237419ba11c10848838cc1cc518ab8713858ac1c360a1b0a4846cae1f3a10908995c41442b221251070d828ec28211e2b86ff82bfa2c57088907138349c164e0e1b078d8326c14360fdb07ad86f6428620e088ae5c22241bfe0bff07ff8670c1f82040907f88792c1a3e0e7f05eb8524414360b1b070d83c6c1c4e093b0e394792e1dba0b1305ff83ffc1fea1aa308458358c1ec60a3d04c9825fc1fae1491050d8386c1e0e0ec702138389c086a0cdd06568267221170fff0d0582c84086d1b0b8444823741c4e0e1b051d822ec10d208c88b05c72441c4d1a0b844482ffc3d461491050d8246c16360a9b070d8346c1e360e9b042d8256c1d760b7b07138399c1cb60bbb047d824ec1bce0ea70928845cc1c9e0b8f0e39465ce1a06096288b9c222417fe147307d782ebc38e716a3046e451ce17fe19b306bf441ce1dba0fc304e98298c12c60dbd06fe82cf233670b13046e833741b3a0b1d0d998340c1cc6096307198334c153e09528d99c22241abe1933048f85a8a326708890b198343c2d4516338e19825bc112e1b528e19c222420660a6f0b51440ce2fa60f170da945f4e08020f09044482c4c11921e21052e82ea412a60e510669832741ec20a63051186d4c1cc21edc8da9c2224142a0add076e82c4c234608a506d283c7c12920def0f1083fbc1d9a1ae306f082e441b2209790c898568c1bf20f2306d182cf414f20f3d05678281413d209d904c5836cc1556096b0b9082f7232270a15076e8398c12c60f23056182cf435860acf05d28281413d209d904c58362c1b660fb302258352c12720cb88d71c28541dba0ff507288470c1ec209e10d6182cf41132097d063c82b0c38c60ed90202824bc1e460bf88e31c2b7413160d8b06d983ecc12d608ab05ee82f54151915a3876e8100c11b111a38b51822223d470fff021b45a8e10ba08c88d51c280411120b1305ff83ffc13420ca1046b8275c1bae0fd704c08286c16360a9b070d83c6c1d360e270733824ec1bce0ea7046e83374119211c1052e868f233870a9f09a14470e15320e9904fc824ba35870edd05e18258c1f7a0c788c61c389c21870e1b0fa1c286c368517438bb68286a36870981050044d0e16260dff05ff83ffc1fea118305bf8364c14fe0dd709288259c16ce18e1068d8326c144e0b27046e867441eb9118386ff82ffc1ffe1a03067f839fc17ae0eed050082224307a199c8d81c2804147614b9070d8256c130e197104a84580e25fa08888d01c22241dba0b1305ff83ffc227a0b6307b1828f41c7a0f9304bf83f5c277a0bed0a9e84df425fb0e2705938386c19360a3b07ad82324243a095089bec2804111208dd042e8232414760e3b049d8386c1a360f1b04ad82f1c163609510b1e839b2277b0eed0444854f42d3a0a3b071d8386c1a36095b07138269c1cce0a6704a88110c1cc61fcd0f108268a2a7b0a010c1e82222227b0fff0a1e810da2c7b0dc104c0468f623c20962891ec2e1c2382181c8a1ec6f7430b9183d892e82324147619d9049d46f76140208890638839c4306119dd846d83a6c1ecd1edd820083c241ac20a97064b837541d9a1d11052647d76116a0bdc8baec100415ba0b9907cc86d422abb098b06c5836cc1f66044b06a58654224bb08890554826a433e1185d85ff866741afd1f9d8908839322f3b1acd04c546e761dba0e6304b183c8c31e1199d844483bb4393a169d84648487410ba116c8e4ec2c4c14760d3b070d83a6c19b60ddb071383f9c1c1208dd066e83e7411621a1d864e8254a243b088905d4850761a221b6c8c0ec3bd4156a09808ff6c3ecc1ee517ed8a948280237db0edd0f8a866b4176915ed8640867b61faa0921067a47bb6144216ed859a823d235db0f1b055344bb61cc609630a76c3f0c178610ed84a98348c1679176d870d8389a36db0a01046e86e341c4d156d86488317422db095104348256c1c3608ba8936c3fcc1b111c6d84938349c164e0d1b078d8326c110e0b8705b3845c413e919ad87018398a235b0e1b050d47ab611120b1307ff83a94134a089f046b82e3c164a172d86aa86cb6140e11390483474b635e214cc8a96c3ffc1e9e09ff0816810da2c5b0a0104448286c14760981074882322205b0b2509f247f3614020889044882c4430611dcd8a4482f7408560db304b547b3618e60a0b06c446b361b660ff28966c3e2c1ae6092a8a66c3b7416260963073182c8c114614f089a6c55c41af11d4d84be82cf22a9b0edd058986bc412c60e63059182cf41b860a7d04a9838e41dce0e1b07dd46e361c360a1b04c04763617ea08cc8ac6c280414760e1b04ad8376c12a20d090760852e2291b088905c4831c432191f0d8766824d41ae91b0d876e82c4c12c617d50731464361bfe0bff0da284834324a0e7e8906c5bd41d6616848a06c2224175218e104a88258c1cc60f5b0baa8326c1a0d19f587fa8356c3c4a0f5a8b7ac280411120bff07fa829fc3b6a0e1b042d8256c19b60ddb0503825441aa20a090684834441b52098104f082c6c1e360de70e408355418ca0ced0458476d614020a1b04cd822ec1b76) (ReplayFast.packedGroup 6 0xc9904f085cec0846044107888344416220a650e4f8292414520e9306a983554082a0f6507228d484654209df05ff8cc844ac20b6d066e835fa4ac30a15068982ffc7e420d7f043b83bfc193e087f049f826bc1fee0a2f08e8845841d9a0ff906ce823b43ba226a11ed0836cc151608cb06f58296415260923047c4f68608560f2b06ba8507c1e1a0bb304c683ecc7d430e8b06658296411f126a1869a8388c3f3a0d749950c285415ba0d1307218350c1f9e0caf07fc83de441431571055c4fc8617fe0a5f06cf847441d9a0d9d13104cc8617fe0e971210823b422c1352182008285415ba0f6904748383c141e0ff909a682ae24c430401056e82d541eaa08d506ba848441f193421878a836e24843040107848285412c20d61054b8325c1a2e0b1706ea83b341ff20f0d055c832ac1ae60f4a92e0c3cac18d6089d05464c7061b5208c890e0cd1041c3608a714604db061dba0b130d7882f341e860a630cee8254259830dff05ff829fc35e20e7e9460c37fc15fe08ff0d784fd061bfe09bf0d7882efa4e830a01044483b7416260dff07a18294c1ca60b7f05e68298c12ce0f67068d83a6c137608db06a882544193209810570834441191344186ff82ffc10b6095b07dd8281c1c4e0e6704738105c5b020b7f053f83acc179a125096c0c222417fe103f04a48352417122e811280835fa5d030889076e82c4c1fea0b1904f0863bc08a2091b058d82a6c1b520ba9068d83c6c1d36091706f383a9c39020b3d06aa837f417fa0e6505998254a4a0316ff1080850fc21fe0d509080c28041dba300106f383c6c16360aa7059e83ff448020d5506ae874a2480308890754836a43efd3001844482c4c39020d5507f2836a412a6095104ae8274c11da0de28b7fc2224277e117f06aa836a412a210ff85e6878aa3eff0a0104f38379c1a360f1b06cd82c6c3ea9117f85008720413ce0de7068d83c6c1b360b1b0553826041a221d0f0e7444efe14020889076e82c4c1f2a0e950a1f811441a220ba905ae83b4c1302091b058d82a6c1a360f1b074d8245c1bce0ea704a982cf41bfa0bfd0599450fe1fea0bb904f0440fe36be1e2a8fefc25ac1ed60db306b9810ac12e6141e8cefc246c16360d1b078d827ec212208c507c2824a231bf1eef05004437e12da0d6d0476810b236bf0889058982ffc15061af1065382a9c1d4e0d1b078d83a6c14ce093b06f382a6c3902173b0b4f823241c3a091d055f82f341eb9169f85ff8627c383e0d508e4fc28041a6213708c4fc28041112042904c083554343e0b13049982e8c12a219c105888268a343f0bff05318707e179a0d7e8a0fc1004190212b70c3b47fbe15c20a788bf7c2dc410d11bef8c6082f6227df0bf30739838aa2bdf0db30936467be1ce60bf288f7c27043ddf098106c88246c1a360e5a8e77c3b741fea136e8c77c28041fea09e104c08344408a1136f850d82a6c1c360e9b05d38399c1d4e0423059e8348c18c5146f82008285412d60b6b07b5836cc18e60d7304a5810ac1496097305ba82cd4190208e10a57c36e413720ff9049c47cbe15ba0dff05ee8220c12d60db30575464be142a0a0505f4827622c5f0401049085342245f1dcd056e470be1e120a15069086f3c1b120eb1089b46f3e08020a150534837c417e20db106e8832022d9f1a0f050a46b3e142a0a0504ec83b6417d20de90bae47d3e1dba0ff502238351c114e0bf507a683ad416791e4f864f836222c9f0cf50215828ac1b660fb304d5821ac3f1f0fcd069645e3e1366087304b9836cc18e60d73047582fac1ed61c0e8d47c63dc1901128f844482c4c1fca0d3304648582c11b9170f8434825b41a221f148e87c28041ae209808c87c7ae41fcd110f8a5c823223c1f0f1b06f38254a341f0405074c83b62381f08a7077382b741dba0d13058982b0c17860fc3059e8254c12fa0dd305ee82a4c1fd20bd5047183af231ef0add04d9825cc1b660d73021583dac2aef0cf5047a82f541a6a0bdc8b3bc3b741bfa0da3059e83ef4356d187787ea833d220ef0fe7074d834ea2f6f0a15020286f92276f0a150502827a413b119b7850a810141b320ed88b5bc3b343dd91ab784b2839e2256f0401021083884190118b7858986e74194609528b9bc71c41db91b37863482fc2266f0a010450826022a6f08c104c0464de156211378634837c23c6f0a01079082602346f0bff06bf448de14020889058983fd4214e1c1704688334415a20b4907a482edc15020f89072482cdc380e0e2504c28242432b60ddb05ed83f6c19b20e1b068d83c6c14b6097b077d83b9c18b609bb07bd82d6c120e0d2706b38237419ba1f17074a834cc1dca151704a9834e41ca20cd304f0831e4358608988f8bc2c4c1e8a0d55051983b4c12a515178589834cc1dca095306c88334c169a0a628e0bc280411120b130e938569c3ece0ea504d2829bc1c4a0d5505038241c1c360f1b050d83f6c29220d090538826023ecf0889095383a8429220a1b058d8386c1e360e270733824ec11ba0cdd092884c9c111208c90cc383ea4172a0e250ae54569e11120b13070e82dbc19ba0e250e6344a9e205a1a6b0cc382654268510a78722845ec380e1d270b3d44c9e17121b2a8e93c222416260ff506928731c11ba0cdd048e87d1c08920b930b9d8281c1c0e0907070d8346c1e360a1b051383f6c2922099d059882c22398f0a0107138349c34360b268fa3c2224162619870c558299411ba0cdd051483a742b0e1491050d82c6c1c360f1b05038399c1bce0d550928834cc12a515878d64861e2330f15eb046e83374390e14910943c563431b51c87844482c4c14360b1b070d83c6c140e0e67049d8379c24a208c9052e83ea412a61207876983552380f0a01044482c4c11a20cd1056882d241e920bb7069b8349412120ddb05ed83f6c1c360d1b078d83b9c15f60d27046e833742cd60b1307698234c0889117b84c2831dc2cf708890589854ec1d4209a10a488286c16360e1b078d8281c1c4e0e67049d8379c11ba0cdd0928824742176))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd89053482f441de131f98a9683fda43f30cd91b7c8bbe645f20ff69b7ccebe4127d26f98c5b8398a75f30ecd1ff44abe67af21ea2997cc3fd459f122f986928670a79f30e1b0b164b3e6088e0d4705fa8b6e271f30ff507138349c164e0e1b078d8326c088e0d4706d382d9c17ea18589ebcc324467312d7987ea8238408620a1904f88c5e61f021fed06f94f9e61c4e207905934d9e67c3225b90f514e9e6336e0bdc953cc100415ba09b304b587d74190134798200858bc19020fd507ba4c1e6136a0980903cc386c193608a7077382d9c3a593bb98d768379a57730e1b19dcc281c084e0e271cd84b6e6132235b9855182b324b733f19166c83acc179a0885042e8af64127d36b9915c89ce41c360e271c9c83d7245730ff50732884e41c3608a70f4c821ec18f60d1b078d8289c1a4e1c24939cc229c3d321af1043d831ec1a360f1b05fd8359c3619393985898281c240e1590909cc281c1c4e0d5507ae839942b213a39850083fd413020a1b070d8216c140e36a904f04e0e61626095107ad867d419360e9305938a92419a60f5c95ecc280411120c911558825446732095b046d871941d520e1b074d8286c133608bb06dd8319c1dce0f670bca8533259b30dff06df828fc139a0c91062e89d6412aa1c810cf0825424eb30edd07fa8e9642992095119cc8256c17ca0fe5070d8111c1a8e0c6705fa82b34119a0e0307514e9661bfe0ff51f4c8ce641a0a0e0505578fe641c36085b04ad8278414a13f9986ff822ec10d2381905b88ca6417ed339987fa825442ada095b092e8386c088e0d4718ccc2fd41f5a08cc9f4cc37fc1b2a0be504f28e464155e329987b788a661a423c998b678b26613160b8b06d9839cc13660ff305f9870ba7e330dff057f82854179a08851b3483fdc1f8a093f06488254438ca0f4e9c8cc37fc147e0bf704e685da27c330e8d0766880643c55261987738379c1c360f1b07dd82c6c3e312c19876e836f4137a09d29c0ccb6a418e20f910434480661d662e689ff4c10041e120a15069083f1431ee3ac90215828ac1c56092b06d983ecc1ce60d7307f98322c11560bf307c58b3a41b112ae9850a82714379d22e98713872641a4d2ce98534837c417e20dd105e88272415920c8106a08b5a26ed30401050a82b742f6e19b702028faa419012d69850a82b741db20ad905028346417aa0abd05464b9a610fe2ba89b34c4f942919266993548aaa413660bb30c7b836cc1f660d21079583aac089e153904a8835441bc20f6107c6831d416192ba987ff8e524559231a9021b4b6a610ba0eed063883424253208dc98d4c2f34110a3ca89f54c276408320bdc9b54c31941aa926a987ea8388419e92aa9820084adc2dda0c809e54c222416260ff51f14848e42a721b2d04a8835441b520ba906aa8f5241c3608a70f4c821ec18f60d1b078d8289c1a4e0f5d1ee8841827c530401078482854291a0f4f07fb8348431ee3ac90215828ac1c56092b06d983ecc1ce60d7307f98322c11560bf307c58362414d20df105f88374417a209c9056483204151a0d4105ea82b6475120d189d64c7bb4283d2ac9850a83ffc086e0bcd04428c324291a0f4f07e283fda61930a010444854e4365a095106a8836a41a220d550dc68f52610b61d190a1f8360c58613949844483ffc15862f8906ca836a417ca0fe5021b8a9261dba0bcd04a88256c11b60e1b074d8319c1ece09630531837f413452f8987ff8da24086d27898495858541ae6092107c583b627b130c7306d54b6261dba0b1302198280c13452989876e8ba2413460a03086f4ba2643620b129b44c2f34110a26089d44c1004142a0add07a785234140a0ff707e28348431ee330919b88320417ba1eed022c824ac4a120ed89984c10041c020de90a0f84b3413b1250986b983e2a72130a01073383d9c1c360e9b050d8236c3a512609858988fc41122095104ad83d6c11b60e1b064d83a6c1dce0d07059383d9c1aaa0a6306518254c1da6085d07ae48fc611120b1307fa8bec45ce22af1070d8256c140e04270713825441aaa0ba914d84abc614360c670bf682c4c12a20f5b046d8326c1d360b2707b38298c13460e3307498237411da19f499b8c100412d60f6b06d9835cc08560973064087bb4166a3051073b4b9c61dba0b1306fe82ff414c60e6705b3863841c360c9b07738385c1a0e0b271758840e41aa92fb1858983fd412c6096705b3863841a360c9b05138341c164e39b186aa8a6c61eba3dd1046e486c6086610de9f58c7f7c17b92eb185898254c3dc20b329d58c3c743d992ab184538560424b122b187598bcc466621251073383d9c1c360e9b050d8236c33812f318d788a5444261273185ff82afc179a2cd09998c28041dba0b1305ff82d0c14fe0bcd075988744426320d116484f8c624a2096705b3863841a360c9b051382c9c45a208dc9618c3b747f220fb519e88a304114e0e1b07dd8269c17b204030d1b82f341f0533d194608d64414013dd187698f3425ba30db307d9826cc145629d1895b85bb4283d21d189288db041cce0d67070d83c6c14360c7b0df748b461eba3cd184768267259a30dff05df8fd041d6608a70bb68da4241a30a01045383a9c1c360e9b04ad82a6c33013351845382a9c1c360f1b07138379c3902116094a8c3b7444a20e1b050d8229c167a040305ec8670439920c7a9128c3b7412b60fbb05ec8100c24b20b3c9428c52bc14293051895b823d240a30ecd07264fe46140223111d888ca446b220edd06ff82cf435e20e83076f4d646114e0ea7070d83a6c12b60fbb054d86fbc12a13691844482c4c1c3a091d07ae4ca461bfe0b7f05c182b7a59230a0104538329c1c360d1b04ad83eec1cb6095105ec827041b213b1186ff82f341b9a0ede9188c37fc17fe0e7f05c18237a4a230a0108f78254252230a01044483b7416260ff507748376443820b430561878ac10c60b830d78871941f4608a7065383a9c1aa20951070d8346c1d360f6107dc8378410b60ddb075d8281c1c4e0ba7020382a6c1302) (ReplayFast.packedGroup 6 0x173b0212829ba5c3b08890589838741a3a08ad059f4c876111208c91c3a86702583b0fff071b82c3c151e0e5705ce823741c4e092705938386c1a360c9b051d8316c1eb626ec96f6c64dc142935ed85ce823741c4e0e1b050d8351c1b8e3ced06c7895b24ddb088907fa8278411920c9107284f3b614020a15076e83ffc19aa0ad5076a8335c1eee08cd0436831b4479a0a9105f1832c417320d2f047282d124adb0a011e168260252db3cf507284c5b61bfe0fff05df848dc1dad366d820083c24142a0add068984edc325e0ed90d6782f741b3209fd022c83bf419fa0f750640827541baa0e0d0486826cc1766087306d983ecc18e60cf304f98252c08360a0b052582fac12720eb9078a822541c2a0fa504328362412620a93069482fc41fa60d9d1f46823741c4e0b27070d8326c14360dc707ad8d0b414020fff19168b8b41d022c2c9716c3ffc5f9a0c5f076b8569c13ed322d871b82a3c5f993c2d87ff8b0b6751a0f969a16c37fc1ffe0b0f07778347c11ae123705bb4bf36539a0d8f07fb83ffc479a33cd8a48810da479b0a01076e833541daa0e6f04b8831b2539b0fff06c78db3419ae1fb107bb4db361ffe19c1021b4eb3608020add0215824ac1b660d7304d9825ac1f16162f1efa4c33618d23f4c9066c24c4366d3f4d8534836225e9b0fa5075c4dd3615ba09210470837a41eea09d9079a8262c1b160bdd06d983ecc1d860d2b07b9822ac19d60ebd06fa83e041c5a0c8c9126c100412d60f6b06d9835cc131609730b17832041bd209d897c6c100415ba0d21067a823d417aa2a7906d98262c1db209fd07a08fac2531b280d18c6c34845d1a3e8d877683fda5d1b0b5f06c788a343d453a8d86ff83edc246e0a369146c37fc15fe123707fb4d23611ba0f9d10864e23611120b1307138249c164e0f27070d8346c19360e9b051d83b9c1f4e0b6705838232412a626f50532843c2421b0b13046e83374193a240d0a084e83619ba0a9d04644c83619fa0e4c9106c28bc142a0a051406824fa481b107704a94e03659321ace9406c100415ba0ecd0c7b8a7d40856092b06d9835cc12d60f8b1efac64bc1db209d905ee837a434a129f5820085adc2bd921f5869482e2456892ef5853484c626deb0eed091b49bd624a23af5876e83fd421a132f58531837f412c53cf58a9b8280259eb0a150634826c41be138f584f982fcc1b660e7304d9825ac1716376893bac370c5832096295bac3fd412b60ba707338394414c60ae102114e5d61dba0b1307fa85dc242eb162d13f24f9d61bfe0fff0e4083acc1bce0bd705fb83c6c16361490963ac27841ca13475858983fd4677138758678895944e6a3935022a82654127e0dff07ff831745b6a0b7f19ea8375a5b6b25b5064887a8a4b6b31b5165a8cd92536b0e1b05cd4c6d614020ff5066082b0410d20cbb055d8346c19360a4707a387632596b0a0107fa8260412360b1b068d83c6c19760b4707238ed924e6b0dff07ff872041d660b7f05eb828fc18ba0c911f724e4d63c56085d050a83ffc5faa0d950a6482214120a0f0507e282b5c16ae229907ab8a0d455aa2b64941ac2804118208611e7c82e6a5fab0fff1c2a88f541bae043f19eac3244492923d585008a75411820b1307fa8aee43e8529d5849f828541ffe2e551c6a8255c1f8a22d5156ac386c17360c60916ac3ffc56ca32f907ab8f26416ad38d599b28bd541eba0e271faac386c4fc92f5587fa8fd9416260ff5042d8256c140e0e6707288355413c2087907698fb9414c608a304a94b9567cf208dd152a83d7274ab0ea70a664a95616260ff513f28386c140e04271ee88355270ab0889050a83ffc1b520be507f282794492a3495056b83d5c16ae09c5114c8255c7cf20f5d13f28386c17360e67050082c4c7dca0ba104a982b0419a62c150d788258a692b39151c4a4925657ca043e9c4ac2c4c622a0d6f059788a641f1e1e3718728286c16360e1b078d8389c1cce0de70d1e83d72722b0a1504e2833ba622b0b131f728254c4fca0e1b07138399c1eba0cd304b18c3947fc92c1587fa8329c154e0d1b078d82d1c1c8e1d8c9ff2c26bc19de229907a749f9614020ff514f24af961dba0b1307a18230c24a20acd07338386c1a8d29e5850d8111c1a8e24e49f72c28041fea09e706f382f9c1a360f1b064d82d1c163609471272c260417ea0ac104664c3963c6e14410d784fd961c3608bb02238351c76cb319904344ad96117617ee99b2c280411ba1b0b071383304371925658784828541bfe0e8d0766863dc75f214c914e8810ac14560e2b06d983ecc1ce60ff302258342c19160d4b05f98362455d20a69131283b141a2a0bc51be282bfc3d460401044482c4c11fe0cef063783d3c13ca0f210f1b8286c16360a9b1d1c8386c1e360e9b04ad8281c1c4e0e6706f383a9c1ca20d550d7882ea41cca0c6504b183d7412a61cef051782b0c163a0f3d06708a1441b920d81048c4989608020fff06f882fc419620bd106e883204088237c510128ef14086d202587a78ff16144a092506d74df161bfe0eb3057f4ef161e9e1e37050d8246c1636089b054d8386c1a360f1b064d83a6c140e0e67054382f1c14ce0de7056383a9c3c5612510df686bc41cc609630c5b8b6242eaa10de97a2c5d5411ba0f5d06698f342568b0b1306ff83ffc1fea3e4505bf8364c1bae0eb305e6822147c613e459b3c83b1408aa0e5504ca8b1141bfe1ea305e682bfa588b085d157c821fc7f0938459f82823b42839304587d58b74410d53f8594828c2146df21ea3049f83b341e9e0dff049282bfc18de27051f8283444318608dd07ae823b4163a0cbf0ee8838c4790a12b70b274f21613660a7306d9839cc1f560bab0fc74c21663f20cd9177c4fc16707208ed092e86c2a4e0b089104a88256c11b60e1b074d8229c1dce0f670d7889be2520b21f918fc83c24127e0f4f0766824d4124a0a250637833bc1f6227f9095b823d408560e2b06d9839cc1fe60bf31574836224ff30f09050a826cc10e60db30639827cc1416)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfe10797838bc115e0d8906ea83fcc38220b749465c233c082209ce9065c3fdc145e0f09068988e2c42960fb30205822ac1ad613c10f5083b3417aa0a8d07f68793a42970a2b192583cbc165e0dd5076682cd416e9324b850a83fe408020a1506f98332c1d5608f906a083d041be20f1506dc8252c1b660ff3102884f0247170a1516f6831a4156209f30654836cc1615318b8500822241436099b067d83bec118a0e8504c0811043d461e370a9c87c6417820d51043d837841ec20bc9068d82bec148a0ee91a908842c72160897047b8d02c1d9d390b92108a42e145e340b07fb4842e08020add05aa83d5411aa0e9f06cf825341d9a0aab0c8883c3268170877020082854135e0cbf04ef877441ff23ea107d982ecc1ee60c81095b8f7ce14620f8096f9c2fc46be70a310640497ce65ea0edc9cf9c22241dba0ff518398237419ba21d307ce82e7421220a9d074e838a41dce09e705f383c6c1c360d1b064d82c6c1d0e0cc707e382a9c16f60a0705d38399c14ce0d7b0216835541dca0d3915398ebd413460fdd06fe8108c12c52a73876e86b0c167a0e131c39839b41b6a1bec9c39c28041ee209809839c2c4c1c4e0927069382c9c1e4e0e1b068d83c6c19360e9b050d833ec1df608c706e38229c1dce0c5b079d826ec15f60fa7050b831ec16ce0b071059825941aaa0de504a983a7420e520b3979983dc431852f33876e8c4cc167a23331c4683a145a652333874e835944ee92d3385898254c4dea0933050983d1262670edd07fa83f741c2637d30462833141d0a0e951c4683a7457a61af10f8c83f643c6e0f850770824a27fa70b9d059187d3a6fa70edd02018240c1cc52bd385328e23414020981078c836d41cda042d079883b8c148921d385898237419ba0f9d098849b4e5dea0a149d69c31bc084a0cee9969c25441aa20aed08304b34e59ea0d889a69c10041e120a1505ff8362418d20bf105c0828c41e1a0b0d04e18227266a70aed0b9b48d4e1f6a34630746821dc1abe0401078482b741dfe3e9305b4823a4121e088f05808377413b2098b06c582e2c1f160db307d9839cc1ae60ff305e58352c17e6092b14c98362459ea0cb5047a83dd41c1a090d055c4a64e142a0ce107d2822e27d270f09056e8344c7dc63f131389823841bd209d906c583ecc1a960ab9045c8290c194a39029f89c344c19260ebf1c8149c4e08020f0906898cf8c194a0e1f054482624759a2f8d1c0983dd417aa0dd507068243447c63f0306d983b6413660ff304b58320408b21ea09c09c804c1db2192f15714804e13160d8b06d983ecc54f20d4b07618444267c70f7f1c8148f8e19e609f304a5810ac11ea0f7504868375469460eb89f71c3c2415ba0d1305528350c72052ae3820083c24142a0add0689827f41e82224d064082f74314209b305d9821cc14860d4306d983ecc18e609f304a583f2c14160cb5167a8362419c22f4c9f31c10041e120a1505a083d041db20b8b073982fcc5bda24629a31c3bfc50c5246386c4829a41be12863820082b746706232310518262c1b160b8b07c5836cc1f660e7306b9826cc15e60d4b05f9824ac61460ecd14fa833d433da0b6904748375469460cb90686822e269470a15078a82e941f4a25029851c3c3c648520a3820082b741db209d909db864bc1ed20de916e148c8e08020f09050a82b7416aa0f55046a82bbc1f3e0d9f07ba83b3408560a2b0715836cc1f660e7307f982aac11560bf313e18362419c20a6905868272417e127c387848285418d20df10594822a41f192dc382008285415ba0d13192183b34501a337105218390c12860d43044983c4c62860f410640826cc10e60db30639833cc13e6094b0215831ac14160cf506ea8b50c19c220cd0ed04b50e142a0bff112183ae41f4a089c98a1c100411ea042b06d9826cc15560c8107208113264870fdf11064890e08020add0689827f41e820c811126826cc17ba0db305218250c1fbe0f2b07668223267070401078482b741e02088105a883d441b6e0cb704f883b3413e60bf306d9839cc12d60b8b071583b64325e08f504fe82f727107044706a383b9c17ea1a209f81c28541b160b8b07d9839cc15e60d4b05f983ae41e2a0ba51281c24c417e1390382008a634759a2fbd1f9e838041faa09210470837a41eea09d904c58362c17160db307d9839cc1fe608cb05e5834ac1bd60feb07b9822ac14d60ceb05f983e0413a229fd1f468edf253fb0dd1043f83c24142a0add0689837d454fa0d89065a831a413fa08fd057e837c4165208a90794823e42aba0895043283f4c15253b7d910682e7411ba0e2706938386c1e360a1b07ed8363c16be3c2d12b683fdc1ffe0e7119e68382254fb0f09056e8344c17fe0f351ba682f741d860ebd06468272416a6089c97dec1004142a096b06b582dac449a0db307d9831cc08820a2104f98262c12960dcb052583b642f6e0f4106a0824e41eea08f506ea83834121a0eb9078a837c47dba35ed11064fcf610fe343d17c68f8f41f822d3d06c78fa3416be243c969ec3ffc14ee0f77022b828dc19ee3e8d161e4f8f615ba0cf5047a82f5417ba2a7904fe836cc13160ed8961ecf7742c41343d98c688772487b3c2d1dee878841c4e0b27070d8326c14360f5b1b664ef761bfe0fff056b848dc147d3ddd871382c9c1c360c9b050d83d6c338131dd90fa8222243bb36dd11064fb761fee0ded065f4db760802366d04c582e2c1b660e7304d983fcc13960bf30640811047aba3e8d0784828545bda0d89053482fc41fa208ed065f4f57608020f09050a82b746bda0cf11c068b7b41b120cc90534837c417e20cb105a0827441fa20bd107ba8275417aa0bdd04be8b0745f393f9d9c3a8ad125f3b0a01076e82e7411ba0e2704938349c164e0f27070d8346c1e360c9b074d8286c14760dc7045383b9c138e0f9b07ad82d9c160e2e1d188e8c27419aa0ed506364c2761112271d190e8232410c22b44938ec280411120edd06ff83b44176e0fb7055b832b4167a0dbd0a664c476175e) (ReplayFast.packedGroup 6 0xcdc957bc3c24142a0d890694831a41e9e088906ff82ffc1ffe0b97054f831dc086e09ff06bf8363c18fe0b5f057f823fc179a0d5104ad871941c360b9505128249414760cef0637823241d620ef104e8838c43a120a9d065f4e1de1dba0b1307b18af1c117d3fb7843b83dfc6f6f0eff13dbc10041e120889056e837fc17fe0fff05cb828bc153e0c77021b8327c10fe093f04ff835fc1b1e0c7f05af82bfc11fe37c5044283b34179a265706818ff5c1e9e0b0307818d56c17ba096b05b583dac1b660c7306b982dcc13e60a0b04b9870bc19020cef07ea89b4c79b60f810518810c41b1236db065f8eb4c1a520ac304b1823b476753fd7820083c24142a0add066c8f15c19c208e10640826cc176608730539836cc1f660c730739833cc13e60ecb07d583aac14160acb05d58362418d22cf505f8837c41f9a0eb1045482ca4150a0cef05128c49c1cc60a2307268293410ea0d3505068eaec3e5e08bd0496824c469460d84932bc100431ee2c5706408238478af0cd91a2b4b15e441a0f4e9a2bc28bc15ba0d1306ff82ffc1ffe33c7052182b0c13860ec31df383ba41e720b3905cb83bfc153e0c77021b8327c10fe093f04ff835fc1b1e0c7f05af82bfc11fe37c5076682f3475760d35138b8c19c1a060d8318728c7745e61271782008285415ba0d1307ff82894124a0cef063782864190209b305d9821cc31ee0db307d9831cc1efa0d7d04f9810ac11e60ccb075582fac16ea0a93020682b944f86044d05bc8384277cf0c9f11f383b34127d23e782008da9c190209b305d9821cc12e60db307d9831cc1ae60ecb021583bac1b960a0b05f583dac3d462a670512824941e120a15056e8344c1dfe087f049f833bc18de0bdd0549863dc1a6a0ae507f182e941efa0b7505a2837541d620ae306c482f4417092a6786ff82ffc172e0c7706bf8363c16be0aff07598b69a60cf096307338359c1ece0e1b078d83a6c14360c7b046d878dc25d12da786ff83bfc127e09ff057f823fc31ee0bcd1893865ca6d4f0dff05ff83ffc1faa3edb05cb83bfc153e0c77021b821fc13fe0d7f06c7831fc16be0aff047f8df14179a322718938258c1a0630e506c18c774524f291111584c49e1cce0d671f13c386c1e360a1b0453831ec3c6e1e989913c3c24144a09250677831bc5af20431075883e041b121acd05b94bf1e14020edd067482ba41fb12bc78476839b2678f2c7b064f8100415ba0d131fbd8ed1c12860d43044983f7c1d9a2f4704a58352c16960f4b06d983ecc1ce60d7304d983fcc1be60e6b06558d34c19012f47850a826e4162a0ab89da3c10041e120a15056e8344c1bfe0bff07ff82e5c1dfe0a9f063b810dc10fe093f04ff835fc1b1e0c7f05af82bfc11fe37c5076682f34610e0c8104d9821cc31ee0db30639833cc13e6094b02158282c14960beb06c48a14418d20b15070a8219469460df1055c82a4c145a0dd5059483ac41272092305ba825e416fa340a9843c3c24142a0bff07ea8901c1b660b7304a583cac18d60f810546828c408620b1d044e832fc18de0d5304328249411da2851066e8392c711a0e7306948382c1b112407878482224142a0ff30225836241a520c6918fd83ecc1be60df105f883ac4146204311fe2833bc59f60cbe98fdc285417fe0f7306a5822ac14d60f81142882a3414620865044e4b3ee11da34fb9cf98232412761239187dc3c6c16361e369fbdc1004142a0add068983e945cf60db904dc83fe41a86093902258292c1b660c7304f9821cc78f52e7b82008252c1a960db307d9826cc1be63c7b93698320258f70f09050a88aec15120e8905348100415ba0eff07bf824fc1d9a3abb04ee834d443760db304d9832041faa26d309f782dd2437709f3044589b4c17e20bd1048c4eaee08020add1e6d8bcea45770401056e8ccec1dfe0c9f043f83dfc127e3cdb07668bcee190218f7065e87cba767739f30af88399a6677093f0766834d4193e040107848285415ba087f13ed82dd411ea0fd506be8320413660bb30439836cc1f660c7304f983aac14160d890634837c411520b29072649f6e08020f09050a810ac1c560db30739826cc1fe60bf30640836241b021b369f6dc374462f226d29b6dc285417fe096b0a37836cc10ca25c09e6dc10041e120a15056e836041c320bdd04b582dac1b660c7304f98282c4da60bf10634836227ab70a1507e283d3a6ab70401056e8d96c11c20f03064083bfc1efe13509b2dc2854140a23529d2dc100414020a15066c82a0c1cc60a2318c58386c12b60b3b075d83eec14720fd907e083ba41932301b04ef8c86c693609010220888ac13020c95068a8677c1ec2391b0517824fc1b720ecd059a8252c34220e4c9a4dc10041e12321b1f8d8dfac14c224209f8dc10041e120a1507ff839841bc233eb064a83454086e391b07b08394272370f090517826bc10ee0c9f043f824fc1b720a110af78252a64370401056e82d541eaa08d506cf83b342c220b74980dc3ffc14ae35eb07908637a6fd7290b07b08677c3c6e1ea299f5c37846bd6087712f58ebaa6bd73d6b0507497ae1e120fff1d3589cac199e0bcf06ab8373c71d608ce9d75c3c241ffe0d77057b833dc12ee0457077b8e3ae1baa0ecd0508839441b120f6107f9836cc08560f2b05ba836341e193d6b82008285415ba0fff07b4823a414ae0e0f072883fe41ec220a105bc4e9ae1ffe272b0766826bc48d60f610728810da48d704010784828541a260ff905088caac1f660ef306f983a2c19960871052c82de41be209f1055283c541b72094b06d9826cc1fe60c8106c4828c41a7d32ab820083c241a260bb302058352c11560c81055c83f54154a0a8d07f6836224e57040107ff8377c15ae0dd5072883d8442560fb305d983dcc7be60c809095c3c24142a0fff0479837cc12220c690594837c244570401050083c24142a0d01058081104130219df07b08832c1482094114658db2c17de0bdf0597833dc17c20ff906c483fcc1b6609f304a58d0841be136cb878483b340822)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd351906594861d9a18f707668eb2475f20e2b0cf78b7b2a2430e8d05ce9d5041a0659c1066c9160408020a1507ff810dce3825cc107ae87744197e0b1d372097204135e040534109c0841b660ff32410838047cc6161507ba5a086c6824e40a410d3d0408017021876e82c4c1fea098b021583dd41c6a45c1070d82e6c084e09a73ee08334c1b4609bd04ce8564456ea0f1107d05f70615ba25f305318110c15460f3d1d3c826ba8b830ff5051d8e20ab3830fff021b9fc041e9d71c1844483b7416260e27049382c9c1c360d1b064d8286c147608a7077391504142e0f5b04de8298c1146095311999cd02b9830edd0589823b411ba0e2704938f7741c360d1b045383b9c8a820a1704de8298c114609531199885d29e8309b307f9826ac190234ef07e6828c417e23c1f06965cd0611920d29190e58d060802096b170f836cc1682042b07ba5d5061ffe59413f80810da8a830edd1fe982cf2b283458104b18398c8d020ac3045190904dc820f4eaf20c229ceb016e419b2d828ba9c83096b06b583dac1b660fb306b98262c08560fcb04b9866dc196a3478a120c10041e120add07a782c0c1e060a2f05ee825ac16d60f6b06d9831cc1ae609f307958282c165609731a77837d417e24b812ac0832045bda0d8906708917a97030f09058e827241eba0d890713834a41c3611d13ac0c3b9c2999558187ea823841919458187fa8399c16ce0e1b064d8286c1476044706a383b9c164e0bf507ff810dc140230790d1051a061dba0b1304b18398c1f860bc3045182c8c12a63bb9059e572061dba0ff5055182a4414c638f904de83f0c11ba0f5d0fa7823b41c36042715ba82672fe0331273b809bc0661ca2ab10d785dc0660ce0e6305898cb7c173a3e790451878dc1eba0b1b06698783a8603088905c48217413ca3475070d8321c118e0dc7063386fb45311690184b582dac1b660c7304f98282c69de3b6eaf00c2ffc6cfe257f14bf83d3c1e421e3718338c49c1436091b058d82a6c15860e63070d8346c1e360e9b04ad8281c084e0e2705d38396c080e0a870533824ec1bce0ea70a66862dc37da2d8906bf8222416260ff51aff82e245e8935ff844483b7416260d9104648394419920ae102148c17c1452397506aa836741c660cdd07b28268c082a0ead05d682db411da097d07ee8df4c76ff0e451d2d4adfe1ca2337f846088dfe13020fa114da8286a6aff0e6713cf495fe10fe217f14bfc3d3c124a0c6e90bfc3d3c413e3c7f05174d9fe1dba0b1305a18353c10de092518334f1fe1b2e0f7f043b83d3c637e0e21095b826cc10e60db306398222c12960a4b12cf831bc124a30670a9c82b0c1aa20f6114284c6fe142a0bff101f83b14122a09c5091c86cb460ce153918938cb7c19de0d7f05618354412a20e63130c88ba414462d1f08308280411120edd0589823b4453e0b890214828a44a2218df06aa83d7414720ec106e0824cc1b3a0dad07dd8254c1c360dc307a98229c3a9a318a901fc2ffc1afe0c6f0492848e4365a30670a9c8c49c15860d5104a88398c1ec232df156f82db41eda1061065f8f53c75bf0d110c614ab7e45be37b6996fcaac45edd22df82008222408820e0113af88a7c17120429182f83554169a0ef90c6f49d7e4cbe0db307f98112c69de315f06f983ecc19160d4b12cf8a14262bf0df106d8833bc11da22e908304997e142a088b04a58967c1b720ff904d782244741d245f8646839d41119285f94f783fda60bf0a010444828a41302174307ae49e7e14460e629dcfc2854256e09b313fc836cc18d209f307784967e15ba0cbd048c4a67e1cce1c9104448e42431a12e9f876e82c4c12b608db070d83a6c713d229f84448232422ca140d06d48e3ba713f08a7077383d9c25d9209f9833854e424721b2d06a8825441112087905708c7041aa92d1f9068862da6a3f0e3308a84947e1f56086b06d983ecc1fe60df3110f4b87e12d60b6b06d9831cc13e60a0b110fcd3bc1be13c1f86f983ecc10d5341f857688fbc140233510d818afbc1c4e0d27070d83c6c1436123c95f7c237428220cdc91f7c4cdc1436106b070d821741c4e08dc94f7c3a84205931ef8f1b82c6c15360f1b074d89bbe1bce3a549d77c3c2469de0bf106f882f441d620d889a77c3c24619a0a149c77cdae41aa928ef8200826cc1fe63b6f06404bdbe624e0e6304518553276df0f0916f682fc417a20d889eb7cfbdc346e0f4f12a7878ac1ffe0b971e37810da7cdf095104ad83d6c1c360c9b077382c9c3902348c9e37c3acc179a09ff063b83c2411120a15056e8344c5d9e2d2f1797898bc6d9e0985054f824fc1b1e0c7f05af8321463ba12390a9c823241aa209510664837841b120c691f6783ac419ca0dd506a2832a4128a1f0d05e983bf408252f2f87848344c1fda041d050e8323c10be266905ef4b4be1dba0b13049e834f416860a530729810f463ba29271833498be16be0889050a82a7c127e0d8f063f833bc247215390d968c77411920d5104a8810a41bc20d5507b283b94135e0ff912e78f53c3ba125cf856e835d41a6a0bdd07618f6827d9f3d4f065f4bb3e124a36cf847f831bc16be087f056e82a7c127e0d8f063f8c774569e0dd50718835d43e1a0d3507e682f7419c60b2c95a7c32fc7bee0d511ea7c23b4741e33510d784953e142a0dff07ff8340c12ea0a7505cb82a7c18ee0437043f824fc13fe0d8f063f82d7c15fe08ff1be282f346d1e0a250492833bc18de0ba51ac7831a41d620ef107188ba3a6b1f0f09050a8362414d20bd106e483c745d1f2f0f065f4da3e624e153918338398c12a20ac3051183784151a0e4d058e836741eba0e27089c8349a5e1f088904ca823b466a2348d071382c9c1c360c9b077383d6c16ce0d5104a88398c741e18b705c482ea470893a0f8444823b4691a0e27049382c9c1c360d1b064d828ec110e09c707d382d9c11920963054e82f2472ea1beb05564f7de1112095b07ad8386c19360a3b059389bdc11913ef787b08338410fe2af6937bc2a7411da) (ReplayFast.packedGroup 6 0xaf0b9c4c3db411120cbf1f378d2341c4e0b27070d8326c190e08c706e38319c1dce0f5b0c5b835445b123a0f068882ea424ba5488b744c277c441a511104b582dac1ed60db30639835cc13e60a0b04b98d3bc385e0bf126448eb4cd1214c8982009a404d06154898df68437ac9130bc907285122615c22b7ebc44c229c1dce4f08b444c28ec12760d3b070d83c6c1d360e67055383f9c9e13096324188398aae130ff5042d8256c58e97b09a16893b4433816b0991bf828029613110f04445cc261752493107ae58c261dba0b131cba83d4c10fa086704f183c6c19cd6509974f8354412a2299f05708258c1cc641090688965c282130a01044483fd413020a1b048d82c6c15364ed1070d8346c1e360e9b042d8256c1cb60de707538354412a248310c5b8278417120d90a204c3c941d0a0ac4ac04c2c4c17fe0a53072982edc14fe125106b48399c16ce0f67070d8326c1d360a3b05938236c65a56bf1850083b7416260bff07ff83364170672f1069e82d0c1e860bb7021e829fc1bae125106b4836841cce0d6707b38d9fc1c360f1b074d8261414360a3b063d8236c4e82043904a882704f2e172f1844482ffc1ffe437122b883cdc161e0a1f02248235c1ad20da1050083fd415da4a7104c082ad41dea0d8705c383e1c1a360f1b074d8316c16b60d67073d8354412a2096304f0827041f720438a1b8c2ffc1ffe0a8f055f83b5c1ad20da128188da428ae36c710d1b5e5c6a3a20e62acb8c22241fea08c9051d824ec1a760e1b078d83a6c10b6095b073382a9c1fce0d5104b18398c906209e0a538c286c15360e1b074d8261c1cce0ea73a185b1c614020edd07ff9dec419d20ae9071b8395c1ad20da1021c83eec18f60e1b078d828ec16b60d2719695dec61402088907ff962c415020f89072483e5c1ad20da1281882bb4eb6270910773908c41bcd75b1876e82c4c1fea0aed0e369724419ba08dd07ce8454419a60ed304b18399c12ce0d6707b38386c1a360f1b074d8296c18b60f7b0443831ec170e08db04fa8354412a20a3504f0836441cfa0439067c831e2b16308892d98839a412d20a550464828ec12760e1b078d83eec1cce0b1b05538258ca7a27bd0ad98c2c4c1fea713129e88286c16360e1b078d8109c1c4e0e67049d8379c12c6513105768874c19ba4931866982672e26350313d18544c6111209ed1d0682c4c13da0cdd0ead82372ec630401078482f4408621e80bd18c2bb419ba08dd07ce821748b2210912118c386c1e360987073382a9ce86309630b9b8398ac86311810500510c619ba08dd06698d47ad06304310640520c61dba14ed0589540c61c4e0d2705938386c1e360c9b045382e1c16ce096319a98398af7a30edd051c838e46fa60a7d059e54f4614020aa104c050f460802096b05b583dac5c3e0db30639835cc176209f30505825cc89220c80b8e8c31dcc3a151d188618399ac3a30a0104c083c4412a20b9d386853b4614360b1b054d8386c1e360e9b073389bbad5a30e2705938386c19360b672f2050b4612b608db070d83a6c1ece5e40ba68c222411920a01057084b041ca158d187ff93d44086d48d1870d8399ae1a30a01056089f947dca2c15070d8399c29994f51875697c44127e0b9d21c8823741eba08ed058e832fc1baa6e5107a782494144a0c6f0677838c4e2a20db304d5920841f9a0db1128f834b2e2a309f307d58ebbc1a5a0a0b1ec483f32dca30cd9372091144fc22482106d98262c08560f75071a917041c360e672340972047fca09af07228dda475a60e311e4251146142a4f91070d8399c8d025c8104d78e3d41332040513c493a441ee94f91850a83fd4088e0d4722e082fd4c3220e3504d783dd41332040513c450e461c4e0b27070d8326c114e0ee705b39c704299945918444828ec1dce21d304645264611120d2905c48fe72c3230a911adc506466cb6042ebf48c386c14361e36b748c78dc33814e9182008285416820f4106f882a5469de179d076c52a461d8e09c7070d8346c1dce0927384857246173a3e79046e532461dfe0a9f3448552463c6e1b2cb248dbc04b1214491878489b4c59a5589198f78cb7ad1230ead05cb97c42e1230b1304768337411ba0c9d0b3557c461dba0b1307ff821fca242786106819e7844f6e04372508832fcfc22511107a78c49c60ce209f073182f0c1f861e37058d82a6c1e360e9b06f383a9c21d95111856e82c0c1e060bdcbf08c100412d60b6b07b5836cc18e60d7304f98282c12e634ef16f95284608020889056e82c4c11da5ae107a782c0c1e060bdd04b5835ac16d60f6b170f836cc1f660c7306b9827cc1de60a0b04b9870bc69de0c810438833bc17e2043106948e7cc18de08c90632828ec1a760e1b074d8281c1c4e0fe706aa833741bca1a1cbcf0c100408820e01056e83ffc086e093f076682cd4acc208ed3ab082f54d5c20bdd058183d3cb5c379a126305ab8608020f090444835ac16d62e1f348083ecc18e60cb10558836c414820c6f07558282c1b120cef066494d841c4e0b2707938386c19360e9b051d822ec16ce0b0704648398c13ca4301044887662a6c30cdd046e832741b3a1ee107268386c6afd7561878482dd408560e2b06d9839cc1fe60bf31a7782fc45bda28ef06c483b24bc020b030781848baacc30f09065f8774416ea042b0715836cc1ce60ff305f98d3bc17e22ded07e88362298c308ed066e8d23411ba0a9d22d05e1861e12088907ff99284d342043707a7824fcf3420ecd0c7b8a74408560e2b06d9839cc1fe60bf31a7782fc45bda0d89066483f447f3a0cbf0464823b424720cdd046e91686390e1e36bcd0c389c7c4e0d26b4d0c10041e12088907ff810dc1e9e093f0766863dc53a20c810215838ac1b660e7307f982fcc69de0bf106f889b4c14620d89065f834a41d6208ed1a7d833bac9430f09050a82b74127e0ecd0c7b8eb2475f265212050c7f7c08560e2b04958322418d20db30739835cc4fb60ff3054582aac17e60f8b056c870bc1be23769072c822a41652)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b79850a837fc1ffe757924bc83cdc1a3e08d707768749c246e0dc505d75d5e61ffe0eb7076b8da441dda316d07628731a92f31ea306ff83bb4fcf27fa907db5f9e6f37214910f158749c254d767984ad83d6c1c360c9b05939f0a2b4f30a1505ff833c41f8a7c7906bf909e61ad21ea2be3cc2e5c1b2e1a37063f82d7c153e0d8f063b981e2f0f308a705538386c1e360e2706f39c242c0f31ea3087f9cee2ff730f09050a82ecc10e60fb3063983c2c141634ef06c4833941d620ca8b9dccdf14c77153b98a9482322c77372b924dc50ee6114e0aa7070d83c6c1c4e08dd066e83e7410ba1090bcdcc222414365b69058d526e63c56088504ef827fcdd7213372c0496ae2dd730a1b054d8386c1d360e67075384944d5715ab9a55c9aae623826468a55cc2bb466a172b987da83484f97208850f155f2e6131e1e2b06af83bfc1efe0877345c8340c11fe09ff24345a2e6193e087f389c82db413fe0889076e82c4c93227d3905a18330c24a20e6704b38386c1a360a3b07bd82324832209650ff75f4e608020f09050a82b74d73258d1070083f541d9a3af9067a863dc81417139850083b74162674593f2c920e410ba08dd07138249c164e0e1b068d8326c143608c706e38229c1dce0a1707ad826041a220d7104a882b0412da0c6d05b1810b4fad26468a41cd39a413fe0a1532349f7649ea278611d7c83b3418d226a90c7b810ac1c560db3073983fcc17e61c2f05f8810c475a57dd98500822241dba0b1307b6824fc197e0ecd245492a441c4e0927069382c9c1c360d1b078d8326c14360a3b067d83bec118e0dc7045383b9c110e0a1706fd8369c1eb60b6704c08232437d60cc9054e9bd641f3a095311999f56408860cef05fe8100c1ee2307304ca8109488116f59850082224d6b23e6f06a886f641b820bc90d8a5ad6614020889056083304118264890d8a5f56617fe0d5306b288ccc20e604430517825f44be61acf047082b0c1b161c6307d9829ac11397e5985008222424a20e6705b383d9c1c360c9b074d8286c14760b27046d8260419ba08dd0828823041ca20a290b515d166cc320e45047f82804ad32646935cc83db497320cbf24548389c124e0e1b068d8286c118e0dc7045383b9c142e7d6904c05ae66afd258d0a5ccc22241eda0cbf37a48389c124e0e1b068d828ec1e7608c90664949a408020c8104d9821cc1b660c730679827cc13160a0b0d679ee24dcd20a2eab4cc280411120edd05898358c16c60f63051e9b8641eda08bf228c92c6419ba08dd054e82e7411920a3b071d8386c1a36095b07338276c150e0bc7338c9dc641d820dc11c3b5dc6637da08f11c3b59c66140209510a5c8330415823876a58cc22241fea0e2704938386c1a360a3b04438271c11920a9d021a83cb28a33088905c48217411ba0e27070d8371c14da125d075482aa466c96e19abf488a641c7e7a690757598661dba0b133df495fa411fe58d105b183d8c132608ef071f82e7411ba0e27049382c9c1c360d1b064d8286c14760dc707d383d6c16ce0a6d043682dc4d4d274d106a689bd2afd30401076699484351d7be987b6943a413fe0401050082224c8d20cbf0677922a41c4e092705938386c1a360c9b050d828ec11760c8706e38229c18ce0f7b05b39f3a4119239f304c08eb4c08820c8104d9836cc131613b7051782b842f1e167705315f3a611120edd05c48217416e209e50d85822441922170f05fe8b62423320b3ca874c222424a20f3f073382d9c1c360c9b051d82c9c19ba08dd054e85a8ab6d30e1b078d8389c12760de7046e8874c2d457d698500822241dba0b1305c4821741a220d711f378cd9415820e9509478437c12a60bfd064e8b06416796e69b134824c29cd30a0105ce82374d4d2337f1eee5e9a615220b9d3534c23741c4e3f551eee549a6088218c2b134c222413a27631069482324153a09650570824a2c8d30d5f04c78365c1dfe1ea32434c35a4172e0c7737d4581a617e20fd121245fea6142a5da90e035bea6142a341f36d482db4e7520fc5043f821dc1efe0c9f3b945cea61fee1d27091b828541b8a0c6eaed4c3714246d6da9b0d4821dcb35236f506bb837dc1dee7728acd4c28541b8a0ff706378fa343a4d61a9820083c24142a0add07e2992a41a4254493a5482d441ea20db7065b827c41d9a09f305f9836cc1ce6096b0715944442aed74a987bf8327cd15164a984f7822dc1ebe0cdf3b945a2a610fe7728a454c237410ba6f48a854c389c164e0e1b064d82d9cf1116f29850d92344d0517729aa148399c16ce0f67070d8326c1d360a1b051d82c9c11b64229067895124f8520b6d3d1483f04266e692936149652413bd692987848222413be594911069444411920b6b170f8332418e60a0b06c482ac44f6d7a29b2848d07c1402098102208277c1a4227b6a114cfa34f85308dd042e91642d8530889046482b8452d9542984b18398c6dea5fc907fb560a6691a7fc8b414c2c6c15360f1b074d8379c1d4e4f08bfe4d10c416255fc9a02483f04683e5bc8bbe4c222416260ff505c49cc24ae115bc9b3a482db413be088907b69cb2417124dc935688317411b94dc987fa8217411ba0e27049382c9c1c360d1b064d8321c118e0dc704538319c1dce7889062d83d6c316e2d89163a82804111208c1055495222e5930a01044494924197e3df725489bd241c4e0927070d8346c1476088707d38232472ea0a9d0c618230437d60e5105e482ab2de930889066e9c244153a190eb3a4c277cb2925449078494924441a511104b582dac1ed60db30639835cc13e60a0b04b9911241b122ded1fdb565261a5249912888825ac1ad60b6b07b590f445c3e0db307d9831cc1ae609f307798282c12e61c2f043881104d6115249974f9a22490914249820083c2469de0d8905f88b7b46be55449a16893b44e3a144498200833244da6604925845212614020889224482322c0930441064050126ca127b091a0f9de241a4209debbc4dba2416da335139c48277af7130f091a77836241d62) (ReplayFast.packedGroup 5 0xd6905e6946961efe7ea4b0d2c256cfd221c64bf52c37fc17fe6f25072a8255439020ee706f38386c1e36095b07dd82c6c154e6ca532528397c1d66095eb652c37fc17fe0cff0759825fac94b0bff07ff878ac1d66099704db83a3c13ae7f252d3c8393afe4b1e37166084ba2de4b1e2b2792d3be419b20f053d9259c96127630fb0ef45ec9618fe09ff054f98c92964b173b0503846b4a9216325847f82d7c172e0c7706c791494bc4a0fff3902810da8a4b0bff07ff82db41eda0d7f021b832fc877276790d789d212bc4b0b972562827fc11fe0edd31128360c15061a3705af8363c197e7879059e5889617fe0fff2c1282494144a0c7705af835fc1b1e0eff3fc2810dab04b0b5f063b868dcad8a096306c797f141f824c90afe2d9f141c360fbb3de89e1e4197d67c5bc4483bfc127e0a2f344883b34256e042104d982ecc10e60a7304b9836cc1f660c730739835cc13e6090b021583cac1f560f0b06e583aac13d60a0b056582eac1ed63d6eab62c3ffc1ace0f1b063d8bf1c624e0436a562c3ffc145a43f9021b831dc11120bff04ff823fc16be0d7f06c783bfc127e0ecd33228340c61ca1af118ee8c114114e0ca7055383a9c1c360d1b078d83a6c12b60e5b049d82a6c12a20d510464990c41b220f6105708110478ae0a2f095b826cc176608730539836cc1f660c730739810ac1e160dcb04f58282c15960bab1e3759916e60a6509051790c14256e042104d982ecc10e60a7306d983ecc18e60e7304f98242c08560f2b07d583c2c1b960eab04f58282c15960bab1eb75fe161d5a5d05063f90e1412b60f5b070d8326c114e0ee7059386bc4e1220f7f2842832fa870b0f7f04449b2141a0630e50d788c77412a20d5104538329c154e0ea706f083d841c360d1b078d83a6c1c4e0e5b049d82a6cc86208c906c88332414520ae1022083d7478ae0d9d095b9fee419dd6c85b842832fce90b08ed3cdc922a43c6e50a904a88354475be3a0eb842c28b4a10b0dd50784824fc18de0cef0766838c4e60a6509218284adc773e08731e4283ac47561730587e0878dcde5243059bdb82cd4acc15d05844482c4c173a7205068e8352408a6369113988389c164e0e1b064d8286c1db60dc7057383d6c16ce1e370731825441a9a0b2307888244c11e20d6cb902dbc0485a24ed1374850816b00a0e1b050d9a7e41eba0a010444825441aa20a2929dc560161c4e5bf907ae520161402088904ad83eec140e095106a8828e4175209c104648637c0852104106aa56fe61112095b1c9c8564412a20da90de050fe612d60b6b07b5836cc18e60d7304f98282c12e634ef095b981a2d3f30d27059383c6c19360c7b07ad84ba2fdf30f4f2f7cd69e4e9f20ff6a77cd69e41e9d76f9a57c8376c1fb60e1b078d83b9c1a4e21d2a57cc222430f20b09059382f2419360f5b06a85b3e6169a0ef904d15d3e613fe0b9706ff83ffcf6f20e550e4083acc1dce0fe707db8347c177e0bd7070d83a6c7cea13d9069d8736431b5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x155b05bb946941d8a6b64ba72c21fc18ee29ef2bb286bc4de0208a7070d8256c1efe0eff3eb283b14124a0a25075690e1450bd5765bdb283b14934a0ff6bdb2cc49cc9224364b5b2cc49c964a649107bf9f59486cb0ead3cb25f5961a061af106c18c394522220d118ee8b2428acb6bf104ef5e59614020889076e8c19cce4a61a53cd08c49c98c20ac3073196694bf4a209f0d96825441aa2229f210292014c6120ba90214833241b3a0f9d06d6826b4175a0e1b0b96904241ff60c6707b283be413826cf9020a825f41fba3b7eafd2c78dc1e420a1b048d82c6c15366f29070d8346c1e360e9b05038109c174e0e5b020382a1c14ce0de707539df2437da18b716c48d7fab34b58293cdc878da934b) (ReplayFast.packedGroup 2 0x9b707479fc9413ad4fe5a2b283ed4193e0d5f043b8363c1b2e71e52f7c8253c081e044f052782e3c126e69e52af283b146de955e5bcf283bb4edf21286bcf2c52441dda79b8b4f2c3fdc7ab64f24b8f2c3364131e4ae5063b96b948dca0b2507508556cf342369109f251b9616ee09f7142f56b9618fe0a9f229252b9618fe74e5079b8107c1e3e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x42790d1b51856942a1a3706c782d7cfdf14a1585af82e5cd82a1a370f51827fc9fca1e2ab60ac2ffc1ffe0e550e409b2941dce0de7070d83c6c12b60fbb058d82a9c6f8a) (ReplayFast.packedGroup 0 0x1a3706ff87a8c15fe088505e6823fc8c2a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 44] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩, ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 59 0 (by decide))⟩, ⟨(m.pairC 4 1 59 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 59 0 (by decide)), (m.pairC 8 1 59 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 59 0 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 59 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 59 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 26 0 59 0 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 28 0 59 0 (by decide))⟩, ⟨(m.pairC 28 1 59 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩, ⟨(m.pairC 32 1 59 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩, ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 35 0 59 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 41 0 59 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨(m.pairC 55 0 59 0 (by decide)), (m.pairC 56 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 56 1 59 0 (by decide)), extraU0⟩, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 193, 215, 248] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 132 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h132, h193, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b60 b66 b96 b107 b124

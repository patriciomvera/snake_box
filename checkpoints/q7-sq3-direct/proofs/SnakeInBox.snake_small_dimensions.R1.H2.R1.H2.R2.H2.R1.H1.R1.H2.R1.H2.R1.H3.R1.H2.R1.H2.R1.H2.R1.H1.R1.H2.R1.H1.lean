import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059465)))) (.fork (.fork (leaf 88520417976457) (.fork (leaf 114908697043081) (leaf 114909770817673))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 10671579275) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57728185999397)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 129204361732267) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92484965266054652776169490))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787))))) (.fork (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136616439954784637960077444))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665))) (.fork (leaf 57729796874309) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 121510599237829) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653084887) (.fork (leaf 135804250415255) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 69826975031351))) (.fork (leaf 113039213253971785714155574) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4506021) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39998783592))) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 5866057))))) (.fork (.fork (.fork (leaf 48861127243) (.fork (leaf 49666531917) (leaf 50471936591))) (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 52619682389)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6595163) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff03ffdb3d6dd9f458d03ea8bc488e17039603acc0f5807ae43d85d9caed304b3dbc0c5e1d46ff01c381c7777ea1ffed9eb46219767d16345e0c2f09977c1257c886a1ecf0fff6cf5b767d1634058e074fa21a87cb43ffdb3d68c432ecfa2c68b1d2ff3e1ffed9eb6d539767d16340faa02f3038cc1cec0ece07ed169a07c943ffdb3d6dd9f458d177c10e208fff6cf5b767d0b1c7e821ffed9eb6ecfa2c681f545de6470b01d681eac0f63b9870fff6cf5b6a9cbb3e8b1a07d5177690dfc07020719038e8b4d0387e1f545dd3472381d901d9e0ed72d7b5dac87ffb67adbb3e858e07d517724bb8c87e803a836bdadb6c3ea80e705af6bb690faa2ee196bdaeddc3ffdb3d6daa72ecfa2c681f5407e42d340f8f87ffb67adbb3e858e07d516db40e9d76b21ffc0fff6cf5b767d0b1c0738073d36c5472143ffdb3d6dd9f458d01638b6dd6af21ffed9eb46219767d163412c44435075c875f01ed81e9d766ab54e5a680f4912cf47d503eac14848b5f431523ffdb1ec59eb4326174c117fc0bff062f01c701c760e7b073f03b581ec40fdb02d902da80c580c5b07ddb73941f2cdd63074fa12700a045ca00b4121a711a748d3b469f232880ca40ca7032b019400cc00d1a034d0345c0d200cbf25e78adb0578c3f3705ad25d445a74290914868fff6cf5a1930ba7416824bfa81a711a74869e465101948195406500330033e81a0410c62e5003e8913740a426c7b167adb54e5d3c44bb02ee8954c056a0d5a958dc48ba85566e7b02a0d1e0e89b243115aa72abc8ef285212290d1ffed9eb462181930b54e0a4f0280974bc77941f52e9741372b10d745cba365d20074701d401c84074e06ff81c800e845abc6d7b172802151725e1e9e5d12471d01cf8b5ed6dba11dc8906038f17448380429091ffed9eb424e0140ae7a4100514848a4347ffb67ad1886064c2e7d2293c0a0258792e80a208810de0dfe070521372c4156a9c1d7e5cfb437f038c8aed2388a1ccd6dbab9e88e26073301c4ad7b56a9cb9e44f3a1ccc0712b9c959eb462196a9c1a9686a84353035481b660dda037801b601be61011ad815aa7b4cf5ba1075f84b3d18ac8faa2e6ba18d80e345b6e085401d39b92c8976b9290a4247ffb67ad1886064c2d53972fd12ec5cc5455197280b7505b4950a8826b81c4c575e47a7db6d871317309b7963d2ab6dc5c9607215abc8521b72bcb96484dc071316a9cb96c8e5a2cfd8f4aad5396db8b9280e42b5755aa703b92382ae3c42a8cb9405caa03b816ed8773423b914848a4347ffb67ad1886064c026e1726d120d620a14848fff6cf5a1930156f58fe1e9e5b6e2e4a1721cb6383a4eb7808aa3b8ff5c812e4381f5814848fff6cf5a310c0c985c886db935cdd159d561eb6c03e2a14848fff6cf5a1930156e563f1f170aa3043583ff8b54e5c7703bc21dd81c140eef07255a67852123ff81ffed8f62cf5a1930a5f656362dee038dc1cf40f5e07e701fb01f748f2b47e122c78b7c007d042a10290914868ffe07ffb67ad0c9856392e28a26b809b40f066e2ab588281f429091ffed9eb43263f1e85212290d1ffc5aa71f540213810b6086308bdb40f01a968d4e4354235590d4c0d4f06a90355c0d600d760362036cc1b760ddb06bd037081b0e06d806e9170a9136404d8078323c590a24088702272224c2e1ab0ee11dc8a424521a16c118ac8ffe07ffb67ad0c985aa71fe6011d111d488ca04550ff0418de8c832e0203c190a2408870b640113958768893024c0261c1e2cc1334b6221760155e0b921fab81619170486201e7d047645212290d0b60862a47ff03ffdb3d6864c2d538131057e48ca7055b0330c19ee0d420631a144014ac8a2e0248011f912142c3b48522224c112c0f16456532fc00be48f3e42dd028181884702e14848fff6cf5a19329a3c29091ffed9eb432603ea8a68e5bc6056b16f2c215007d6052123ffdb3d68c430326161badbac290db54e0e5a07ad826eacfe423b9b54e0906038d0388d89e367ceb3d6d4bf075f83ff8b76a077843b923b990ee00eef08545b1c87ff16ec8b7501f2a14848fff6cf5a310c0c985ba807a514ab41f265b161f150a4247ffb67ad0c985638442b82b39edc429090b608c5647ff03ffdb1ec59eb432602dfc180c0604031a031a818d6071e073f81fc10fbcdb6e085401d41109c5b7b0779b58d80fc4db8307cbb52fc42a358e214848fff6cf5a1930b54e0ad62ba994c6c7d1c29091ffed9eb462181930b54f5d5ab54e0f8a43995a68ad53967cc0ee48e62ab030ebf2d8a81f600fac0a424521a3ffdb3d6864c2da716d5cb6c284dcb4b35b52452123ffdb3d68c43032616a9c1634563f2b108ee687ffb67adb6a48aa3058d5286acf5b6d3ca97e3e2ab54f69a2b54e0ab72d340290d13756d1214848fff6cf5a193016355b5a14848fff6cf5a310c0c985b1f44bb01404b6748b1ab3e958f603e32fbc814848a4347ffb67ad1886064c2d53961b9161e0b1307c73695d127e26f1153c06ad448ba84d804d903c3d0efcd4b442970282ed1c56a9cb638572f0ee50a4247ffb67ad1886064c058d015aac374290914868fff6cf5a310c0c985aa7073b839fcb6100e4a426e010dab70c2909b3d6850105212290d1ffed8f62cf5a310c0c985aa704dd021a81cc48b1a2a5f958f4adb21cca14848fff424e0293c14a410c643302330d19440ca706658334819fc069c065301a481cce5ae32c7b0fa6ad6f21d39a6bad9d204350f9383ec16ae512ec59d22d5e23afcb3d6daa72d3394ab4b582d5a942b506ad448bad9eb462196a9c279ca30e04270352d0d50abf20353035480efc8db306ed56c1852123ffdb3d6864c042731e3ad5381d08b4c23a4a94f0074a48fa96aa414848fff6cf5a1930b55e52db1dcd0a4247ffb67ad0c985aa72961557b855b95df108028a4242d823ff81ffed8f62cf5a19300a680a6f029c029cc0b800e1b039703ad80f440f7703df03df80f8087c207c301ee1b4f8849c0527941790e9086604661a331919440ca7032b01a700d2406a2043501ed1163452d5299d8f738521a26e814848fff6cf5a310c0c985a7103da22c68a97f5d7214848fff6cf5a310c0c98086a03a421638aa7d5d721e9c0b5f6d30a2dbc0e300e73085459ffad2e81c481ccc10a8b3fd0a4343808390c13756962a5843b9a1d7d67fa1486d8f62cf5b680c0f8c8e1f07c7356a5a55a056a1378860ac54f02a77049f91ab4356a245d42ec168d10a5c0a0b2d1c01df9109c2bf246538330c19b40cdf06a13f5582d822f882c00b136b3970a4247ffb67ad1886064c118704f4c279c884e02180352d0d508d534353035480d540d9b06d9837681ae606d806c915b00a550077e47912afc91436094e0653825f919860cda066f833dc1a840cd24669a6e991944065205170338c19d4526f6821367a011543f581e6d0ad60854167f5aacc388a1f5607b603ea03ebcb3f08ad207a7d56687cd229091ffed42fb3d72151ae6f0a4247ffb63d8b3d68c43032602adc15a55b9e14848fff69a6d9e3823b229090c548a32028c2a118521a3ff8b1ec59d3443781bf80e040e16038b038c81c6c8e3a0713a37fd1c7c8c9fa0ed59ce259f0fff45519449116ad64b2b2488aa32ce50fb282e504b08521a327c1f540ebf05212290d0b608c5647ffb63d8a04c849a049b024dc149e0a522cd99667d16fc0c06060381c781cfea3fa0bcc073a03b301eb01ef607e407ed8a9d9218c8ace03302330d19440ca706658334819fc0ca60349164b29aec23b914868c566ccaa1428142c070c072d03d1c87283a3ab30a59872c7b16630b3008e3303df03edd99a03a6eb1ec0e1703d101ea199a01d1a0e580e76b30158f6044f037f80e5c4d440e690a436c7b165ad0a680e5f03dc21d21a0bc85940284026e80cc08cc36920a3288194e0bca0669032980d24506c1dc70a436c9db65390a1059550521b63d8137452415855a1b990d4c06b62cab96568a3f44cd0b2a50fff458914d4a8b0c10057bc023bab1ec0b0f02ca03dbc0ec007da07ddd81f8521a3ffdb1ec0e96474f83a3c1d06074c04dd1607d218c8b1226c8a19811986d0fa46510329ca4fefd6e94d24a7803a5364c9241030ab45e5037491c14a3a2b1ec524142ca01c501cd43dd40ee9040045afb2a98a0b820d5282d012f97eca25fa14868c566c7b16408b2228c6e03de03f2c1fa60fb6474d21f211fac8b27064f817900a105008456b2ef687d92290d193e58c42c1896420b1ec0e96443507c6ac1993b041d24871003da0398a6684290db1ec075a076503b3c1dae0eda476131a2c1d7487424593d8b587ffa15b8b1648b0f058b81620162c058c07ff163a80f94886a1d3d58beb1d1086a0e610a426942a293c14a458c42c1896381877a3a6a1486d8d42c6e163543e64290d193e58d607cb94ab40e21630a148689bab1a7539d1d050a4342d823159b1948b7e060301c780fe4d7d20ea10fb24521a327c0bc852414284539f953b22b587c9c290d1d248f8e428451218521a1d681d940ecf076b83b698d160eba43a1217900a1010a8a4830a4247ffb62b50c98052aa6970f4e03ea02909b0ce89f7052784b3d0fb00a424521b62691c5e0e72076501ef01f96534c4280957ac3bb561a4b0da0fab2c3c83ec9148485012c47a37f80e5c57771cc74a7807a79621910de06fe070d838c80e08d5791c45588203eb161f51cfd5d6a1c0c070e071d8388d0ad55dbab0f487c22abd0ef2abae5878855bd57fac3a23b89aaf255641ed558706ac4157fc0ad43b9ab0dc5564af950ab7ae730a42476d214080a03530618860ebfa04d047645212290d16be862a47ff03ffdaef0849a049b024dc09380a522c1fa2ff817fe0601038e038ec1cf60e7e076b03d880f840fd207ed83f7d1d3e847e4330232880d10069c0b4103f8d193e086a07cb2915c522e3e8aaf2a0fab075f84b3d0f6c0ebe2bdc8a9d81ccc581b47d5160c2b1ac1d4110d43e5e94cc3d2a1ffe8aa3056783d3c148689ba269ca25d8a3f42ade442b02148b038581f437f0386cb03c38faa3e811da14868c9f993d0e3a203d0401423b223b9148689ba2bf9a208c10de043a043b02418120e071e071fa1c018e44847e558201ac11acc8660433121a981aae0ca2065501b980df00de6065901a100d100d1e06a30341c61561fa008b001c41af6e388e1f540712023b223b914868c56423f2435c0cc08cc3433123288194e0caa065901a100d100d1e06a3032980d240d072bea21428142c0e5a07a383a391ecc8508064fa3e587b715f42b1ac327c0bc93f6a154651692be495edc0e640fa32abd8ee6a55c8290d0b608c566bdfa3018180e07f24779a327e64dd55e41d0c9ab5122ea1760109cf602159c0e66af6d5169af43056a056b01c4808ec847e47c5b45a40e240476423f219810cc48ca20655032c80d080688068f035181a0e0f9a420023ffd166c5390453b02d5d54d8855a2ac18b0cc1584d60015cf0fab023b23ff8af140e36039e01da01efe0e9e423f34bbe93d43afc1ccc0faa07a781f580fb00ebe071301ed81edc0e672bbc95dec94f0557b1dcf52ef038910c683895347873357748521a1c9109b957f60fb00faf075f14d2d18860fabaed50401441181c68ae6c388e0e255d9e1486d5990e0907b60967a42a0abfe0ebf03eb03e690ad40f4fae6f0e8e2b970e9387a395d5c7b5c23b91206073242b5573984bb021acac423e5e11dc8a4242a102c78a078117b46a5a1aa10d4c0d520358036ec1ae60aee4579216801154048444752ff3109b009b203c621e1111260887089d0ebe03db03db81484d72e428083b9d1f5455fe6b6e0399eabcd5b9d0adc084e2b7f15c951546527c269c957f8773d5c2c0e200e622abc829090ee4bea5297795bc41d2484300d5a84f391a9686a8507ba1a981aa405d806d3036cc0db01ae06ab4026c8aad41dfaae0a886b07052fa94a5de56f13f4155664435839297d4a52ef2b78821a8721438bc1ce456f403e4221ac0eecbea5297795bc410d43a6a1546527c2ac4077688f385f0c27468cba4651034881a7e20d7299e05f14bdb43ea8adb256de2b7003b9daaf2d6211cc5086b072555668705357f910d60fff669c071084bb15a711c4d5b56ac41580aad740f8b6b1c0399c1f4c8a42442709ba11364074a49e726ad41a9686a8477fa1a981aa40db306ed01bc00db005b045f1155a917f48a8b05d38bcb8200a23b918ac90294373237391b9e86a606a7835481b760dc206f9844b908a408a6022a039a90a84086a055902abc1c848aef6b1b02cfc0e6c8c6f4585a19182c244bb4ad280e2607c5b58e00e948e670d5aa10e8200a23b914848a4342d835901ac6c52fb2b32a10e810ec0877021e0205c0e288e2a47092ac100a840b1e27e5a7e7c25e68ab34427026c80bdc054e1fe602e0911d484744373222a8119406a62b26a1ac01af60d9306d98113912be0564452f029880ae8276e080288ee42d8359050a843eb042290229808a80736472922c781566854e2b2682e09184e0af246dda1b790d4c0d4f037c03788c52431590dcc8dce46e7a1a981a9e0d5206dd81bc01b840df31fe0d32387353eb084354ec087ffa2b3ea5ec2b3815ac056a2b008e628569d5b9a5b0d585a5534b57a9655634a21e074aab162835d1a448d2746510195819740caba443562a08f3bfed83282329919568ca20653819580d380d420693d2ce991bd5fe823b2290916be862a47ffa194119468ca64655afa94194406520653819580cf40d1e069901a701a360d4206938835c580806244623a2dcd7fe63fe3030b09a1c30752a99374552f4399420a843fc3afaa5fc213aafb43ff8113c0e57073781ce80e78873eaaf30a43431523ff8abd48bfe062f0317c1c760e7e07ed83f7d09b9562a14868ffe2acd15680aba055e0439601eb90f6004dcab9755da4723039780e700e762a5f8732821a157440f6c4a782ae223f680ed407e82a5f8fa3aae40fff850903ac81e8c0f5607ad558987ffa10d0ab88858e095f04cfd1d3754e6ab84886bab5f0400423b21ed8ab74880f047d01c60a97e388a10d756d21ffc076803f303f5ca97e1f421ffc32c02ac595620a0803a7a0e14075807a183d5c1e96d4580f490fff458d03d9c1f1e0e1f03d203e480eb854311f150e06070b81c381c5c0e332a5f8e2387a7d598826e55798967a290d09b807d62ac901f52ac74385c0e5807aa03d85579871301f601ccf562aa01a1d3a1e9f5622a97e1e9a1f555612148485020551d57783db558183152ffd47ffc3ebcaafd4a1613ef55921d7c0fab2a5f955e47cd43e8979402b596067503d43282329919568ca20653819581a3c069c06a10349c56c252420c490be20443973082d822e4c5494fac17fa949ee1484d5614281534baa8da3afc1ffc55522aa3a28481c2c0e57075903d181eac0f5e47b115520a04c3d9a1ffc086f06ff038181c2e070e0717038dd1c7652704621d2d88967a29091ffed533462181404163454e029555539870d81cb81d6c07a203e15431896084b1026783fcf03a303a7ea18c290d1ffed4332a6b153f0a4b652662939150c8a04c0740075123e1c0f880e8207eb15481162409baaa3d538344bb551c83e6349c6a7dd50b87e3439980fa80fff6a8122b3caa208f4e075f01d291f5e07b6a98112cf6942a290d0eb40eca076783b5c1db48eba43a131a2c165405e404dd5241aa6d153a4259ed285475d221a83a143ffaa2dc290da9da875a076503b3c1dae0eda475d21d090ea4c68b05e502ca809b94906a04c52644751210d83bd429090a020ebe2a6e95380a97e8ef247cb210d874fc3d9d1d1e84361dc50edf43d2210d83a355334a9a4875807a1d4bd87ff012800ed0d0260ed9084e2a6303ffd0b5cd4ca16bd0b5f42dc02dcaa5ec1c482cfc8ca2067f54c383482329c0d004b88075f54bd88fa8742838952c283890399aa18c2a8c0e240a426a2e351a0a8d2850105dd03d3aa4dc60ac279c843002160352d1a9c86a846a9a1a981a9e0d52035501ad81aec0d7b0362037dc1af406c006c701b301ae60df306c9040469f8c100114848b5f431523ffda8d88bff03008180818bc0e7b02d902da82d04a46a0bfa81a711a748d3b434f234f9194406520653832a80cac0650065b8199819d406900681032fc954c0b5e4b338155915568b3b029e02059117404221234225ed149609b2423352594737150e1090d5182a32c3acc0ec80ed6a4b10ffe07ef81cf00f5c07e6a4bb54332a19140980f65498aa8b14d2e1d6607ae681307b2862183998a8a48eb303b203b5a9a4c3ff8a89a0fdf03d701f9a9a2c3ebca89287ac03f2533fa53c151110e3c07b003f45342aa2014d2596e484341dd70476447d828480f540edf421a01d1965f6f62a1a3c8ca2032803488954c5212a04c1faaa04c3f8e14848fff43265349852123ffda84a8b0f059181f31a4c48acf0527d2cc85212290d1ffe893f04dd060ac54ee084e09e7210c00858086a06a5a35390d508d53518701f310d4c0d4f06a901aa8159e06b606bb035ec0d880df706bd01b001b1c06cc06ef835cc1b0e0df306c904044a77050412931349e5162c0fbe69f883c6909b053eb44fd149d51e84851297d10a436951a40350a2441e2294fd29ea9e8a1760a7b252a32937b2fa01e348a2e07a1212c8a0ae04be4797a334911840ca20475a232a21dc290d1434051220f103d09a53e293408068f1a84772290d18acac56444b82268a53052a32937b2fa01e34898705170c1991e84899344e102308096404a60475a12f111940cd24651443b85212290d1ffe8a4f0529043195588d2cc43302330d162c0ca2065383ef919a40ca603490ba5c41aa0f2f44bf21448264a88c202533fde85213470c7ffc23b914848a4347ff03ffd12060e7a439b2327ca04cd103424e01420721423b914868ffe29c1a240c09040e77073d23a090e6c8e4a464f8283e881c290d1ffc534f29b8a1d681d940ecf076923b5c0ec48eda634581d490e848bca026e129a40b2549061ffc536103f8038dc1ebc07c007e701fb01fc48fc243bc23a7994d20592281c2c7bd579d4d4494f04d3229ada1d3908683bbe1f648a4365348327ca6a80ef329a90eeaa53d83e9da1f544ae1d3484340eed0a4247ffa12729a5d40987eb43afca50a4b3e188652d8071314d08967c3ff80f94d2e4a5b30a4344dd01f5a99ec3e4da5c94b6a1edd4c9e29f618aa0b20533755b08835e96bc311d0c48d32d46159497c1b76879a43530236c0dc02c2e188e86245ff18302c0f2088c215e552e6456b14b08a641299618de9011085d0bfb8521225d80a020ebf073381f601f540a424427045ed225c0d4b4354235590d4c0d5206ab81bc01be60dd2298122948218c86604661a3288194e0cd2034e01a49eee43d3c58ac1011081e8af380e94beafa4a33fe148f3a1941194c8cab46510329c0cac069c06a10349c41af4b860c548cc346632329c0cac52655640349190d4453e6a5b68f8b47ffa2b3ca5bf4b06188ebfe30c490a4247ffa1270658f2f3ea5841d2aa5841d3aa5843a7aa584fa0210d414f30ee506604661a3288194e069c03490ad84188ebff30c490a426943d0228661a3319194e065603490b201a4ca86a27fe752aaa57f0fff4567d2bb87ffb10f1159e084e295b843187dc6941c56c30b5f43302330d19440ca7067f032980d24144515b0b2fc8521a3ff813741f2a1ffe8b1a88790a43446104c9514ae52847fbd08ee4521a3159a0b2299ea4c016c211dc8a43462b2b159a526889705150145018de8484446b90a484772290d18ac8a67451f0147818dec1e94242217c060d6d02a230d0a52a2d552621f3550261f6505b063578257d09c00b9a13af0cd2065301a4a82d42eea937444b9f1cc10d03bc43ffd1e148f02058d525685212140409fc3cbea04c3f7a15ad49b2a04c38fe47cc290e7d4a4aa69827084e042f045e122385041162b0f0aa81307f28349524887ff149503e543ffd2a4149660ba825ce16bed2530c555258281123ff8a48638daa4ac3e2e0e040722a045071207335022a81307cc8619030bdff7c3bfd1e24abf246538330c19ee068e034803509f47434ec41ae311e16be86921f4aac80a8130e3e9fec0c47852123ffd188651d628f094880a46e870206ffa1272813429091ffe8ebf281321270149e0a52074d81c001c840e9f074783a0c0e8c074c03a401c8092dc10c64749345a495663a1a23cefcea11c4086a0200a2909a41e856e290a22088a04c8a4f0529147ea55b43afc0802d21044132dca87b73023852123ffd1d7e5026449b024dc149e0a5228aaa11d9a3f451f9444f01bf81c8c072c072f01ce01cec0e7e28fa0e62a8b9071087c5a39980e240f4e075f51f3a8b4847ea8f7947c10f8547920f6d479a1ffe87be07dbb45e9421c066047cfa3288159f2b56a2d207d4218d230e09e7243a45fdc3afca3a8886a28ed1456d15ec5103a25751d8457b50faa8ab0b72a8b0c2b38a383471a14848fff681321268126c0937024e0293c14a40e4224b70c7c89b22d0ec1d2d0a4247ffa3afca04c849c0e95514e056b029091ffe8ebf2813214a8149e0a5228aab46a5113c06fe072301cb01cbc0738073b01cd91cc490c645890330da29eab6ea2c20f8b68b901c48a33c8534039703ad80f7c07c228b4d05e85afa18a91ffed18b45ff8180418bc0c5f073d843190ad420d1033023e891f768ca2059b029d80d102b8a0f6c0e66023b218a91ffed17728bd03d38218c8b2e059783b1816ae8d1e50daa32880ca12a9a0c548630063110c68661a329c194c0ebe25532ab98437837f81c0c0e170387038b81c660e3b08632198119868ca206538334819fc0ca60349512487ffb4558a2b6ccd0471522c4838843ffd886a8fff458902c587d9d454c7ffc47cc23e945461ee68b120f690ee747b74ec38bb14aa68200a16c11ffe8af6287d1440ca25684a004a581c081c0e0722075983adc0ec80ece076b03b0910d40eba458b047d5a26051336553333215574329a999e8a4245292ad28521213f813f4075663eb8eaf852123ffda04c849c052782948a2461d2aa20a3ffe0b240e260200a16c162aa85340537814e01c36072e075b01ef80f8407b8682f2198119868ca206538334819fc0ca60349047e9a21085e4056b502387ffa1ed1162c4aa62638a1e08200a29091ffe841204131409909380e4242c943f18200a29091ffe8b1f075f9409909340936049b81270149e0a5228762209a53e4100508ec8a43685d2208c10de0dfe07030385c0e1c0e2e0719838ec0e00847e43302330d19440ca70669032980d244ab6686407e80109c0710581f0a78c41aa0e124383225f91184051202533ded82f20c2ad0e2086e6437434170a0b406a6035501c191c248d9306f50364a807d42bca16491fa09e723559222e8d5706e930ab83a403a1917952ace08ecd07b074d83a7c1d1e0e8303a301d300e90072006ff9355c08fc86604661a3288194e0cd2065301a48a130316542f24a228521b417041aa505a255303a1d1d1484be44bf214480c2404a6283fac2ad0dcc86e8435301aa81b2606d006f50364813ac8a67584684e09a230d4540e8884b21d1750606830941d8a0ea872e99a10e1b99a1505f43302330d19440ca70669032980d244cd04200a16c114de0a73075b01ef80f84505a282e01e41a0403bee0a693342888b3342613287a207bb90c6865312a994f1d2a9974bc28f80a3d411a08ec88ee4521218a918acb0875896a3349143c050e0651019801a7e047e4631a2478190604844637a11081684af22a052290aa022290a1ffc4a7a0f9511e794f14bcf94f50a434431824f81276faaa0b6093d046a5a1aa11aac86a606a90355c1bd40df306e90429d17840bc717051fb10b614d8b050d82538aa0c290d193e0f6ea0210b2a94e932c725534cd58521a18480a2408c20579236ed0dbc8dbf43530353c1aae0d8f06d1037ac1b2cc1f213653f320fad4032148685127f674a7a1f274da64551817901f55401e887c3c9e148685b0462b33f6117fc0c060603838e80e3c073e073f81da80f600f8303f403f689fb24fda03a8275340c4c8c4e459102c9813ee0a0f0505014180fc487de4779a1e811e5c88d2045913f8511ce9fff23cf403508af0ffed16440b2603f133efc3ef42caa21342c3dffdd3aec1ccc071203ea03d381d7c084e2760a3ffd11c44fc242c50fa782624a638200a23b91486843a043b8388d0e0c8e1244db1f9fa7b8a3ebc1f573ea61484850009d688274412cbd9c465d232ed0cbc8ca203290329c0cb0065a0330034881a7e0cc70333034481a8e0d0b9f1d07b6052133e950a012996275a353a07d3a8274412cbd9c465d232ed0cbc8ca203290329c0cb0065a0330034881a7e0cc70333034481a8e0d0b2532a3ff80ad08400423b2290916be862a47ffa2cd8903a4f2a566ea2d2c1694047e4631a288863d60c1718f602dcd102c89570234025ac0a981797442321360447c3e9d1f5e0fab073393b5810d60a4267b2a27dc0a000e0a0e0f87748773a42a00f6c3205056b03ffd9e588b4b05a5038980800847645212290d16be862a47ff03ffd1f4c8b262212228280a0c0f3744690c7d519748cbb432f2c75519440652065382d4c0f248650032c019680cc00d22069f8331c1a8e0d0b2075a11f918c68568426c0115859f0c1df044783058102c8b73425a4438a79081ed81ffeb20505ad234790d208ca20653819400cc0ff821486cf0f446913c509e3087144709a2c9814153bae1486c82722122282879bc290d0e1c0f6f4799a2828e0fc100116be8474465d2197919440ca70330033ec0d0c0d13069f81a4022bc3264677ea29ac14dc15fa14868b5f431523ffd15ae0afe42bf22e8c15264ee7438a22c989dd68a0a028313b651c268b3a97d30a42505881c191365239a904e442442002290914868fff428301e4981d68a47276ca2cec1534842054d34ebe6738a1509fefc29091486870c07a303d4913740ad605930c08d272409f70507876280ee0ceb8426c026c81e16902e1df50a43426e31498435074a83800390a507c39a80e283e391f370af6059103d3e758c290914868a0a028303cc91e3cce2d82a90a4366d8225d813740ebe03db0290d9b6e89f70531014b814140508028303998109c0f4e270e93a6d1c5c0738272307cea73222b389d2a886f037f0f8e4711539c588883e7c272b038989c941fb4452133a2d0add38ea148485b05f1ca39491cd4b53a20742136013640e4f43932c00517c42ed10b4a2221c089c86f04269026880d4c40984b2e83758155c0a8620b90fff47d103e7c0e640e230749a3c8d9cce40ed42d52d9c8521226c89b743bfa1ffece452724939681f440f9f0749a3e6d1e46858c7a490ad222220f9f09ca88e3b073f3e39a727a38cc0e008e125e9207148fda339287d608e525e920e6a873b3e39843781bf81c448ad27c73056e2715938541c4c4e112719338f40e65288a14848ad21f3e015089b70c03508af103a113644a22604c0726872103a4d9b268ad2222240448292014998e7c38ec1cfc0fa24569083f0888805422090101102e641317498f04b19285536a6156e4e18471d839f8944537529c1a4e102709ce0b843781bfa511438981ccf288a1ced288a1c5c0738251107da82b701f500e24079247d32290916be8ffe07ffa2cd89bd48e33073b02d8c0b680e9b479da16302fb008b20475232e9197c8ca20655019401a561ecb45dd8294c7850b60649c982b38304c45ee1ffecdc743a521630116413ad1a9d023a916b48cba465da32880ca4068606638344822de05724571a305c1576409b28f90b5f431523ffd17fe0601074fa1e591f768b3602c6022c811d4a44c0ae54dc566db0700856b029091ffecdb942920149814a6201142c60f7a89b26ac5622f74dab0e950e5294470e269b670fff438a2f79e6d94399e21244eb4166d36aa94c82dfe0521a3b9d141f109280921e4a6a742d7a15a4054202f73df684772290d1ffecc9c26a1a2c3c21504d4d26cb2240c09040e62458902c6c1c84850887e30a4366c0214209f6c290999ac3a1e1ffecd8e18f38e9287ffa2c4816363a5e1484862a450d92fbd129c4bf00273228c813060c63463921a18477231591ffecd764285028580e180f4a458d88fa0747416c118ac8fff66b523018180e071e07cba313d16360dea4c15075087ffb357d1c5e07c847db22c4816360fbf474d2c4ac5d664f3a9ab0886f070b838cc1c7607104427312aa6a80f8b837c237cd0d4c0d5206f50373c615704da1ffe8b12058db09587ffa22781bfc0e57073781cf80e608734458d933403905348c109c0f8b473303ebc0e2410a807d503d3c9a6c8fff456702b3d5e3d29e894d23dd22698b2ad03b8534a41de60e0a072501dd11d0c85941895ae0c85e5129ec95724ab607d32ca483a54290d16be862a47ffa25d89a1a85b6031801c601c660e73073b03d681f940fda07c923edd13744cd0074db2be110af30ea08ecccf8447d828480e140e17072b01cb00f540f5f03d801e910f50ccfe6668302a8521a3ffd13744cd003a3330e9ec5c3ea80800cce2420501c041c0c0e43072303ac81d8c0ed303b501d710ec0cce8666830258521a3ffd13744cd00741b30e9a9bd32b81e9e4cbf07c5a21381ccc0e26266983ebc0e244a7a266a074a84d94a63a6660a42a6680fa685ff038e894f4a40e6256848e1484a15143ea0b33d42a80a53106abee3a55321941194c8ca206538347819860d421090ad53844f01bf81cbc0738073f039891cd4884e05212290d94f40e4242840165087e2ca964529bdc1856703d3c21500fff4713132951cc48acf04273fbf87c5a290d1ffe8acf25b08a40c13740f9a548bcb5883ec4c978521a2f28141e2b65189d4bf242ec02f28177c30ab43732373d1ba486a606a90355c0d6006f006b9835581e9c0b5f431523ffd98b685b805b902ffc0c02062e062f01c701c760e7b073f03d881fa40f96477922c58109c0fff6637a2b38159ead6298d80a4344dd4c69853b0915d2154155a14848fa249e703a7d0a004c5f4529826c82c36347c1e0f0a4260ae214900a4ca9221f540400423b23ffd98768812040982278113e08a3047b837f81cae0e73039821c91162c4ac70731a42a0109c4c4445673fbf8521257d4279c072052aba26c809b00e4b660f8e4e83894c38856702b3dfdfc3eac14848fff6601a26b814a64c20471701ce01eac0f8f4775a2c58136404d80afa92e591e048f13456702b3c983e13ce1813cb57a60c8f8b85f1015a8110e0bfa4227217d959843ffd162c07b60773a21381d7c0fff66030854456b04aa525c30f6011a44869246510329c1a3c0cc347370fff4567829da5d143b9d1ffecb6603ea03e2d215007b6075f021380800accf10a892d5c954a4b861ee092a59ee8c290d13752fb623d4290a148484fe53c14b6f458783ea897aa3e2e1866318e11dc8a43462b2352d0d5086a606a901b100da00d7306c3837cc14ce851c051d028ec130e04845e1c0c6f87ffb2f45159c0acf96c10f4f0733cbce9a198400871312e240e240fab25cb01ed81ccc4bae25dfa3b4c1d468ebb65e0129e925e4917d812d2e809754cbb965532215c976f2a9694f44bb547a5a917c3a3429094a8ca15104d90d1341dfca10e1d0f0a76075f12e80974c0edf255292a9c94f52e669746caa647a74aa587a712e1842a8835a16be862a45ff8180418be4b41259c8e9f876f83a1994d32a1e1cdc0ec603dd03f3c42428eeb468f21a4119440ca70328034880d012db208692e0a0800cb8416bf0cfe494510d78535029ac553d2dc896fe084e96eb0b5f4315216e016e40bff03008317c0e380e7b25958e9f83a5239980e24f6ba1c560e6e07e7cb6e83ea4b6a83a62cb41edcc8460954cf6021ffecb55456712d95162c3e2e1f168fff456783eaa5b04215d5ac52d6d1e9e0e260733891747cd52d6112ec0f4f578f302b15ac01dc1fdfc2d7d0c548fff658a216e016e40bff03008317c0e380e3b073d839f81ec40fd207cb22c5896720e9f58a483bc9967625cd65532194148bf2c9214848a5348ef0a42447112cac1de4b02e02800998d275a0a5304d9060b82c360f075a3e0fa2820032c8508540428040b2c0cc0ca08fa2465101a2122bc290960660fa2522ba91a90d108d124294032880ca406500330032ec9d1c100108ec8fff6560223880b184adf257812b8510240813044f0227c114608f6072b839cc0e60cac70731b2b8c14848724442b8955d13640e4b42b53f2e85afa18a916dc0c6207ad03e491ddc8857791704004200a23b90820086f0483037f81c0c0e170387038cc0e20cad680754ae1444f4ad1842701c4a569410010e2c0e6f076381ea81eec0fca03e42f6ed954ad0ce166c0a76034212b39edc8f8b8200211d9113e08a3047b0395c1ce6073065638c0cc731c3ffd166c0a7612d6a2b8d22bc90bb0d110e660521b2af10a101d2a95508976255c247cc721447ec956a91f40e014ab3421a0e8e8a20a352d0d508d564353035481aae06f006f5037cc1ba4455a109d2a8e1dceac0508010ca650a93d8787ffb2a61162c31f247a5039880e2007c807c901e901c3f1e8e1f5407b695293d9754a8bda7838903d3895168e33073b03d681f248e9b522fb8ae873381d291f168ebe071303d3c95063dc31f4f0e2605212917c1dce8f9a521fa294d818d0fc4721410d03a843ffd1636f6fe14868ffe04dd026dc3bc4315915668daa436b236b90d4c0d52035501be01bc60dee3ef50a4342840283c743421a8747421ac773c21ac725425d890340f4f252ea4b3d81d2290e1f648a436501227dc0a0c0a0a2503929509463286608ec8a4243153049c7efc29e35fada3a2d194e0a1b04a70488819860cda066f833dc1a8442f444c18295913148a32028c0318d08fc8c720485813990ce88cea4651019480ca00d220669ae97852123ff815464a0e074f21d081c84070003a401d400e9c3f5b4745a179250ac3c990b608ad60ec504e488008bea802ff22fed17b707021ffc07ca4791326f87494286c129c3e4224919083815ac3eb01d270ffe250592820795c290914364923837d49be0f250ffe07e723a691e4ec127937d0faa0733920cc91cc92cf4521216c118ac8fff64f3926e917a40bd303a721400824e058c24df104410fb88f2a42f20ffe10dec8d5206f182b585fb4100511dc8a4242d8231591ffe8b7e05bf83018180e0604038f01d41189e85002093816300b1449be06f5237ad1f2e87de43f123cb90d4c0d4f02f20352c0d7006e0036f1270108c408c30413a1211153c046e16170af245452d3e85212270814364923824b48f524ae126bd14868fff458d82c581624070003a4026e983ac3e2d14868c5647ffb25b90b18058a24cfa1ee11ee689ba056b042340bfcc028463f40128200a23b9148685b064b7af7888848843a043b0205c081c04800481113c41c548ad618bba5a3c38682d2142ff2bab45dec0dea46f5a11391c2486a606a78296814bc061206c781b801b940dde099b81af80d9406de0372125cc09c01def13ad05b047ffa2d48187d25b27bcf10920e0007488849496305c12effc17560bea1ef6a2acd0b500aeb160f05b042dd01510238c12104aa7a1608559c100514848a4342d823ffd128e04a404a50252c16f4074242801049c0b18058a04dd03ae91d848762456b0423417f685fe6491214900a4c115e4dd3034fd0d408d4246a1a32880ca40ca70655032e80cdc0cee067301a48377e8cdb249181d59915884de1ffc222a888920dea4239248041d5e86a604650365c4f9c253a11952458923e41250ead0a4343090ffe11bd68d4f036501bb813ac8a2717cd0a4245afa315981a60bdf03ab218487ff08dea46f5a1a981a9e0d97037c01b2818de89d64645819200bec0a1a027c03aa91d5e84b2051786e983794b39942540253c2f5685ce630b0a424521a179063e409ba247621d091d748500824f0f8b47ffa2c6c1624070003a4309587ff1235c1d3c8742038001d200ea0074e246ca17901d24accf148c0e93a4191109168f429090a0041272447a14900a4c115e56ce0d4e8640a1ba60924034fd0d408d4246a1a32880ca40ca70655032e80cdc29df4677033980d240cdb0475211d10bb004de045502328889248962451122b01f168ffe2453038dc0f801c1f1f75040142d82251c1296075656810ec2856b121188886c4f15be50a4342d823159180c0c0706050b4c10f408628452b837a9259a27ca0b608c5647ff02f4c0fd8c110456b2d2a82d8231591ffc412307131220116f605be05e902f4c0fd8c11042f202b5827242fda259e85b0462b321d916fc0b7f06030301c1f2e9d4d189f040145212290d0b608c565f7c83e2d0bc8484524230b7c9128e04a404a50252c0eac8ec25681226e80c243ff84455037a91bd686f6447521a981a9e0d52032f2365c0df006ca06f18329c13ac8bfb467b8286814ae0a27052b300ac18de8eaa4645828bc09f03abe5a8e1ee2904c05e4242001d580f20b7ca907c0ebf5be504014521a16c114de053807b9a2acd1374401246d72184169fc2c3e418429090a001d2a1484874a42801049c1f168b222413ad4e8904c3e9e164c3e9a1ffc20ce104e8f671412c865e46538342c0ad08fff459b0fc145ad410050b608ffe04711108c8d4047d244a38129012960e07072381d681d940ecf076923b5c10340756476d31a2c8dc20eba63fd22c3c0b280592166783b090ec4875e42b546ba852131ab10a5009fa0757b1f790bb00a43635a024fc1374076249008236c13e68d9743530359c0d6c0d930368037a811d6c70f0627a22f813a62a8b54550fff63eb91f4c0ec48ec242c411ad5ee04290d887a8a57029620cb84612d028521a16c118ac8ffe07d931e9916fc0c060603831a818d6071e073f81fc11e5c8c9f23dfa2ca80bc910a61f2ec7b7166783e8d0ad42a9e1481b1ae5fce429091ffe8b0f058b02c488d588c4f43ef21f8913f40dea46f7a23080f4086a606ab8236d05c44b3d14868c9f8f430b0f210fb1e5a39f22b3815ac08ee462b23ffd8e92478a23bc21428142e070c072d03c791e94a17d458b11d2c1ea49192446101848178716ba11dc8c5647ffa166016640fcb0793a1f2142fa8b16058783ed911840612221f215e16156928f1b7708ee45212290d0b608c5647ffb1d2c8eb0871a073b82dd818cc0f2a47c9a85f58d588b160589024fc0ad409fa03ee21f810f3c88c203090236c187c2a770627b175d11fcc28a8e94c6da42fd02f0c615686e6435301ad81af60d93238d9087c0e20c7a2161e217d88790a4347ffa38781cbe0f4703de01e410f68a17d458782c5a383c23b914868c56639aa1428142c070c072d03d1e1ca4a9d80b60c6f342f202ef81786470a05c121b991ba486a606ab81ac00d6c0d7b06c9835588e3613ce4200a23b91486843a043b113c4127e113a080288ee4521a1148114c08a702060394912be093f02762312c475c23080c2408eb4627a27b82764397c0f20c7010f690b1203dc314851ee68a5e02993fbd85212290d1ffe893f2290a15b8162c46be56678aa780b243dc12356229291ecc290914868fff636191b891cbe0790449f9148510d407b4635622c580a500a4a16678aa791ecd1b81154710f21ffec6b8636d23c9d887c44870f910401447723ffd8d8e8b16058910fc48d98843a043b021dc102e040e2278c4b2906883c991f66939a181e13ce8521a39880e2009ba63d10b0f0595016500b2446b843da21ee11ee6accf154f0f705ee0510f1490aaccf553d2ccf8d610fff45890b33c7b4e8ace553d08db0475a60a835b4fdf853c68ca706618336819be0cf7034601a380d200d420352469f89028a43a343b1a2c259e8a4347ffa327c0f880fd6071f83cbd1ecc0fde074101fc88b64465447df22c4811843f8e1f8d0a4347ff03b49193e3b6a08028a4342d823ff81ffec5af6325a251c12960e07072381d681d940ecf076923b5c0eac8eda449f919c1162c2ccf16a9c5b48477231591ffe8ec243090230809d88d934365236590d4c0d4f06ab81ae00df00d6e06f5836fc11d68c4f632a22c480ec48b06030e0235c0af092a818df0a4247ffab33c8b782d53052b2a948143e05102dc508ee4521a31591ffc463a2313a1428142c0f4707ad83d791ec60f665855a26e8127e18290dcd08ee462b23ff80b300b3203de03f2c1f9c8fd307eb23c9d8b6430ab47db21b990c2408c20353036ec2bc410051ffc0fff630e220981cee0e7a474130fc5162441577b2f0ffe230a03cbd1c240f2b479501e401e5cc4ae1edc05b0462b23ff88c008c0606038302816ee07f043f92313d8b640deb43ef2353c118406be0365010c153e4100511dc8a4347ff117b908740876038d038dd1c7ec4f11855a24fc0dcc86a6035801139843eb54e148685b0462b23ff81ffec5c143f622dd818cc0fde553b316c8127e056a16a9a1f71162408c2030901f8154ee45d7451345ae8200a3ffd16a445c0435b235b91ade86a606a78355c1b1e0da7036f01b901bde0b470627a15e9187c0548427001078276516cc967c23ad08580430046bac3b9667916e5159ca94a08ec862a47ffac99087c216ba54a48e6a62563eca1ffe8b1620aba39aa2d58fb2821804f3925e46c0214868ffe22469167c1e568f2a072903c9c0eac07900797026ea29143ff81ffec597476501ef01f9cc43e2243c391823b22909148685b04315231591ffc0fff62ac228b814ae052c052d029598a5a0a1f0288011f918c685a622bda2df816fe0c0a03f830e4523240b160fbd040142d823ff81ffec55e22b82252c1c0e0ed248c91158876143ff88ada0e3789d90401447723ffd8aca8823021d021d810ef12de1ffec5226290a2c58599e3ef9152905ae8200a23b90824082602290229a2a74100511dc90f122a6a1048104c04520453039dc1cfe443311d704764477229090b608c5647ff03ffd89f444e8448102478889e047e450f829598a5a452745bf02dfc180c07f061c8a4f1916240b1606f7a1f890fbc8d57046b823081ade23ae0b608c5647ff03ffd16f605be899b0ffe228a913b18a344521189543918200a16c114de0a73040d816f053fa1ee21ffe8b1602ce0b33c81282d7a08028a4242d8218a91ffc0fff42520252812960ed2623603abd61840a3204c183aa918c6c02b4ddc816780d4c075e4378037a80ad40c535ffd05fe8521a3ff889d644f1227a0f74e2774290d1ffc09ba0fd90a4347ff026e871bc3ff8215007c086fb0a4347ff026e83f8423b9148685b0462b31371180c071e09e3237a962b886a605132af18200a16c189a6894704a58381c1d9e081e2227c48682d8231591ffc0fff626322dec17a40bd303f630e4517ee8b1622160de38200a23b914868ffe07ffb127c14ce8a270513112c11046043a043b021dc1c6e8817020710e4516240b1607152c3d038a4100511dc8484435c235cd0d7486a606a90355c1bd40dcf06fb0314d3eea89cf04e90207e24343ff81ffe86d046d1a1a981aa406f8037b04ae07ff04437470f01f011ee687b842c40f701599f02521ffc0fff43ad03d1c1ebc91f987270b161f6d0a43462b311c10d708d72435d21a981a9e0d57035b01b401bd40d6b06fb0299d18a48c53495c031bd13a60c3a023808eb84772290d09088a2688c50a43446b1118d1b2e86a6035b01b401bd4444b11d708d613df08ee462b21211117c04ea46c9a1b290d4c0d4f06b501be01adc0deb095c023ad18a48c53423821840916c290d144e061018ae13c68533a274c629c833c386217ab44c1a0a6843507b4856920f7852123ffd192c052402933dde84612d50861f433e84350f8b8671819d809bc278a0a98211a0dcc06f83eeb07c642c40f8e835b235bd0d4c0d57037301be01bde7dd61aa407dc437b3ff882d823159180c13c65ef20dea856b2df285212270809fc0a1b04a710f2d0bb01bbf44bf2329c19a48cd3466ba6e9919b40cdf034601a380d200d420651019480cac05240328034881a660d030967a3ffd87b0c2f4475f90fa9159c0acf153b0a9851f540f4f058782c481f648a4342840327c177c0e2607b710fad080288ee4521a1148114c0e7f854928ef1f350476431523ffd87c08b12058b10f7054180b5b4322268387ffab33c7b002a0c16bd42b702f602f5c183448f287aa8eda42f20ebaa1e703e5c1f2607b4073101f310e20c4ae0bc807c4071fc1da8521a3ff887448e2f073903b280f780fcb07e723f4c1fac8c9f028410ef010d41f2214848a4347ffa2a8c7efc29e346538336819be0cf706a1026e814acc391458782c48162c0fbf5eeb215a81f3cc2b7079d230f8279c9d8218a508ee4521a31591ffc43904285028580e180e5a03ad03d1c1ebc8f66464f826e91f443d49162c41574cc70a4347ff10dd40fe00e37073d03b480f8007ec07f1214208706086a0f953f7e14f1a329c0d20437d49e9aaf387ff03ffd42460fba458b060b87b908ace53cb0a4342d82315986ce8b7b02df02f4817a6071a073b83f79193e09ba11870bf78200a290d0b60c32b215da252c1c0e0e47076b83b69193e050821ac821a875d4290914868fff5fbf0a78d194e0cc3066d0337c19ee069006a1026e885e88a5642f5028b8867abef942b502c3c1624075e43b130adc1d5e9201209230fd87ffa17f91bc486f246a781aa80d9c06d22197a2c3c16240b1603b12423476143ffd599e2a20156f05ae8200a2909148685b04537814e014e40a7307c3016f00f888c9f028410b5085debf7e14f1a329c19b40cdf067b826e8127e0a56451710bd10bd405fe46f12378d0de48d4f06a901aa80d9c06da036f01b900de806f603690299d85f68b0f02ca0b33c528a0ac71ed70c564629a18f80a2c8c2a445f849c8577c86852062898344cd0b9954ce4290d18acbe42211901ed116540ab346d521b591b5c86a606a901aa80df00de306f70314d85b00f0e44d9817f917f68c7a25551222212b01e6982681ee2159c42d1056b07b4852123ffd7efc29e350bea2c48194e0b0f07b9a336819be0cf706a1015a814ac8f6b615b81e6911b60c3e062924e18585d0a49159c429521598fb28521218a924440a328403040144772290d193e05082150a1148114c42a9056b0e628521a3ffd42fa8b12058781cd9127e3fad11d70a43614e285f5161e09ba843f0a43611902b580e203ef04587826e98b0c290d0b60c28e18ad0a4342d823159850e8c06060381c781cfe07f2464f892292464100511dc8a43613b211481d048c9f0284109f410d4398a15463f7e20c0a3ffd161e0b1616ac8e6a8200a23b914848a43612c210e810ec0480071fa327c0a1042595fbf0a78d194e0cf7052b228b8148689ba049f811391ac48d664aef2353c1aae06ce06f335e484350710a10f308f611f50918080084bc4ab6025f92f56860c2125a329c19d61f6f5fe10a42466d0337c19ee3f0914ad0a42431523349374c923c465101468182e4a9e84243e2e14868fff5fbf02b3c82ae8b16085406ad41f648fa64284238085212149022bc9ba6069fa35091a86956c04bf23288194e0caa0bd5a19b80ce80ce6066d84d2d3ed826fa7f5c290e14868fff6109042a01f16a663458782c58356a0fb247d321421811c290d21500fb2464fbece8521218a9244441ff46692334d374c8ca20329028c80cd80d3f066f0260c65c2318e08008a4245afac5f90978956c025a05ead102c85c2021f0263d0cdc8cde466fa32880ca40ca70671833d819d6135214ad0c5646a5a1aa10d4c0d520378037cc972c290d18ac88db83bd08b32ac511e40475a31bd1454fea60bb005e202f2107491f64bf3c03a522c9c7d341f60080288ee462b3070508a40454073b83a092052bf3c0373239a90d4c0dbb06f381560971c1f5889742e091876fff214868b5f431523ff882a88bfe05ff818000c020602071d839f81dac0f6203e103f481fb605b205b503f7d82c6416607f1a327c83088aa320cf22c3c164c0b2207ddb06207e1c290d1ffec18007e1a16282ad2418807ddb063d136c4190079fa282815acc08e4000c7d614848f07495a0286c2ebaa4590651248387ff082744122a07d17770fff47cb22c6c82ae92161ffe8aa320b783eed0b1808b20475232ed0ca40cea067d0344813968ae642b922548166c150215ac0a4348bda352d222e86a60505076281bd5054a1ffe858e0aa0168287ffa176082b885e407f1a16382a80311e1ffe8f96458d9055c2c36d2de1ffe8ace0567a9aaa01690494967c16c11a968d4e43530353c1ace0daa06dd835ac1b84085b0431904fc17048c2202a20189915668b0324c508ee42a7030ec15668626457502c2d160e892e11bf10a1497ebdb189180c5682d82352d0d5086a606a9036a81b6606d80559a2ad80a9c29d915950fff458dad188854412189f18c528ab487afe06f43d3e088c10050b6085ba02f70308851f205fe46f12378d1a9e0d52037501b5817369732579307d6821d0fff607f0f938521a16c118ac8fff6076a2df816fe0c060603831a80e3c0e7f03f92327c81f60f97458d8c01881389042154605e4056b0ffed161e0b260ab487afc806a07de606f01e117e5c40ec1f470faa81d740d51fff0a4360742327c7d95038181ca85e41f650f8b47ffa2c6c600c409c7b650fb2475fc09e852122d7d1436094e0ab60b455816e097e604297ab859b1025db034290d15a440c90753a5a511bc4908d46a7814b81b14490614848a43462b2286c129c40b70757a48041414108d0629217f91bd48bdf03530365c0df0401c18df047645212c73d633c0518023f21158814404bc46692334d0cd48cd6465101948194e0caa0671833a819ee0cbe26eb04ee02780271d26dc11ca1c4c0e67812b0ace56b10a4247ffa143948dc221df24c18a980ae3ffe1edd024e7df2ad6280b4408b6046102387df300fe1ffe8b1b1f170ad27d61405e4551901a452523ef9201ac08485c3405da03ea22c811d48cbb432903bfd19d4c5aa14848a4345afa18a91dfe8fa6450d855c4164c302349c90b45516e68a0a05fda2e0c7be68f375f40a28c918443ffd161e058c056b0290d1f4caef645050f7cd272413930bfd2e1e1f172ff05f84a329c66d500e058ac117b807f08b20bcf04eb4166c08ea45ad232e919440660167ba305c18c6947c45a53ecc87ffa3e691f4c858c059b36068200a4bb40a8417320b97be4987ffa3e2d16363006150683ffd1636f6061ffebef9458dbef3869fa35090d448ca206538195819740ca65b250fff42c73fe1862b21b180df0c1e6080285b04537814e014e607b447b9a1ee180248ad6060f8f768559c290918ac908d05fda17d80c900eaa427c03abd145ec73e080285b04537814e014e607b4456b02acd1b5486d64353035486a6c0de317f70ad609c902fed3b143ea8062b231bd0c3812760ea686268605817a831e4290d0c24050618a70b3a0639056085afa18a9185c06180631a18185b9cfc6d1a4486924693a3288194e0656065d0330c1956fcea16beab7c0c5529297e71065e7e7512ed15670a43462b2276d09d48c260baa04e0831523ffd16bc90f40b5d05e205f9817e017e40bbf2f1b0fff43a021638390432e9197c8cbf4b9c23288195406560691033581a7c20d77e390c26059f857a95ac03bbd5e3c290d14b4107f58ae01ae11ae686a606a90364c0d9008c203090313d13ae8c3e09c10508625506b658a821a980dccc2ae080288ee4521a22fc08c00484451d0299d0da086a606a584b491094209e148685b0462b22df8180c0c07073f81fc90fc48750464f8fd6c49140592189f04014521a297c14cc1011437c237cd286886a606a9023680d6c0d93035401b206266209e08008a4245afa3ffd0a48052608af26e9824900d3f46a12350d19440ca706550332c19fc069214f18ba5c41aa097e425f2a8d90b543f61420c012a843b6155208008b5f440b2255d084405c80aa90a434283014207454236c475c12c8560012fa08ec8a424521a18a914160504079123cd91436094e09110c1e137608983028c028c819a693e244c5211f918c6865206390242c19d4139a1ffe8b1735c10fff42c531f8906bbf2a823b21a711a7c8ca2032b019400cc00cbf1f96047485f10221da3c4119859fe11fa16be862a4aa00a4a4188e862446090303c16e685d2030b0544c631c29091364fa3e7db212fa16be862a55b601891188e8618061702dcd0c0c0c63469fa35090d448ca206538195819740ca663f30b5f42e20829963cc12f208ec8fff504b22d2c19748cbb4651019480cc00cc7023f222b98ee42b387de68aa31edf83db87dde1d2a15ac3e2e15a4056a1f150e9242b5042a01f168ebe07cd28550658e3ee355b0817601d7e1ab57dad0b5f47ffa8550658e216d05af216b92cfc8ca2067f216685afa189163ba311e1f168ebe10be03ec91dcebdd4486b8f6f5ec04290d0a10f76208ec8a4245afa18a91ffe88ef0457016706f3688ea45ad232e91976865e45a7219101944065206538315c0d0c0d33067b845bc14acbe94428702e3860dcfaa5f1cc6b8117660bb7075f01ed8bdb4216d61dc40451be68d520354117b85afa18a90ca08ca64655a3288194e0656034e035081a4e20d703122311d0c100c0e56c7060816e70fff44570167011d4a44c15c72bd057e10a4243152b32d66ce8ca203280348841ae336843030318d5226851a374b3e7f18ad3e7e1f6505f63bab0fff42c7074a8200a23b914848fff5f25a10e808780e170717038cc1c7607005ef3a12700b1405421f22838a91566854e04270f9601c148500085404bcd7cbe8be204d907068521a920525e6850605f1038497caa1c1a148684dc0507a4818521a26e825e6a1820e02817b81c2692fc09110f7e4707cf8d8234af8e6148689b605f105d68b9dc290d41f885307bc50650432a2492119440caa0669019d02eba8ce726a50a4344dd083dc8bdc290914868fff4854083f041ee210844fb8283c141405061f10845ed0e5807380725239090e4c849c04d902139f0942f882d28975a037823789156c06a606a7836dc0dc006e6036d04a817bd485422d550fff4fda216307c1012c608bda39d81c9487265efa8e4f8200a23b922f68452022a039a90a840ab342a7070147bf28de2497e2353c1844d4ca304e8bfb42fb3a85897e0bfb87292488839543b9d1f560f12477fa1e4924443cde273431544309353187ffa39090b1839aa1ffe870042c6071483530352c8bc436a9251e460a08a408a611d71f661050a05b8521214058f1c36ad45ae2bba22f08b2a3f1d0fb642ca302399490fa684dd0ed2885412cf9ec028f141a448816509b0328819a4067c068f214d87ff0848c1f74bdc007e12164821c04f3a485a290a21ae8e5211c43dbc259f3d8916bf10a803ec01f581e9ef6ca14848fff4326014087b283c897b5b0ebf7b5f0c56458f907483ea03ea9ec5c290916be862a47ffa1408573e5b7208008b5f5ec90f65d0aac8aab465381528152c0ca60349212587ffa2d790b5c8b3702ce2a6c866181a401a84c992148485027b0b0cfe434023288194e0660069f81a4193241ed81ccef60642a80a766a7d0ca6480923a1852123ffd0c98171056c30f4e7af1040045afa155915568a7b053d02059152e2dce1486bd2343250297c193e1011437c237cd0d4c0d5203540f5787ab28e3303df0f59c667c3e7e1484856a0a2083bb94ca489b2026c01e097a8c1e2a148485020ba9a1f101c7e510608008a4245afa586c2e203d201ea1238181d6c040405b383aed0ad414410751af279497689b2075322f88110e159c44492b0485afa18a91ffeb2b31e948599d41a8865e465f232fd19440ca70655019580d3406900681034f80b5c8aab47d92311d55e00ba306430c36906a8ad840f880e3f0a20877a8459394c9e458f3c81d7cf47e156eccfa1f560a425e832f4550a04175343e2038fc606633050fa50a4247ffaf4350c980a5303e2038fc4820f4222e2020d515b081f101c7e077a5819b3419e740f40c7912f406148485021f653ca10b0d8599d41a8865e46510329c0cc00d3f03480f3d01f64abc3794732d147133033852122d7d0c548fff42ec0f3a079b88e0607198f38471fc290916be862a47ffa3ad80f7c07c44326014082c362b9f1e4496db9e690cafc1d7c0fab1e448f28479400fb255e185bb83b74290916be862a47ffa270879688b6f05b1831680fdc864c02810586c2cce8cbb432f232f9197e86520653832a80cac0d330348034081a7c0b5e42ab2189115bc183a79503cac1e5005d4c79123ca107df25b803ba429090ed885021e503c9082b703af8794017531e5083b9d2ddc3eca793e290a2d34ad7a0a48f25a08008a4245afa101016ce0ea343aa2136125dc29091ffe8c96064b8149814a6d2b214848fff43b623a8d0c985e3218863539791137d6790d0e2607b73c7e87ffa4eb46a7408ea486b82d7908b00adf49053bd642ec02f2817860bbe1855a1b991b9c8dcf437421a981a9e0d52035501ac01ace0d7606bd81b101b2606d006e3837dc1abe06c006c701b301ae60d8706f9836482bea3c1e1e27222a878ac13841b9a2df7111641e5214868c5642830f08014cebc370637a1841e21429091ffebc4347dba3bb91f3e8500053b02cd811d4a1a02567399e729b08ee4521a276d13ae84e0428e028e8130e04845dffa11088f1c23b914868a3b051f828f86f3404e002422dcd1785037d60475222a809d4bb5213af0a4245afa2dbc1ddc8f3b43c525f6009b0c1b21f56399e780508ee45212290d18ac856a1df32141877fc8a57051381448144c0c6f44c3012111f563c0242800de6924169bcc061d0e77d6fac1576045702399119413ea717ab9df5beb176b95d4040184772290d18ac8a675df7831bd5340061014a58ae3c090884e01aa3aaded2e88231e080288ee4521a28fc147c0484444301139108e112a14848b5f49c20e32916de0fb7477721e51116408ea465d232880ca034b74529826c9c96c290d6e463bcd44fb81418779eb93c719539a31bee37348521a31597466baaa1cd18e678717ab7d61bee211d111d488ca0455022b877468a2705130eebc18deb9df435c235cd0d4c0d5206ed81bc01bd40dcf1b5f0e5c45fbc23b90df08df643530355c1bb606f0035d0daf8090885fe448f380e862b2ec48772286e646e7a1ba10d4c0d5203550364c0da00dea06b9837cc1b2415f50637a1841d2f41005148685b0462b23ffd16a43b495d6c2e039123c1d8607d3a30f876d88dea437b21a981aa40d4b035c036dc0dc00dca06ef01be01b460de30afa82b680b500c6f4533a2c390a3811c605c1215415e4c315976d2a96b189d0a4347ffa2d481aec0d7b06c981b401b860dc71dada2968574e3acb55dc9f7584772290d18ac8a675daa2184076a44ce6189c89eb13af05b047ffa2d481734061002d1012390884088212bf040142d82ec88766a86a603580376c0de00bfb42ff2173017048baa06272184017ccac5404af0264858ac5b8618ac86b806c7837780df015f50637a1840189cbb2546f121bc91a9e06aa036501b494ea416c117f6903d3b210401462b237a91bd686f643530353c1aa40dde037c01af81bc60c6f4813040f4238caea214868c5643190eb0c75ac3ad81d82237a90dec86a606a901ae01b460de37533040144772290d18ac8fff45a90e5c417f686f046f12378d0de486a606a7835480d540d4b035c0363c1b6e06e0037c035dc0d9406e406e301b482bea04e0056d07dd513ae85a20595a299d527e8c4a051f8324809088b0e4247215401104209e701c84661e6f0a43461d028ec759686a6035c0365c2bea09f24533a13a1af64290d0da00dea0533a31392bea84e815310d7284772290d0b608fff45a901b991b9c8dcf43530353c1aa40d7603680371c1bb60d7302d1057d414ce96fc451f8173017cc848444c9048e8521a31590ad420f71c9e0e32974b420e41d44aea5d0dcc8dcf4353035480da006f006b982fed2bea5bda080285b0462b2e52d74ba8de246f1a32381a9e0d52035f01bd8106c1765189d3a851d3ea37a922cc1bda18ac86e646e7a1a981aa406f006f9840ec2ff41005148685b05d2ea296874e205fe48b0217300df086a606bdaba88200a31590de08de2437921a981a9e06aa06c781be00d6806ca037e01b4818de883614a581840118e29d4189d0a4355d38af008b04290d18ac8a5e052b8289c13a43a3f0637a1be11be48df346fb21a981a9e0d5206ab81ac01b8606f006f3837a81af406cc06e101b700d740ada6f890fff45a90e8d90dcc9fc143530370c1bd4316b1657394b46f1a9161cd84e8891bd48deb437b21a981a9e0d52035c0363c0dcc06f803650368c1bc615f51cf7a15a88b0423b914868c5647ffa2d48739c86e646e72373d0dd086a606a7835480d540d9303680370c0de006c00366035cc1be60d920afa8e7bd0ad4393c1c6522fed3f8285fe4595a2f7c15ec0c6f43240322c17d405f60533a31392aec0a2606058273c090884f8048f0de68717ab79b73bf0a43462b2e68c733c38bd5beb0df7111d488aa04570e77c14ce84ea44eda13810c205d5208ec88ee4521a31591ffe8a270513031bd09088c83048f011f922ec06604663232880cace00611dc8a43462b2e4e90c64396e1cd18e6787344b8bd452b8df586fb884745cb88289873600bfb45fbae039123c0466024223cdd0d708c3a0353031391bb60de76f930fff45a901bc11bc686f24353035480d5406b8037c037e81b8c06d26af538ae1f6f399e1c5eadf7172e2e66e148485001c1d87748521a16c1717ab7d6023a223a9119408aa1ca402fed701c891e023303cdd18740a3b1c222308c1704b984435301b401136299e080288ee4521a3ffd16a40d4b035c059592bea0484425c0299d104e8da244410353c1aee06e402d1048e82d8231591916c5ba148685b047ffa2d480ad4393c1c652e52d0de08de3437921a981aa406aa035c01be01bf40dc60369057d43eea8b2b430e0313918460b8245f50c11114ae0a3b1ca42de68115438bd5beb08ea85fda458117d47016148686f046f121bc90d4c0d4f035501ae01b1e06ca0369057d4b594290972682d7e14848b5f5c1a0e2d50ad4392c45b78d3691ddc8a530527026c82c36347c0f050401462b2e32971deb79a5c8d017f90de08de25c34a1a981a9e06f8035a01bf018de841a14a588c78200a23b9148685b0462b23ffd16a40bdf14d0217b818de861e037c237c91be68df655d3a4f0418a486a606a7835481aae0a5a051d01ac01b8606f006af837081b9606dc035d012110b500b2b45fda2b68110c0bab0587211390848112a148685b047ffa2d48717ab7d6023a223a9119408aa1c34817f917f6916054d022ea8175606f846f9237cd574e8c5243530353c1aa40d9306e1837081b9606c8036e013a916568ada027022c39147416a2148493841c5eadf5811d488b2075581db96a74241044d90586c68f83bde1484877443b00904113640a5303c02586da324290971620774428037349c570e0ec714cdf7214848b5f431522f38179e34da47cfa294cc1a423b914868c5647ffa2d486fac383b023a223a9119408aa1c348e1fd184606100637a1be11be68df655d3a1a981aa40d57052d035d81b260dc706ed81b200d7404ea42d1013811474048442472110817cc38630bfd05b0462b23ffd16a40c4e4629a276d70880d93436521a981a9e06f80371031bd16568f37461d811981704b80e05ed85fe82d82378952dc0d4f05c121b29534416c118ac8fff45a90e039123c0466079bae1111846061005c1231bd0c3c296e037c237c91be68c5245fba1a981a9e0d5205d58370c1b840dcb036e02cad0b500ada161d0fff45a90313918a689db461f01b2916568d4f0dc50a4245afa14a00a0010d707518d508773423b914848a43452f0295c6efc86f846f9237cd1bec86a606a7835481aae06b006b38364c1b860ddb03780379c1af406cc06e101aa00d9006dc035d02b686f8837f202ff2dff1144c0484448f0e0390a003b9e08ec8fff5b9a2dffc6fac08ea4457011f90cc08cc646510195822d80d1e03511280852122d7d6fec18aa14848b5f431524e106e68b7dc45e702f3c69b48a5330730a4242d8231591ffe8b52063f8df24189c8c534595a30ec187c0b8242700de6817bc37345be70df7169b48eee44d907829beb023a911640f2347558bffc3b743ffd1974865e46510329c1a7e069008af16848200a290d144c04ec420d08c78521a16c1172c0be642890c2a8200a11d911dc8a4342d8231591ffe8b5202b5017f9380a8bfb463f817b817c40beb05d582ea80bac0c4e46292302c18548b2b45130273c15ec0484427c024786f02044e44198209d2ee085a41bc28de5c08fcb79a07d32de3cbb5c290913f605001dbd0fff43302331919440656068f01a8822bc16ba08ec8cba465da32880ca4066003430344808fc856c48970a425a6d21e09135e1e2a11dc849804958b0e8200a23b9148685b0462b23ffd16a40c6f4513828ac0c800c7f031f04e10189c8c535bac215a841ee05fe4378237891bc686a606a7835480d7006bc036d0371809088b2b461d8160016040b824499aa520c1acdcd16e9405fe43c9222c811d48cba432f23288194e0660069f81a401f56b54e11dc85b047ffa2d480de08de246f1a1a981a9e0d52035c01ba81b8c04844595a247815ec0c3b05c122e6d0a7437300f250f9b47db81dd10ec0bffe08ec8fff4459023a919748cbb4651019480cc006860689011f90ad84112148685b0462b2283c606635ea444d0da4514bc0a571b508db3c2d3416bf15b28dc1018de8c7f031f0ada1655404c04a20a2188175c0d4b45c121a981b4c0dd305478b9b9955029090b608c5647ffa2d4809809441442d0352d1a9c8d5343530353c0d540dc303780379c0da80dc206dd04e756bec0aa2056d02cad17048af6030e0313918160b9605fba323c161c88ca1b6f0c82823a432e91976865e465101948194e06600343034fc1a24069002b60b54d1f6ea4571f3f16bf0b4d05a580b608c5646e18376c0de00dea1b5d831bd6d7c0bf745f50322c17048b9a189d05b042e6013205f3423b9148685b0462b23ffd16a406320515831fc0c7c0bf755b42314d17540b2b42c002c0828828d4e43542353c1aa40d7a06ef835cc2aac2fba2d3416bf0a20a3ffd16a40d4b46a721aa10d4c0d4f06a901b401b860dea06fd835cdabd4290d0b608c5647ffa2d482882885a04310226c1a968d4e43542354d1aac86a606a7835480d540d5706b3835d81af60d8203620364c0da00dc306ed81bc01bce0dea03600375c1bbe0d7306c3837cc1b240dd20533a4e75145c0b2b5b20ad971147c051c0637a13800c202b6844eb230ec8f5c16c1130e365044bf8d7ec09580b82461d8d7bd189c8bab0308110e82d823159098089931b23216e8175c16af4627231e85f3416c1170484ba4611830f95b44290d0b608c5642320d8c00980b5f605c12d8d8238c175409750a43462b228f8134c0c6f45ed8bf78200223b914868b5f42d823159094c3600451f014700a3c0c6f4242212390b340c7b063f0ada117ee8c2b05d5040686c0607925b082250c128c076047572278d116415730ced0a4245afa18a93d7e360645298b671179c05e809f1078287ffa2d792c36b82a148489fe04fd8f1b82d82261c6bf609625af68b8282d823159238c05cc0b7e0c6f82d8231590b7405d605d70a53d6b782fde40cc0c3b56d111e3529f0c4e522c0da3847725a686b4835bb5aeea1231af1cb6742ff4510510c40d4b562b0222d0d4c1aba11dc8a43462b23ffd16a414414431011301a968d4e43542b1580d4c0d4f06a901ab80da00dc30378037a81b3e0df30445a299d0bfc8bfb49cea23f80c900b2b4857231bd187c0c7a189d35a144772290d14bc1441442d0352d1a9c86a8562b01a981a9e0d5203580366c0de00d5f06f9811390bfc903d16cea23f82254d5e06b4008626aef08626ac1040144772290d18ac8fff45a90d5f82d2a86a603680370c0de00dea02ff22fed288288330226035390d50ac560874a222d14ce8d4f06a902cad11fc064806cf837cc215c8c6f461f29e18521a1448144c086211171f7558bb0b2b8b4b06ae8521a3ffd16a43560452b85a550d4c06d006e181bc01bd40bfb4a20a35390d5090e946a7835481656969a06fd835cc1be6c5da11dc8a435aa6a23f8127c16960521a1ac00da006f002272299d17f69441442d0269c1a9c844a46a78d5f8b4aa1a980d6006d01aa38216961dc23b91486893b0533a24bc227460b942a80a7610b6a2a9d173c0b7342e1143f89dc0a4282b7038981edcd4be18ac86e0037c04aac637c1b78579437ad231a276e14848a43475f0d3ed13ee052804fd814006a040fab0773ace98606634375905a3e9d1e6e86120289012b06564969a0b4b8275964ca84f4574f08ee4521a3159163e168f08d10314d245815f506f5237ad0dec86a606a7835481b1e06ca037e0368da80c2f28773c299d60d40a3a0637a12110be0caf614848b5f431523ffd694e8c96064b814900a4c0a531a6f21760179434d95a5622f38179e05e805b183bb954be34b74328232880cdc20ea59830263910fca6a21f5623f319028b6719b749518777411d916be862a42ec02f2869588bce05e782d8c0b680eee5a5ba194119468ca6465101948194e0cba06658334819fc20ea53b48cc180cfc0cc30475211d112fc8aab44aba11584fa811fa0800a0e204bf212f94cc88cbe46550340815568556421121a883152318d24900d3f465120d48b0d8d2841dceb3a607d58cacc7d3c290916be862a47ffa25d868fa3436455b8d1fd0bb01667465da1979197c86520653832a819f40d1703480340816bc85565a40a2f380bd00b63062d01e0915068b3e44d9183385212bc25208429095e1297361f56d1920ad40be204438d1d00bfca19a55ada224958943ffd0bb030ab4b33a1b991b9e865e435303548194e0db3036c01a40156c0b5e42cd16c787ffabffc42a2344d42ec0c2ad2cce86e6432f232f90d4c0ca70655036cc0d200d0205af215590b34053a07cd22f88110e159a08028f9a45f10221c433485fe4423ab12858f85a3c234410a14afa837a91bd686f643530353c1aa406f806fd01bf01b46c15e1f5e33ac44fb83d3da18c10a80850205a08028a4242d823ffd681c84a004a3812900e040722075983adc0ec80ece075d21d091d4e875e44ff027ec0a0033a0056781d590ea4a154196381848179404c059ef01b09240206aa06f72b6899dc0cef81f168e6603a52290913fc09fb02800399c0e2407d419faa14d01c3c0eb603d101ef81dc68efb47b5a8550179432c719ef336e871303e6967dc8f4307bd03b89674c518a1e9c0fab10aa0cb1c67ba1384476da3a8c1dbc861219ef05d8566dc8b1f061f0c5e5855ccf605afc2d7d674c0fa7475f03bfd28ee946d10b6a34791a3e8690465101948194e06820343034280ab40ad719e2210f80a7832f90553a2e785b9c100116be8816522a22a580b9c44fe1ffe8ace07c5a2b3c1ed60e23674f0e6607c5a3ffd5c36074a59d803eac675e3e6a1c56cb420f6c0f4e038933a0873301f501f56071219d28f9a95ac323799c68a4387a70ce690e9487b607c5a10011ffe8acf0215010a0658ecb8a1d7cce5e148489b20979074a420022d7d1ffeb38b4535029ac1ece8acf19848aa785e50283d8f4c3ffd1f168acf17ff8cacc42a8161b19bfa17601d7e0e2607a7b37e97630fff87338290d1ffeb36e570502d790b5c967e4651032e83e000f6e07d3a3b9d1e6e8a0763d30f6e0521a3e9d0f248ee7428331e9934c9b698200211d914848cba0669034c80d3808ea423a2cd19176620d745db8348d1a4ea9290329019580cd00cab14db0295959f80510023f2a6a10c1c04660465820b8097884b644cd2ccb85afa25f90c488b8f04e317e7997d83d381f348400423b229091ffeb32d44090204c113e08f70739839ec0e8087204398219300a0414432d530a42431523ffd66328c5e038e03f8d1d3e864c028105a090d388d3b469f23288194e0656033001a40197e57ee1f168712196003af80e948400452122d7d1ffeb3074535029ac1f0e8aa74326014081a0496692cc90fab660b053c433f215407d9229091ffe864c02810ad84288616282ca115e116e70f4e038932f7853b82f5c561c1d2965a00e6603db03e2d08008a4247ffa10a8085032e44326014900a4c0528052983f8c0ed807ee27d30400596f03af840b429090bd8051013170a4243282329919440ca7068f01a7019860d4207d58cb451fc685022d0521581f350400473703b180f74212147c7a34790854042824690650465323288194e0d1e0661835090ac41ee995dc290913fc50b614868a2b230d0e6e076303f1c1f9e07ea5090a3e3d2a981f3a63aac86a2d7e05b059458ca450b7432a944ad813012d2c360a2d2c0a4342d8236080de00dea026023139288285cc061d035390d508bf742ff2353c1aa4089706c70377c1b0e0bee44c3326782ca31498b4aa1a980b608dea0627218799334100514868c5643090307c18440c6f461d028ec2ae086a606bd836080da004c0441b0258964e60827480d2b159113616ba42640a678200a16c110960424027d21b311b348d4f0355037380dd81276208f051c09a9169a1705084e64c7234a1fff040142d823ffd16a43205191b8c7546434b1f51905a18481e6eb23444b7825b8170484ae191e8ada11bd48deb43530353c1a960db7036501b780dc806ea0413a2b6c2a3e0a8e023102bcd63ec0b9b45ed8b478521a3159187404f60637a289cb6043ffd159c0acf577131d518fa8c86964168612079baad94148685b0462b2314d64120c4e4260230e80c3c0d834637a2e091a9e0a2705ed81ba80df80b9b42bb118b820023ffd2c361664023a223a963f084680330220591944082f068f02a9d15f616ba148489fe0f2505b04309012b8235a313a148485240293014a014a6115e4924034fd0d448ca2032b032e8198c047458ec88ea82f716788521227ec11a411d21ffe8b1602c60e9286f9a35480d504f4210f64a8617ac060a0c790b1f60690b0f63cb058a1f1d099b13070a434284316185afa835c2682ac804623a12f9171eab161484887e050f89128200211d93b0c1bdb08fd0fff465d2197919440ca703302356820022909625a9ba609240c6e519440cba033a019e8634a8a56445784579102c86a0425a01948097893e146770270d067c100114848676069f845785a2a8a56467b233dd0ca40ca7067501978634a88af047182059096804bc44e189e28200211c9119e081644a9012f113be271e08008b5f43302330919868ca203290329c19740cd2033a033b8194c0ce618bf24d482f56975d45cf8173812a408164467811c91386279a08008a42492402959102c867a4467972e85afa25f9097c9ec444a9b083837324e14627c475c850c290d0b608c56452f0289c60888c6f430e02fa8189c8c231705061c189d0a4244a70286c2f2e860c09cd0a4247ffa127061323a4a1ffeb15507c72162061321f1a14868dea437b21a981aa406b806d194429895b14182d82314d18a48c2320b506b646b7a1a981aae06e6037c037bc853c4f411a9686a846ab21a981aa40d57037813ab94748863c279c8d4b4354243a40d4c0d5205fba37a81be64f1208028836041984cc8200a1068106c08eb42752236c27046e9824907b1251d2c2ae080288ee4521a3ffd162c0b1b05890c25508740876043b838180e1c0e2e040b810380e28870047152c2e823e88976187a2c2ad0dcc8dce46e7a1ba10d4c0d4f06a901aa80d6c0d7b03620364c0da00dea0360036380d980df306c90c3ec127ec33e187c08db13e50a4345170295c14b4308d183e0c1fd86bc2909148691d70850a44001bd48deb437b21a981a9e0d5206bf81b181b1e0d97035f036281b46093f1867a28b814ae30db0709213f986bc2308232488eb44f504e0852123849243e070654f1a286c194e0cf724850a424521a299d143430c70709a27e86184489a187c08db04f9223ad139c26fe14848a2f149a212c8374c115e425f2a5446a1447d114848a43426c026c81c1e870649700c2ac21428dea585521a98147c05f65603111e0b610c5646f5237ad0d4c0d4f037c0362823c631be11dc8dea46f7a1a981aae06b806b781211117e23ae0b60a0d145e182ef9475416c160ea8bc305df02e091ba48d5706ab227b8521a315914760c3e0637a307c627c2d7d3d8884be49e3832ad12d4065606938b738521227e809fc3c6e0c2408c214ea0c4f8dd38c6f85212286c374c6ec260dc8dd246ab8355860de13ce1d2d11d760db303c44f713ce1d2f04b2097d16bc148708ee4521a28fc14764cca11dc8a43462b2295c60b80c6f451f8121108843022243f05f008e30478d09948883096108ee4521a315960988a57051f0147818de8484460f817c08c3423b914868c564533a14501454048449bd8c6f84772290d18ac8a6745130289caaec290909fcba5e1a9686a8488b81a981aa40fb346f5037cc853c445ca20c15a82d34aec616be946d0a3aa0b5877923a7d10ae3e5a5dee3b9e1dbe8746442b87a487c52215c749c3a0d10ae1d725d74c082080288332b3b08ee462b2bfcd1f542d49450901428142c0a170286038581cae0eb207a303d581eb40f62180081e995fe28a4247ffa466447d00e8e424e300598010fff8427045ec1e948b1b5fff0be204439712852122d7d1ffe8acf1667a855014a620d50b14085b416e68a772d152fc517702fee8a2087708673033ac91b4100511dc944109e701dc05dec1fc11086070d00edc85fe45fda18485f46126e4413a37a91bd686f6442381a981a9e0d52035c0363c1b2e0d9e06db81b801b940dde037c035780d6806be036501b781ac60da30afa840dd7d44290912ec084e09e7045ec5e362fbc47b10bc2c783c29095e120a4245afa3ffd1e9c2fa945b702dbc0e300e7307ad03e491d36a10c058d812701f3e8acf487f2fa21f17044e4445abc901186091a5a9513ea08030a4247ffabe590e020e43075903b181d06a10c024e014001636b64608008476452123ffd5e102f634204021c811f40e1604030202c11e4047a06ffabbd83f82210c0e1a012700a000b1b0711217f917f6a9a8456782f9c24dc8ca212aba8fcc1bd4865c03380348808bc86a6106a832dd0df00652081b832ec19fe0d1f0707211d1155685ae481d16798477231591ffeaf3717aba1428142e0f4608cc83a3916362dc1487f2ef60fe088430386805fe45fda49b91bd48deb437b21a981a9e0d52035c0363c1b2e0d9e06db81b801b940dde037c035780d6806be036501b781ac60da30afa849d8206ebcc214848fff424e0293c1d1e0e8743a62abb8200a3ffd5c3c0e8f074523a4d599e8b12074babc90089c884727d704014477220cc11168827447f075d11096042424cb0a4247ffa1c581cde0ec703d503dd81f940fd20781a3a690f9089b2024e014001636b70a421809b25c3509b21dff0400423b229091ffe8813044f8395c42462df2108601c810e608e63424e02c6c10ae0acf4aaf08570e9508ee4521a315913842e9142cb01660166607160717839bc1ce40ec703d503dd81f940fd204dd083300f90aeba176f851043bb429091ffe84fe1760a294814a609b20781a8b581f3c8acf09e703a6910aebb2e0d608d6643530355c0dcc0de6205d0fff458d8a4a42c3620d510b68835116bc85ae4651167e87ffaba9c109c13ce074d22c6c599ea7621a968d5643530355c0de00dea06e911bd86a5a35590d4c0d5706f503748850c1ac11ac686a606a901b980dec428608008a4247ffa1270218c8e9a43302330d19440ca70669032980d24086a03e42b01408008b5f506a84f1c12fc998d097d0a4256a48445c5b942e081707225d809fc040144772290d13741fc11086070d00bfc8bfb42f5049b91bd486f646f721a981aa406aa06bf8363c1b2e06f806b18356c137e103715e70b9a108740876040b81038089c893f10dd2123170d0b9903a5421f94b0429091ffe849c16e30b9781e9cb9360800847644078102008700718070fa382d1c1c90314337233791944065206910334c41aab452148485b047ffab8781f14877e4787a3d9c0eb8073007c783e481436094e16e0248880b140f3647c7230f85c62297546510338c1a442d1345170b72c9f44100114848b5f429204579374c1248090da34fd37f2956c04b3032882f568816465702e1c115e043e10650fff458d8998d159e3e6a1484862a47ffa317c0e380f9647d123a7d159e049c042b82c6d331c389828823b9e1d0c843023e50d1e55d60690852123ffd5aa2849c04ff021385bea2df616fe8b7c910d6382a12ec2df245212385c1c66070644d92df48437adf2871dadf296f78b7c45ab4290e1bfc0e2e5b8f040144772290d0b608fff42c5026e83f821c341066217f917f6843a043b038b80e0c8e2a4937237a90dec86a606a9035fc1b1e0d97037c0358c137e103702272b5bd14b412220709a30f82ae085d6579b04014477211496acc21396e2c215c7c5c290d5b1809ba5b8125cd5667aa608fe088430386805fe45fda17a824dc8dea435301be0206e2d9116d6ab6a80f6c2d1e5068a8e01599e1c420f10878616678f0f83db029092ad21ebf16ce0b67d1436094e10d0ab455133612f21dfcaccf0efd10f218ad0a4242920149822bc9248069fa1a8919440656065d03318a9cc3ffd1c0c075c526722b3c75dc290d5aa288e216c3a38196ad442a03f821c3402ff22fed24dc8dea46f5a1bd90d4c0d4f06a90363c1b2e0db7037c01ad01ac609bf081b8b5bd5adc956943871c1f8707a0cc8200a23b91486a0cc4431810e810ec0480038321139118c094e0911029683d1484bc4709a2b6d12c60c3e09f109ba4199040144772290d08a808ff04dd1e8a8567085610a8c7e808bdc23b918ac8598059903c9d0c248b6a15b615e2148689b64163040142d8229bc0a7007904559a18481b5c919a18a70a4342d823159180c0c0a05bb83cb95a608c535681214481bd6895f46a786be82d823159180c0f2e4ba0a4638629c16c118ac8bd203f021e7917ec8c3e06f1a916062942fed211a0f7338690ffe074f23a490e902ccf168b25cd966789041159ca9825760290a55902d7e14848b5f450d8486d5a149ba604b386f29170c2dce1484922204a70286c137c0a56427224db467b4184818a6918e09d904004475255d423a411d914848cba033d15b696670a42823b2b34d19748cbb432f232880ca40ca7033201a181a7e066606890351c19ee2cdd0b4902b890ae4a44b053f029fc1164047e4bcbaa8984abc11d90c548fff45a502d2c18c6847e5378222b815742b9e08ec88ea423a222b8890cb0d07ffc28884de08abf12250fff562ca2b38159e084e163f0b201194e0cc30348035080d482c8542ec0835d1a448ca2065d01a70188c8c2b07b703afc1f540f4f07130399c259e8a4344dd01f600fac0f8b423b218a91ffe8b520435045ed1a968d4e43542b1580d4c0d4f06a903e991dfe874a4378037081b960ddf06f98b13108e89011059d02cec11940bfb4631a11f919060c2e048f02fb91f4e85a802a71b0183122b0a84d32097e561004be8349034ed62bc10010c548ffe07ffa2cd853aca0d745d982edc1a448d234349234991a4e97f5065101948194e0caa032b0332c0cf40688068f01a701a8c0ce2034c034d819860cda06a10343c19560b5a46232b131622c53f8283820d70c4906a849dc94988521a299814b40a5e0531057d5574e16f01ae70a42431523ffd58702c3305ad2b0e462342608190c2c3002fa0205943000966061b212f115ee62de0802908311dd175e3561062a47ffa2d69586643ce159e869e1484851002f6063c87ffa2cd814fe0ae245ad22bdc2b6410010d38869e4651032a80ca00cd604bf212f90954828a08008b5f431523ffd12ce096605b9a34890d248d2746510329c0cac0684069901a701a0c0cab031221568102c8952020c020ac0c1c8b3a06390ac6842916fe831523ffd0ca08ca646510329c0cf40d16068f01a701a8406244623a18180c100c635377832185ad41a4841ae6efe16beabe60d5a09a64308e097e45b9a25381a448ca22fcf20d745d9834891a4686924693a5ed81944065206538195819740d16068f0346c19860d420655823a908e8ab7814db210285db85fb54d4c57045214100509f089f242130972841b0827845f848e87b72bba823b223a92746915614848fff43262b9f837821bc90d4c06aa035c01b495d0438995dc430f8595c1f601cce0f9a4773a5a6856bc2b5910309441852b249200cf48cf746510329c0cc0065e2a73083612bf0a43437c237d90d4c0d57036801ae82bea299e0c54ab724aa002ec8188e862455c481858181e0c63469fa350919440ca7065d03298a9cc23b914868a57051d032091686121216be862a43302330d198c8ca20653819580d38069203510311d0c488c0f56c90a434513818404ebc29090c548510050f8318d167ca5a616bea9290aa00ad8416e68c120c490d3e55b4a195865fc7618df3c290d193e0bca189d16961bd50c120631a18585b9c2d7d176c0bb216e705b042f002f185c14a9790890ac4a2d7e4046148485b047ff025d855bc89ae04d9013601d7e07d803eb03db81e9e0faa0733838981f348fae477fa3c4917c40887158e217d817d62b0315980ac104334844e4358235890d4c0d4f06d781b980db40ab605c122e4c565416c118ac84d204490ac48563c05fe55928265923c605ca25ff06c446c5a1a981aae0d4b06d7836d8b75c290d14be5b0e1486ab0744490ac4817f48a5f0808a1be127a606a62b3904014378237890d4c0d4f06a5836bc0db40827455b020dc5654ac1017f49c8854a12ae314870a43452f1616836309ab83152334919ac8ca20655034fc0d3c06244623a30bc18640c63430317f58521aa76c62b41ae0242418a919748cbf4651019581a7e0d3e03122311d185e0c320631a1818b284296c14be0a6305330577822742909553c8a4f5573040045afa22780dfc0e460396039780e700e7e555f040045afa12800e040722075983adc0ec80ece076b2aaf825f24f1c12ce2dce0ba42dce1e148fe303b601fa81c7c0f8703d901fb80e8029e3480910c6820022d7d1f5e071207d581f500f6c0ebe073303d38218c86604661a198919440ca706550334819fc0ca603490835412fc84be551802dcd51cc5f3a1484aa614280814001e9e0faa07338389814868ffe075f81f600fac0f6e07cd21d291f648fae464fa91784772290d18ac8a57051d028ec090886b8435d21a981aae0d9306fb027590c2031be148697414276214484afc60a86bdc60a86c9c290d0b608ffe05bd81c681cee07ec47ef2327c1374a42608ec862a55320fff95338476861189db833001990124e11fa16940b4b220912ce13e507b607d5aa528f5fa1a184772290d0de08de243530353c0d700d8606c501211130e0514132f0f4e07332a4d85f10221c2de62fea1484aa2b4292014980fa81f9907d784579374c1248069fa35091a868ca20653832a819960cfe03490835412fc84be438902d7d377e2a2e151802dcd51cc255e080098ef16bf040049eb22548be743afd506c290d09d48a67449f88c78521218a91ffea9bc02d305fa452b411d914848a43431521d59526e0a1b03a122959127e0508051701910124c0a674631a11f90c70090a0a2d0f6e53cb062a550302cf952c00c7604c1a1a1823b229090c548fff42cf0243c18c6898a428d098384610290d193e061202ca02bc91b7686de46df236fd0d4c0d4f03550355c1b1e0d6e06f5835f81b2c08eb4627a257c09d889ee09c10ffe14d50fae834908354ddfc18406274286c52b432e819a404be5332097e832703268637c2f8c5c14a7410bb4a4b234fa97ed30a30a434533a275d13d6138208008b5f5496255a416c404be44bf225ac174c0952040b219410ca88ca20655019d00cf80cfe067385524555411d91ffe84900491824984df22d6a08008476431523ffd0920047e4487022ac16b488164322011a05a741c494d349b58df6c32d819744caa0fa80a4353ad2310c193e09ba526d05b0462b217b817be4bfe08ec8a42431523ff8129c0a1b09110a58111de298642ee083551a448d264651032a80ce8069614baa339c17b48c72246d0476431526efd3794a91346538334919a6923c466f832880ca40c7204c7a338c19d4090b2a830a424669019b80cf404bc50d0a266c52b431590de09676435301840b87411d91ffe8d22434923288194e0d1e0661884dc5ad411d91484a959106a86efd37948ca7522b04764521234890d248ca20653819e819864216194e069241ab0c564637a30a8186e313a17be061005a18c828200a15181066159a11dc8c5647ffa2d4812360640168d05b04378237890d4c0d4f037301b282eb62e0a2ae2a4b21c4c0e6752410a424517812c814ac9ba6025f219e92a94835616be956909e4234890d248d2746510329c0cac0cba0661832aca9cc3af851bc290907a781f6148d4167048943ea81f34874a5477a2ef922fc330c21086e9a08ec8a42431526efd37f20ca70631a330c19ee051a355305b0462b22f4817a6074e51870bfa8521a16c118ac8c06060381d410fbc8508124501650627c16c11a968d5643530355c0de00dd205c122f0c0bdc17fa0b6087d803a52917d17860b8246e92355c1aac4f3a08008b5f466b03408097c897e45d3010605554100114848b5f431523ff81ffea7fa144ea10084e6028a8025f225f9105c04aa020c0253c105608ea465d232ed0cbc8cbe465101948194e0caa032d0333c0cd80670033b033ec1a5e0cc703480340813040b5a4555286dc174c1650454da18000c020602062d8920d0be8091242910267c412412da514028a44651034893b2c11d91ffe8cba068f27258661a329c0d249d960800862a47ffaa1090bb005da02ee01548508a081654412198119848cc3465101948194e0cba068f0346c0d24047445ad2835511960468062d8b4e85afa18a950d48ca20691083552c600bff0300018040c040f6207e903f6c1f44a480122a091211f868cbb5240819481f768d1215c504764521218a91ffe8cb6065d019e81a3c08ea423a24e8c2a720b5a44658233c08d0045e4243029590c880b4e468da1a390ca40ca703390348c1a6e09bb106aa58c00c340f6207e903f6c1f44a48048910cab432b0349d3b2c100108ec8a4245afa18a91ffea81e040b2194119468ca6465101948194e0cba0669019e80cf80cfe068f0346c198608ea423a225f916b48922023f222b8090c0a56432202d3915f60aaa42e40a8385afa9da5194406500330034681a442813025f29fec12d658c608008476431523ffd19a6866a466b255a40ca40ca70655032dc0d200cbe05ad223a908e893a304910210808d0045e45a721910adfc9fb45afc2d7d1ffe8b5313dfa2d880bb827d313f529da519440650033009dbc097c897e42e420f38200211d916be881643282328d194c8ca203290329c19740cd2067f019f8198608ea423a225f9121c05c8023f22aa9119c2a6e080084764201012a80a7c097e46692334d19aca79346510194819540660067d832bc197c0a9b537e058c823a410014ef6840207d78100108ec8a42431529e710bb420d546912348d0d248d27465101948194e0656065d033480cf40d1603340330c195608ea49d1820b8121c04bc423f22cf94dfc0c7714ad040045afa59414f148ba613c9825f90830082e41eb0400466b2335d19540656065f0340c11d4882f15550476425f2544c2be20cd2466b255a419440caa0acca1940197c04744248057e8aebc9d904eca0faf05afa2dcd4e42a71044b583288097c95f103280334d19ac86520655032dc197c9c5208008cba066904df023a43ebd06ac34890d248d2746510329c0cac0cb6065d0330c19569c5208008b5f431523ffd4e648943076981010101c0b6705b584ca50ed88cd24669a19a919ac8cd745dd06b80194406520653832a80cac0cfb069f833e80d20069e068182a0c0c488c47455522a6d185c0afa0631a31cc5ad43ebc4dd03eca08ec8fff4669219a919ac8ca20653832a80cc00690065f02d6911d4847444559121820022d7d102c86504651032e819a4067c067f023a9097c8ba610c80aaa823b223a92a7213a32cf5040045afa33480cf80cfe025f225ac1084083f1333a2dcd1a46869243290329c19940cc306a126f9852121460d54411d9121c090f106504764521218a91ffe8b5302ce02cdc251011fa30541b1222e0290a08ec8a4243152318d167c8c8702440a56820022d7d17741ae0135ca9af04dac097e425f22e3c09540624434e21a7919440caa032803408c76c11d91484862a47ffa334919a6866a466b232880ca40ca70655034fc1a2e0cf7034801a780c488c4743030318d190c0c8705ad2295909102cfa16be85c805c717eb85afa6ad04d3204be535089abd12d6266745b9a552833e4100116bea682040b2194119568ca2032b019f00d380d2705418311d2f9a2dce16be8cfe46812328819540d22034f05ee85b9c11d91484862a47ffa33490cd48cd64bfaa3288194e0caa0c21a346819ee069e062b8189137b4063a06398295916b48926169d0b5f533d025f919ac97f54655017480d3c311e08008b5f44a90106015548ba605b9a34891a468ca20329034c80d38067e03122311d1536860e457d1bec820021008084454ca41dc100214848a4345afa18a94b9a864a064f899490b700b7205ff818b81cf605b205b503f8d0a0292121f56040045afa97ac4be8263b4535029ac0e1c0e5b072f03d180f740f7607bd83e0c154e9011468124f4c19540e8f465f1664931ba39b81d8c21b54243040045afa98c51c86040405b3a4bb8200211d916bea245130e2201c08f0074045dd06b804ae6257f467f234091a068ca20655019581a44069e066b97c7823b229090c548fff50da8904016bc85ae5303a2ee835c02606506e2959d4ae68ca20653812200b3c0d3f067b911987eb25f8820022d7d17741ae01124895fd102c8cfe4681a32880cac0d22066b84b305b9c3a891ecc0e3f074125ed8521214042ea68f66071f83a081fac0fde03f91ab58521297910a0207ea07c381d000ed885e608008b5f52eda29a814d607ba07c3a2a9d1774515a4bb08e6e076321a78200297444ba68e43020224bb90bca96443a042d7d16ce144303a021798200211d91484a54644090204c113c089f0451823dc1bfc0e570737839cc0e740e7b039f0955c0e40a42d0521a96014b5a073452d8896a1288621220e810a4244fb814044ab81d021ffe982e459b029d8208c347e1486a59103a0214204b3aa0d54691251d419440e6b468f259792ca21a0128da0ca70735a1a400b24182e1068073482ab229d841a21cd216be862a47ffa2ee835680b5e42d722ce829e20b73469121a4919440ca7034e0350821e6311e48be398e16be85564555a2a0d0cf88cfa4651019481a440cd305b9a2e9825f42d7d1ffea567465381a4016bca564031221a7919540cd6068120d985afa19a80d00836616be862a45c7031cc0aac8b3e467fa194868bc290913f404fe0729a94103944290916be85000475232e9197c8ca206550348819ac0d02106a825f9097c85564555a17210edc100114868b5f47ffa946914d40a6b0387039781e8c07ba07bb03de81ef60f8207c182a9d19fc8680468123288194e0caa0330034fc0d20069e10ac0457816bc85ae487d03da921ae230d07c3a85441ede8f7244dd0917c49028e8f44fb913482002290916bea4a44703039181d640ec6076383b2c0ecc0ed303b50101016ce24bb4621893390a500500027f0939c741c100511dc8a4342ca01848118411170629a37a91bd68def43530353c1aae06b806db81b280dbc0d6f083f823ad11ac08db02360121115b60827451304aec579411d91ffea45f109183aed0ec08a760c1722cd81a3c8d1f4651019480d040cb70685034481a66143f526802b9d08b8890b41a5062a46390c1b87ffa4cbd19a4866a466b23288194e0caa0330034fc0d200cbe10ac0457816bc85ae489283aed48be3a0e14848fff43b6219300a020bba0d7004cbd19a48cd343352335d194406520653819580cc00d3f067d01a401a062158054185568521216c118ac8fff5242a2ff8180c0c07038f039fc0fd00fda10d3890400ea0a48a124601fc90c98050110da8891416bca4890b5d0a4342840c4e8c150dea820021fc917741ae044970faf487f246848ed245c08ed168d154f0b1f42190a434505014181e7e87964467812d03e00972c13cd246a48d7040045dd018912fea069c434f232881954065006810862040b4917c7d1460b92160915e08008bba031225fd4097c869e4211032a81a042aae148689ba02b5210e83300344c489c11fa08ac915a1aa41bda43443ffe3f2c23aa121c2cfa0800865006898205908d00a9615ff0fff44671d7588548cbb87ffa1670115c15ca0800847649d1811d111d48fbb508622c7c40d03f0e11dc8a424521a315942f80fe747d58869c0fa823e44285028580e180e5a04dd090401d1ca42c429423f382002290947d00f66428082ee835c021b5112285c6844920efa440b2905d19fc8d034651019581a440cd70ddd9341820022aad0aac84221110a12f92a42348a14848fff4280086d4448a23f305af216b92268240150eaa328819a421e04b9695fe8200284d8102c95fe4892a328819768cbe469101948195420d5067d033590a6c29090a48052608af26e981a7e8d4246510329c19fc069243c10a434284024fc3056299e14848a43512c28cf913ee05280525027e80a0004fe04dd23d6886b88e50478a8efa11dc8c5651c52435c472823c511df08f290b300b3307cf28b58781c8e600e9c0e93472101c01155c100108040a7b02ab22a9d0bb4148f41ab040045afa84d84742081651d8a32881a4420d50555a1559152e0a7a16e70ffe07ffa32c819a4066e033e034780d2c0b5e50a6a2cdc0b3805dc04bb82f680880263e1ffe8650465323288194e0d1e06a102d7942a016ba47180e260733884387cd42d7d46cc20b2109b08d4441aa0b73453d0556838d039dd1c2c8d1c4708871a073b81d39461c53de46faa380073501c511a4484340e640e2342470fff4749a3a591d16a1820bb0a8d98426c2351106a88dc1152c235a1557040047ffa205924fe8650465323288194e0d1e06a1234991af2198119868ca20653833f80d2420d546a90fff51a88835446a88cfe434023288194e0d3f0348234a85afa82c8424c155a1ffe8d22434923288194e0d1e06a102d79461a16ba42463e9a1c5e0e7207db23a691e4e8594030904f393b044f1a080088ee462b23ff81ffea1b5112288c1d080421d54651032e819a4066e067f034580d2c21e04691a1a490ca40ca7033f0330c1a84115e05af216b92bfc059a10a8042a0461a228b459983e7945d422d60954825f91e068a9b02ee02a9d082c118505ed08a3859f460a8378411d90c548fff45a502d2c890418e0631c100114868fff509b0205945a685dc106aa34890d248ca20653832e819a4067c067f0350822bc0b5e42d7257f80b342150054182a9d084404bc44dd08a2d11dc8a43462b22cc816660f9e47db23a690a100594116b03c0d129c0f2743090230818a6857846f5a353c36f42f880bfc928d2d8f0b5f47ffa3fad432a8ca7066d0337c1a0c0d4202ad0457816bc85ae50a808a9919fc8d024681a44d019440caa032b03488197c0cd7025f225f912d60b7349e3812a021500faa03eb0290d45082287115583a4d42463e6e1486a0f709e703a1d41ca3a2a08008a4345afa2aad0aac8a97054b01088097c8cd2466b2838819440caa034303488197c0ad705b9a1720171c0b8b113d026e9145c11d9121e0488131f0a4343eb08a1045008e6a47212865839941c511c4687004ef7210d8521a89f01d26a1221f3720f709e7074a84772290918ac8b32059983e791f6c8fbf474d21fd11fcc859007f7a3fa90ff08ff247f9a1fe91fec8ff743fe23fe81ff687f643ff02f881fdc8f03430903c9d2436924049f1228bc4c1c100114848fff511a23f590c98050105dd06b80436a0b5e42d7289144492223e102d21d546510334819fc86220ca08cab46510195819a40cfe0693a1e0820028655194e0d4211012882844428aab469121088a9142909446285011f65040047ffa86d443b4213610fba32880ca00d22069f8205941aa115e05af216b92cfa886208008b5f510502aad152e042205b9a12f9171c5bd608008b5f51012882815568a97021102dcd097c8b8e066b232a80d3c06241f650b5f467fa340d0ca40656067d0335c26c82a0e0800855646812340d19540656034f0335c097c8422087d0fb282002290d19a4067c067f087810d248d274653819581a840cab08af020592bfc214d45dd038fc1d0407d247ef03a891374843a16bea0d5106e012f915568ba616e721d546510334819fc21881f650400423b229090c548fff4330034881a7e20d508af02d790b5ca1c3023f2167809100c63432221bb8200211d91484862a44778249828f88c77052b26e9819eea11c12fd04764249088e8200234790d208ca20653819401a44066a0340083540aaca19504bf2106040b485e542302121468f255290b6c29d905b425389f1447a068541001197406840475220a8561c2f88110e170c0b7985fe8284210d8200219a80d0004be42110aab856f8a8383782378d0d4c0d52037c01bd80b24429e08008a42428082ee80aac841812fd0a43458fa17e8521228bce37c2829086485e50a8c3eac42a287d410aa0835442da21734330285c109b4856142c68d3f429e0328819fc155a16be8d1e434823288194e06500340057840aac8a7716e7040050ac234fd1a848ca20653833480cf80cfe06530853440b411d90c548fff48af1412834925071194e4a8a0ad43e6a08ec862a48650fff8200211d914848b5f431523ffd0aac8aab454b81088097c897a4294017200b5c8b5e45b9a1a4928380ca70541a35088654169823f4100116be86604661a3288194e0cd2067f032980d240816506a8155915568a9702112110829f0b7385b9a14f840b4290d0a10834608ec862a47ffa2cb8165e16b208300ca70340055684e50957823b218a91ffe8b2e059783f1c0b5897b741ab0b7342e4097a907b93ce82ca070d03f820bfb505691608591083ed0df09c054353030ec887c29091ffe864c106ba2959246a348a25de36aa16441fc10853a47fcc13c3559202c818611d4966a155504004211021081554966a08e90474447522108105c205a1974067c067f023a92a6e155a0a240be20b86172b866b2335d19540656065f0340cb3342d7d19a40cfe04bf217202ab447305afc155941582d7e19740cfe2ccd055a15850594088b93ce8f810b5f868f282a834847e388bdc23b914868c3e046d8164818a48dea437b237bd0d4c0d5206ab81ae01b460d6f083f823ad14ce88be2dfb06b806b7942e859b0ae2905902dcd0bb859de0bb451da3f821c3405fda4099251649ba0bb805da16e70ca20653819400cbc825a16be84a804bf217084c5c259840b43ec916440b2a07d7a079823b21941194c8ca20653832e8198681b2080088ea423a211608b0c23482794100141008cba465da32f91944065206550344c1a240cd6025f225f9318a081642340108857fc4e8d11d49e4308e906944695a328819545f4e08ec924808af234fd0d448ca2032b032e8198c1fb343b023a0d1d8688ea423a22338115c11fa08d008ce3b5d0c5643080312818de8bea175f0d4b435421a981aa406f006f991608200211d914869fcb5026080f5113e08f60739839ec0e80915e4284034fd2ae61c8208ec8a43423e01c600e380e27471f245790a100506069fa37fd0e108ca204591572823b2290d0c54a034450981d601eae0f5f0f8d87b28521a80c10ed88a0f3f330a43501023d681ec40f664924045790a100a0a0283034fd1d1c8f32478f2328819747c0214868b5f4fee8804516c605b403f723edd1d368a0a0507814181e768eee500187948521a2d7d3fce8a0a0507814183f2a9ffe42d902da81f768e9f477921e5911641569047527b2d246632ea374c124808af234fd1a8686a24651032a80cac0cba03370336c198c1dee0ff4839081d0c8e8a4f6227db039023a1e3e0013a31e4d0fe307512492022bc8d3f4351232880cac0cba06631db98521a142023fc8a0b0282038fc1fc607ee0797a3d0922bc8d3f46a1a32881954066e066d876fcbb243ec93f1c1fb008bda22780dfc0e460396039d81cfc7f023f02315a2490115e469fa1a8919440656065d0331810d41fb449d1839a88bdc39088bdc1d2927463e9a173412c210de0dfe07030385c1c660e3b038a2492022bc8d3f4351232880cac0cba066304e8c10d41c021486969445f1014481bc49173132f0ecb076986e98997c4db84e543c6d1e7e079c4745a22c822bc917711d505b046a5a3559304c86a606ab81bc01bd40dd205fda314d18a48baa272906e646e7a1a981aa406f006f5037cc17f685fe4629a314918f4415a0b608c564629a314918460610212304e6425a022dc40b42d7d129c12220baea260c0b844f8a14868ffe02b707d201fbe0e36071b81cf01cf4076803d703d781efe0fce07eb83f8922bc9248069fa1a8919440656065d03318109c1c1f4284014181d3c95391e571f2c470d01c381cb60e5e07a183d181eec0f7a07c103e1d22bc8d3f4351232880cac0cba06630213808ec8a434e0fa1420141405060747a3ccd3d983c7e08ec8a43431527bb114240a1303850385c1cac072c03ac01ea81eae0f5f03d922138383e8a0f076fa290d16be85080505014180e8c879843c727bf03e008cba465da32f9194406520655019d81a440cea066b04d2c3d888b7342e702e7c4f1c100111d484744457957485afa194119468cab4651019480cac0cd2033a033b81a4e134b05b9a25a8097c85ce13c70b5f4f5c22dbc0e300e330739839d81eb40fca05b1816d00fdc84764521a2138269c0eee4e0fa142014140506074da3ced0f2895690f65a1941194c8ca20653832e819861e5611d50ffe0f6222eed0d288d2b4651032a8ab241001097c897e425a0254840b419b919bc8ca20329019400cc00cbb2a730400423b2290d3d4c889e044f811401bfc0e570737839ec0e80915e469fa3288197408e70f27072084270100511dc8a434f3ba114808a80903024101bf81c8c0e7e047f83a0922bc92480593034fd0d448ca2032b032e8198c1e8a4284014181c8495391ca50c5647ffa2d4838680bfb42ff249b91bd48deb43530353c0dcc06f8036f01b9022c0127602bc231f85a3c2d7d0c549e3145b902ffc0c000602038e038ec1ec40fd202d902da81fc69e53465d232ed194406520328019800cec0cea0e0fa290d0a100a0a028303a7d1e7e8796427924d1c4e5411d108ac046608fd0a4348a8a4d383c980e9f4284045488bc411d111d49e430f1aa19411944175d4f1b0720495a410011ffc06604661a3288194e0cd2034a05d75194c0bbb041704df040b478c8521c290d2a72079642831c1f8200a23b9148685b048af26e9824900d3f4350235091a8686a2465101948194e0caa032b032e80cdc067c0342033880d140d0e066d8341c198c0ad70ef4a21bc0874087604830241c1c0c0817071fa2c983bdc1c3405fda17f924dc8dea46f5a1bd90d4c0d4f06a901b980df006be03650358c24ec10260227221ac10d40a5e0380223a92a7208aa07092276d0b98257e14868508028301c012a72384a080084764eea221c810e60e16038b04e4818ac8bfb42ff22f9c0bd4099f0dfe838391c1685f602f802f78278231be14869d8d4ee5a3b1c1fac8508028303a692a723c9e14869dad07b301db03b720ea245058141023fc8f2f47a1245e1304c949802f503c29129c1222267b0400423b2290d2a720474447523cbd140c0f424467811982bc4205a148685b0462b21420141e0506059304cbc3b1e117b46a5a35390d508d564c1321a981a9e0d5206ab81bc01bd40ddf06f98374817f69276081b8189919160baa17dd0e8e4a9c8f1e8eaf275683b0e8dd246ab835588bdc76147d94233823a42c983b021d4e17f713851a970fff46f1a70d11aa406f606292470421420c2b079923d4d11a60b4b15fd040142d8231591ffe8b520637a16a017dc8c7e05ed82ea80bac0bab09ec8209d12be04240a8f81618137e0adb04f99cc1823b211f912141d41476383f59164c1d4c05fda75390dcc8dd243530355c1bd40d563a8d108949c88dea83782378d0d4c0d5206a581bd818a686120793a54e422f03a6a11dc8c564e5c83ec9164c1cfe428502858142e0eb20e95a1bc11bc686a606a90352c0dec0c53430903c792a7211781d1d0a4345fda17f917ce05ea0e8da1b990d4c06d006f50299d18a68612078f254e4127e3a3a21128dea46f721a980d540d4b06cb836b83a0207a648848743822b21dc20b609cc0077d2260817bc102e05c123c2d175405d604cf213e009643cca0b60854202f7173d84772290d0b608c5648a9070d017f685fe4937237a91bd686f646f721a981a9e0d52035501ae01b1e0d9e06db81b800dcc0dde037c01ad00d7c06ca036f0368c1b5c04844813040dc24ec0c6f45f72471818fe0c7e05d501758175612840559a2a28269c117804af8732414ce965604951cc584772290d1474093202700161813ac0adb0927057885afa6efd10fc055a04c7a2b190b88461e18ac8c670319072d1269c3eca080288ee4521a16c11ffe8b52099787081390a8a5e07d922c9838680bfb42ff217d817d4126e46f5237ad0d4c0d4f035c0363c0dcc06f8035a01b280dbc06e40242241fc24ec182705c124098383c0b4705cb8173009c0057a44eb0106846341bc10d4c06b82beb1c6e04c1072001e14949822f708ee4593070d017f68be702fb049b91bd486a6035c01b980df004844813070781dec877c4259099e84772315909881c6007d922c9822a41c3405fda192024dc9c5006f524434242416c118ac86f846f9a1a981aa406f006f50373c17f685fe464582fa817048b9606270fb28521a16c138520fb245930707838680bfb45f5049b91bd48deb437b21a981a9e0d5206c781b980d9406ce06d18138024ec0b824533a2e0c0a2c9bb82ebb106508d5a43c0b2ec2d7d09641222025e213780b8809e342e70b7382fb02fed0de08de34353035480dcc06f60ddd0fb283bd245488bdc30e818a48dea46f5a1bd90d4c0d4f06a9035fc1b2e06e00373037e80ddc0de30de4045800bfc91bc17cd0d7a036001b30214884fa4224097282d821be11be686a606a901bc01b9e10590bfd0400423b210e010e6263a16be8d3f46a123288194e0cd2034906efd097c897e47072259c8c4412a04bf42d7d0c548fff463981818bdcc100108ec869c469f232880cac06500330032fc08fc88ea423a222ac8b0c2d7d0c548cd2466b2328819540d22069f81a7818c686244623a18180c302dce0bec08931357097e42541bc685a7823788f14100116be897e425f2253c12ce096637510ca6033501a4812fc84a836d30b26212f087e259304004200a1298129e04ec440b21188107c209e08008b5f44bf212f9129e04a804b5012d02fb62dce0bec26aa242e290a08ec8a42423d0247811de1b964288029592490067a467ba3288194e0d2203351b6c852126e2414ac8cf6467ba1948194e0d330335034ec12fc862444a71b7f85212286814361b7e4651033481a64069c04bf218910950183a0c548fff4328019900cd806700691034fc28f80c6345ad216b91906059a0db3a1a7919540cd604bf212a00f6c0b5f4bf40b7383152311d0c488c2b061701908185e0616060586bf512c607b602002100514868b5f42d823ffd16e68b83025402e381714097e4669a1948195e0cde068b82cf9157c0acf02632260d099c09660493a2059119404140419222a836641b3544a38252c0eac8eaf44ed22818b9d43ea836401b273643040142d8229bc0a700a7303da21ee11ee68af3458f06c5c6ddc100511dc8a4344538394936341caa0fac6c62148685b0462b230281e5c87a0450305ce4d8043898d8b447b0585c6c410d4c07924521a6c01140c3cde080285b047ffa2d481a9606e006e501b98104e8b8247c5a2a7c1f4c8fa742d402c782c3435ec1b26095f13b70400423b22d7d097c8cd3466b2194819540caf065b833781a2e0d33065f02cf90c1c855c055f0157816cc04a802632260d09a0891f0223011d0102c88bb10650400452122d7d0c548ffe07ffa6a052fda1a870d5b2250809440701020204cbd19a48cd3433523359194406520653832a81a7e0cb3066f034b819ee0690034f0311d0c488c0e0631a321c190c0a5645ad2287c166c0bda022004c687331ab189e9901185afa34792f981a420f6c6a9e1484869c469da3288194e147c467b918a88c5047e851984b68d52261300e24611e0800847645afa18a92fea0b73425f234891a468692465101948194e069c0334033881a840c4743122303818c68c870321030bc303e887204398202c133e12da16be85b805b901c701cf60b6a303f19890d3ea1c701cf665ce08008476452122d7d0c548fff4d272204c113e08a204518201c33b8869c469d21a79194406520655034881a7e0d4a0333033a819f40d12066b0340812fc84be4cee82b990ae485c8059b82cd816e689574631a1501174c05d205d1027291556852205a98c8a8200211d914848b5f431523ffd33b4840804030202c11e4047a0cee21a711a748d3b434f234f9194406520653832a80cac0ccf0671833cc0d0c0d22069f83528196e06660675019e019f40d12067b8342c0d200cd60681032fc12fc84be4cee867ed166e0b360631a680d16c40ba602e9025a81744095744df0683116a6064405a502aac14ac916f02a001388573429091ffc0fff42d7232290a44056844e522b7c5554290916be8b7344a98288c14ac851a051904b685afa3ffd16b499ef05b9a254c0b900ae74571211710ad8857c08e90a4245afa18a91ffe8b6204b50259c12ae99e1432202d2814ac916f027105728521218a918c68a3724650608273706244304192685afa652033a28ca2066901a70097c8c4742e9189a8315219400cc006860691034fc334e19c703122662ca7c4100116be8fff469d234ed0d3c86520653832a81a240690066b0340816b4897e425f266c0102c896b021102dcd0b900aaa31470400431523ffd105c04180571a2b9d0ad88c0e20910400423b2290916be862a47ffa1670166e047e4631a28d833168d3a469da1a790ca40ca70655019e019ee0cd6052b225f9097c8a2344a9825482f9c2dce188e861631350a42431523ffd1da6132f46692334d0cd48cd6465101948194e0caa069f819e019ee0690034f0311d0c488c0e06099905820022d7d1ffe99480c7fa2da83098097e425f2174812d60ba20623a1a711a748d3b465101948194e0650033001a181a7e0d12034802059105c04180ca882d6915c68ae742b623038bae411d914848fff42ce02cdc2cfa047e489c228d8bb4c100108ec8a4245afa18a91ffe8a6a053703e0810140b660c9321a711a748d3b434f232880ca40ca70655019801a7e06660689033dc19ac097e44aba304c15cc8ae2448701388166e621a1484862a47ffa311d0c488c0e06098644812ae097e46692334d0cd48ca203290329c1a7e0678067b81a40c82c29090c548fff4665a1999199c8ca203290329c1a7e0cf6068f833c818c68c8706430295916b4859c1447040045afa62cd31d6189a434e21a7919440caa03280348819ac0d0205b9a25f9097c85c8025502aa90844205a0800847645afa18a91ffe8bff0300818080b6416824bfa81a711a748d3b434f225f9097c8ca203290329c195406500330019900ccc0cea0689033dc0d200d020c5ba167008fc98c5040b2630908440b53155704004417010605734100114848957440b220fc0844084205552249d15be052213950400423b22909315a3ffe16be98a342d903e592f6c086a1d3f0b5a42b922b89105e0957445b0138808fc892614ad1011304f0fff4c41062690d388d3b46510329c0d2018842d090476452122d7d0c548fff4312261810c100c0e06098167016e68d22434923288194e0cef033d0330c1a844dae08fc936818c70ffe0aac0d3b823b22d7d1ffe8b360c3021a711a74869e469f232880ca40caa032b019400cc006820691032dc1a140d12066b032fc2746055a05b9a25f912a6060802e40171809540ae745632242c22e42d7d0c548fff4623a18910c100c0e05b9a34890d248ca20653834781a8410f316b50b5f4c1d216d016d41847466b2610d19540c0e034f062485afa12f92fd085d2289f062a46692335919440caa069f81a7818c68616188f0fab303f0ad602b503e4930683e7e0890209e14ec4302129e087a04bf213192312334e1ffe8b3605678b5e836824bc89e74299d0d4c1b42205245821a968d5643530355c0de00dd2081485fe8200211d914848b5f431523ffd2fea097e425f2253c2fee8ca2033d034780d3816820623a189116e68c0e0691a1a491a4e865206538195819940cc306a1032ac18c688164643832181084083f052b22d69124e048808fd0b5f4691163185afa334919ac8ca20655034880d3c168216e706080254018912de825fa0a20318e2fa2100208008b5f465d033482a3897bd023a223a912fc8b734421020b81a4e8816432b0cab86692335919440caa032801980197c4e8e12fc84be44a7825ac40b42e8c55543288194e0d220335034ec16e697ba097d0608031221a711a7c8ca2032b019400cc05daa16be869c0a8e21748623c2d6916e6954a1a3d0b5f4bd3a32881974069c0b4102dcd0d248d27465381958bd4c2d7d1ffc4de619860cab27470b5f4328019801a4413a345b9a32fd2d0486561a7d0d1a468da32880ca40cba0651833089d1c2d7d2eba8ca20328019801a4413a345b9a32f92d924aa62cd016c208008b5f47ffa250812860758076303b2c1da60e8343b621d8112f68cd243352335919440ca7065501a40197c069e047521891115c0c0e02b8051f05ad4100511dc844e4443010909a9c22b8475432fc9d1c18a91a7e0d4a06450c6385cd095f876d03a088bc4329c653429091dd485001d2f051a18c70ffe27010b4a22710c2313af0daf46d921a980d5406f0037d1203851d8c6f899c054d43bd411d916be8fff44910169808e88cbf432b034f82d040c4643122173861b410050838083a13b505b0462b230181814275e17048bab15670ab625e70d93496689f3865d232f919440caa0691033589a0c100510962ace156c2b2a0888209e194446fa20241a4a22c419da0802888702b5017f91bc48de346f32353c1aa40d5706c5035681acc1600422722578108e21ba11dc8c564285014300f4c8be20443815a8132e968e0bfd0d224b0c8692837c0c6f846196c8847723159110e056a02ff21bc11bc486a606a781ae00db415f542cc02ccc565c215840b428e82424290d18ac8da206f10299d0c902fde0c90299e0c4890b119ad044e46f32355c6b3435481b9e409a14848fff424e16e08200a23b918ac93ce0af2a20dc0acc8aca42cc0ab6859f0b5e8b62882785afa18a91ffe88570b0d8599d1976865e465f232fd0ca40ca70655019581a6606900681034f816bc85564312231cc171c183a1954335a11144bc20ad4088715970847089d0887132f09974808a429436245a5c4eb437cd1aa406a8288304ca44d18a67862b2352d0d5086a606a901bc01be6101f17ef04ea4533a28ec270416c11b060de20260217585fbc221c979c2d7d11d48cba465f232fd19440caa032b034881a040d3e05b9a2ec815568ba3188f0dd246ab83558a20c364d0d4c0d4b28830be2056905fe85afa18a90c0215b2163e475e22e6378a0800961b0b14847487ffa2d790b5c94770b3f23288a0742d792cfa16ba16be862a45ff81800623452187ffc3ffd0b380b3728f9090e08bd0afb08d50c2217370a770aad06f046f12378d0d4c0d4f06a90363c0d9406f604eba31390c3c13821a048caa197d165d170516640555a58b42ab43ffd19fc868046510329c0cc006902bf706e646e7a1a981aa406f006f9840445fd4290d1b1e0d97027d227d9140c26fe0800847645afa3ffd16e68d224691a1a491a4e8ca203290329c0cac0cba033e033f80cfc0cc30655823a908e893a30aff22b3c2a6e0aaa442182059153688ab0467047e87d78b7385afa2ff81fb42dce080088ea423a220bc1086205a1ffe8acf0b0d8578519fc8680468123288194e0caa033001a40197c57ee0ca08ca646510329c198657fa148685b04533057d50d708d734353035480d8806f006e783e690ad4088705f105801132e85fe42e5013081edc07d81705088705f104cc87ffa32e81a3c14ff16bd04764521226c82b7e15b408fd08ee4521a24ec127c12120cc08cc346510329c1974067c067f05471194c08ea4459022bcabec1005104e912710dd08ab08fd040047ffa2b3ca24c290d0d6086b2435301aa80df006d22ab304764521218a91ffe84be4adf8334d0cd48cd6423f21948194e0caa033c033dc0d200cbe052b211d114468922063b8b5a826c026c877b411d9148484be433523359194e0caa067b832f814ac848611d50476452123ffd136404be4669a19a919ac86520653832a81a2e0cf70348032f814ac847449d181440124405ae45ad22b3c59f420d84c9c10050d58156d2aa90400423b2290916be8fff4a8e232880ca0066006a50205908fc88ab047521979197c95314653832a8174605d003480335816b484be42cf0291c191444e208008fff440b22a5c15568aaa45678a838a91840184558233c40b43288197423aa2ad255b21b1e0d9704df84f88419886e8521226c8129c4aa619a48cd64651032a80ca00660065f1539852123ffd0a1c0b3b043d89128242231bd0c380b4f1927101114cf0ca70685856882422224c499c10050d5806c40437220d8266435fc1b2e097209f50d1e4a4223288691429091506953704a9025ed12fc896a0525826f84e3c1a711a7c8ca2032b019400cc00cbf047524d1c23a41001105e2a0e1484850202808e8685418aaa82002290919768cbe4329032a80ccc0cd60681012f912f68aaa44d9010604abc21284b9412f91944334a159e3e2e14868a26046189db82002290919740ccb0669023a9097c897b441715008200229091a7e8d42435123288194e0656065d0332c19a40ca60663023a908e884be44bda20b8268e09b212af11250b5d0fff434e2522c69dc311d0c48861606070c6382d82315917a40bd30bf9043404358e928a758515815568556429e03998a2a4290916be8fff452702918149405020280827fc298a0b5e42d722cd816760b3a0a6882aad174614d30a3e232881a64069c030706228390210d0392418a919fc8cff4681232880ca40caa069f834cc0d3c0c634307148c8200211d916be862a47ffa34791a3e8690465101948194e065a0336019c00d040d2206598199819bc0d0a069981a001a7614844555a1559100e0406023c023cc174c0ba302e8029d812ac062242ad022380c1c84d0059d031c81306056244c5887f86a5a1aa11aac86a606a90355c0de00df306e910268691a19480cfc2a6e190c188a19440ca7034802d790b5c8b3b059d147c820022d7d1a3c869046510329c0ca0068028990476431523ffd0cc00d3f219114581fff054a1557062a47ffa34890d248ca20653834781a8451960c548fff467f21a0119440ca7069f81a4016bc85ae459d1048820022d7d1ffe8a6a053583dc9154e8680465381a4016bc910c0b5d062a49fd0fff820022d7d152e0ba3040b2311d0ca08ca20d39144505b9a2ec815568556454b814f040b429dc176c155a14ee500220fe299e0802885a27d9040045afa3ffd166c0a76086022d790a6c055a468f2328834141be11bec86a606ab81ad80d74107f11d70a424797a14087454100518ac85f6081ba31bd0dcc8dd2463f031e80d4c0d5706dd8355827b2209e08ec862a47ffa34890d248ca206538347819860d4205af216b916760b3a2191040047ffa32e819fc0d1e023a22a9d16bc85ae44218449515368cc24329067e8521218a91ffe864c05db0155919fc8680468123288194e0caa069f81a400d3c0b5e42d72311d167443ce27b63e2e10c4209e104e883726cf1248102d0a434505013e123ae10a149c28d9789b60a4287ff033480d2804bc425f2254c5ddc3ffd16361d2a0802841a041b857a85afa34fd2798350a1be68d52035413ce8200a10c8978c10050858422a19440ca7066901a4816e685dc26a90a4342840c538521a31590a1041420b6086f846f9a1a981aa406f006e7840a85fdc4998808c14900a4c0a5308af249201a7e86a246510195819740cc627470d1e49d4069086f5037cc1ba44e7619440ca70328019800cbc0400423b223a908e888ae022c13438521a283c8ab4304c4abc1b991b9e86a606a9037a81be64ae2172c2e0a271e86f043530352c8bdc2b5822f686a846ab235481aae0df306e90404481e41b810d4c37aa148493350743227f83b7433480d2812a905dd897e842104be85a7817d88be42dcd17768d224651069485212143808ac0a5642392271d13bc26fa1976865219d50a1b1317047e4631a288c146c295a08028836020d136382e4097e8521a3ffd16a4050603090314d1bd68d4f036501b780dc809db4848015e9144c2d1e12a625fa1266121212a6134b425e213b84df4290d141e115222b30b5f44a981391170c25fa08008476445781158102c88cb08fd0b5f4965897e87ffa466c3e94260c4c5c3ffd1bfe858e1c7d12e818df132c148506e6037c10378521213f80a003a2a090884e0046189d7820022d7d12864ca60a0205001d45045e11d5040045afa250809783a8e11dc8a4345058230814ce88eb451310c182d821be11be686a606a9036a81b9e4bd62614101102ff21bc11bc48de343530353c1aa40d4b06d781b680dac4c020df08df3437d21a981aa406aa06d5036cc0d500db2055b12948637a2e09240437ce0b6086f046f1a1a981aa406e6036b02e090a9c2ace251c2b2a0d4c352e085c209e0b40123a0d4c06e622d10daa435301b980df0101122d1048446fb2355c35d42fdd0be031be15e48aef463d86148521a31590dcc8dce46e7a1a981a9e0d520362036381be611e30637a17d8918c363c1b2e09bf13df0ffe1f5d0d4f0d9906a61b2f096b097d12a905db8b738521217b00a20263a1de492b4255d0fff43b621638741c3ffd0fd4858e0e990fff47c3a1638747c10051076041e13b70c564629a31490c204176250c3c1e16be862a45e702f3c0ac03e7e1e2e925f42590f3f89520c5682fb0c6f89530b5f85a10484869f8c6384bf22e7c25e4322c191e2c1e1a84457a08b4244a080285b0494a22a18150e0542055702e09104e8ada061d81090585c100515668aca454f020cc413c1a98373417f90db48d4f1bc510a51bd50ca2069f915e8493a28d8631c3bc9129c1e5a11dc8a43424a01258533c45785af410011ffe8e8f074183a5d102c8b1203282410c5af416c118ac8c22060f902084772290d0914091b14cf0c564629a314921128c1f06458373d18de8d521be70c5646478322c2c3423b915e491ac15dd0a4245afa18a917fe0600030103c5d1e7e87964783a28bc09f80a1b04f1a13910cec8ca20ce908ee4521a231911fc0916048990ab852121941194c8ca20653819e81a84484617c4132a14848a1b04a7012f119a48cd346510194819c60cea04df04e48651067a840b232883284287852b428f84d5c314d18a48c1f061d0c6f837c237cd0d4c0d5206f50373c8e0c383d135684d445f589738521212c8145e486e0b60899344cba1730258429091436094e025e233490cd48ca20653834fc19ee115e14ad05b047ffa2d480bdc0b97235f0ffe07dd22f283ba43ff81c948bca1cf5050805058f2f880885fe86a90dcf8757a30f83b14472c37b4290d0a100a0e0ef504341d3504341dc708ee462b21428142e464e08681d4a0868382a0868392a08028434077783bcc222e042c104f06a60dc104ae170509fa05178a5683290cbb82002213c10a6205a11b6477623be290e14868c42051d91ca82f8028a84cbc290d18840a3b04f92299d0a2426fe18ac86e646e7a41c50d4c0d5206f5037cc18a48c53430e104e85db918c86a90de388b90161909f48a9e12e505b042dd031590c640bdb233905b04629246b8629c19d84f3c42245fdc3ffd16a4054406110314d1bd48deb43530353c1b6e06de037202b6c168e2bba1844061e17050917118d06f046f1a1a981aa406f8037b109787ffa1cd90b14390a0d7086ba43530355c1bd40df6214f0bee17ef058e1d2706aa1bdd0a4242800140409fc0e8e47b323c790c2408c20629a275d1bd68d4f0d950bb316e70c2619050a1f14ad065219bd04a816e7094f15050b421905062a463b831d84c7c36a91b5c86a6035501be01bdc425e0c38324e08028863042d882788460401885d8cba823b218a922d43ffe1a9e362a187e0bea19270a220c79040045afa29b82b643ffd166c3e6a166e059c22090daa436b21a981aa406f806f1916086510cba8234081682ff241045fdc29090c548fff464b0325c631c100510ce085f104f0c564629a43a4209e2fde164c445e08028a4345ff038ec1cfc0ed607b101f081fa40fdb07f1a3bc91f768a0f04338217c164c1117104f0b5f47ff01a001a540aab4553a2e1c2ef42d7d0c5485b405b50c63867f2340919440caa0330032f8892c100520528dd246ab8218c10b60d56104f0d4b435306ac823b223a908e8890e0491047e823f21678631c2f0c177c2e0a08029029443310028631a191052b43559202c0d4b435421a981aa40dea06f9909786f50c5285f30bf7835306b887ffa2d2c16940476431523ffd16760b3a023f2318d198c86560d4506b646b7a1a981aae06f806f790978521218a90a0210b745dd0311d18e60c8618c70c7f0a2d093f148706f046f1a1a981aa406e6037c01bd883dc352d0d508d564353035481aae0dea06f98374883dc352d0d508d564353035481aae0dea06f983748853c11d90c548fff467f21a0119440ca70330034fc0d2010c605af216b90b380b37023f21698631c11d914848fff449b024dc23f4235c24243ffd166c0b5e42b02410868fc328869fc315919160c8f16150a42428082ee8154c86244681232a834f434490ca4347e14868bef081b81480533c33fd0ca4344a1374290e0b60909d18ad06a60df10a43451f82d3c499c16c118a68c524611105a8629a31490c380c3b0637a30785c1416c118ac8c5346292307c1844104918df0c56460f831f82bd441e862b4217810cc209e0860209e0b608c53462923088828c2959146611fa0908882746b9a3548354423b91486893a024f0484882c0c5683782378d0d4c0d52037c01bd818a68c52460f905d862b21b991b9e86a606a901bc01bd40df305fba314d18a48c1f20ad0c5643782378d0d4c0d52037301be00dec41420c3831be17048c3b175f0c3b170505ee17050c52482a8322c637c16c118a68c52460f02ea85c14314d209a0c7a18df05b04629a3149172c0c3717050b4a18c70baf1705065206890ae382ce0ae386510d1e83290d0a82d8231590bdc0bdf204105fe481b8bfb85ef8c6f8521228bc096413420b608c5645f5817d817048bdb18df0a42450d825384c7c16c10bfc8bfb45ef02fac5c1416c10bc40bbf170505b0462b217f917f68bde02f802e0917d431be0800847647c181fa080ac10050b60895a04ad900386ab8dd2840b211f9194c8ca719870a43462b2326c193c31be11dc8a43462b2145014540a570242231bd112605f609ad0b824413a37491aae355a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20018 24113 == pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20018 24113 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 20 1 [21, 22, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 13 2 (by decide)), (sz.scIncC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scIncC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103)) (b8 : f 8 = false) (b39 : f 39 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 78, 137, 145, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b68 b72 b103

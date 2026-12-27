import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 21441080778755) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 110511187370119)) (.fork (leaf 110511187370117) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 26939175854093) (leaf 44531361898509)) (.fork (leaf 26939175854089) (.fork (leaf 18143082815497) (leaf 26939175837705)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462601))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 125905692565637)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179)))) (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 64325524299827)) (.fork (leaf 64325255864341) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 31339772698647) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 48933166964745) (leaf 48933166948361)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (.fork (leaf 123709085573321) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353737)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718363235) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136905372803273) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 65427854778423))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8523833459)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 70926889607261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 116061638510497148659695712) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325761)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4456895) (leaf 4489663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14228611156)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 15033983072)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116562057658446)))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38924746820)))) (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 5702213) (leaf 5784249)) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x13de82c3eaa0c428b33ddd0cb809b79e174eae44db8587d0a2a8ffe27a303b1909524eae426e028ec0f228516432e01c880f2a4f4d074383c7c0f140ee603b901e591e2c0f26072301e400f180f1723252217c98d2878d4f4f832e90cbc8cbf42b887eb519760cbe0330033bc19ec067598370772078f81e280f240794074383c5e6aac11e40e88051647ff1233c9e7c872207234f3987ff01cd00e6a0ffe03c8a14559e168a3b279193cc8302a3305969b0fff42a4815b80a2c895703a2039180f2a051643cb23b983c3a09f71e0403c9a238c1dc81e2e051647ffa3c7c0f140ec643c903c581e4c0744072301e401dcc079403ca83a1c12ae4ddf458b8e4410adc48ac652129c18240a145918bc87fe07ffb3b749d5e8b36059b82ce816760731073303a9c0eaa0efb077f01ed40f8407e207e303f3809080486031803b5912ae4ddf458b921f50b3238d4429901fa50adc487b421682178200c8cbb069381a600d440abb455d33aa13f1c10010a2c852a04dd93b219d9c078a2769a10181df73aea93fc856c074383c5c1e3f3ad2080084814202010140912048a9d714ec324ff215b00e441e1d99ad04ac071f01c800e840eef03bf03c180ec2c63a9bbf078a03b9127f90ad80e87039101e4899ac8b1703ca133e8e0041e2a72ac145509524e7f442f81c881e3f3a961ffe8534060b0aef87ff01e451e2e05164b0fa19700ee44e9a43a483db81eed3a5e0f2407940743ce9683c5014550a2cce554295026ec09bc1c0043c6a3b980f2a05712744a27ba742c3ffd3d3e4c4342b6c8d2a74092349162e49ad9a9b0fff42b6cc568b0fa1c880f242a0c428b219701e3e0772078b83a1c0a2c878a272aa26ec1e4c4646428aa27b89aaa860207838145513dc4d55439e01d780f7807c807e783d399c2c8b17272e215c088bc1f661ffecbd042b6815b80fb2cdff246707de83c9014590b788c5e43ff1378516fc0b7f030103018180e0604073b01cf01d74075e078381ef00f900fcf03f7016f80c620fdf671ca2c5c9c2c4de01dbf0515428b23ffd9c3e0edf44ab9377d90aec88142cc815b890f6853203f92217853828cba465d819b40d300d4e0577a15e1168c08c7427b0628828aa11e409524e164fc9214550c4a09ee26f14e0f87ffb32cd0ad8056d02b701f6593bc1f461ffec45d178a01f650ae04dfd03ef337fd0adc04544453abb902540087a0f3709f28f4f41f450b29277a1ffc0fff42ba1232c9aa0a00507a7215b808f887d164ef2337d930c1f23065d877880d1a069a069d128980b088b07479f22a1d0b58887b02200450a5dacc69878bcddc84ab92d357810056c88390772039103a1c0a2a8b7a462fa1ff89a6e84790254936490b8c06050303018e40c740e7a075f02e180fe0cdc342b6015c49966cdbf0fa5051566da336fc9aac7d6a1ffe856e042f9329c77fc43752234214c84cf8a5a1453fae5f828aa3ffd9966856d02b701f690fa4cdab45e34da8828ab369c18ae4d561fcd0401424123ffd0ab00e1f438821c450e2486b106b301ad00d6a06c60372837d80e1406ea0ef102dd916eeb1ae0c010fff66aa132cd0ad8056d02b703c989aae078e4200a120916f48c5f43ff135a508220721074301de41dfe0782420502e1c1dec87864be885ef0178c06004300a62dd676e0bee0647061b818f494084713a245c0b6006b1409707fe26b081f410f9a07b107bf0c93d61d63e9a0a2c961f592f935651cce07561448a14a5dc2439181e2cdfc20a2a89ee058fcd4f858b87e490a2a89ee9a9f203294b54a4615cbcd4b83c6a165078f5351519748cbf465d819801a9d27769a7a8cbb067381aa8571c9adf067331a11deec337c1a9c2b8e46772331c1aaf277299fe4d2d077303ffd99ac856c02b6815b88c968e578fa50b170f0ea3ffd7220856e1e000eff51d8c85962680014551ffea9c1442f010b41974865e465fa198519760cbe03300198819ee068003470349c1a7e0d4e0334834d819fc069206ab034bc12fe1adf2198213d81e3c853202a6216f118bcca301fff3c00867704cd2673333e5162e1e1d64f28ec687ffb33590ad8056d02b70391899d24ce7073f81dc00edc0ecf076b81d980ed0a8010ed30e8625a6876283a24b4d83ff01ce80eb80ede666f933590ad92f020ffc0fff42cc133690adc1f420ffc0b1702cb12f365e64391899862a0c4b0fa14590cb80744028b333181d8c8957226b0145912ae4b4d6265499e83b821f690ae12d360ac20795028b332f52c3e865c54190ee60b0faa8311e2c05165d2e83b190e880790220e49e1828aa12a4989089ee07230a8310a2cb09703ca83c980f204ca62c3f0b26979f0f1603a2016f118bccc5d2638331d910ae085f2634a32e9197e8cc6465d81980198e0d4e06ab034f8991e8c06060382c7c31446b7c1dcc078d43c6015c44fb027f60ef102dd916eecc80483321bf90d68071598f14c72435a01ba40dfc2b86438421ac41c4e45ed178f0f1e94e38eff80f28446598e3070a7d2d445e97bf4c6a5e000217c164c4bbe62d58f4ea6334c648200210b80858203a0fa2857198bd4c5e42b8926791e8c8444058fcb97858fcbd2828b214a8137604de262583b989898840047ffb1179085c042c0787a3c39101c8444043da9d0a4cf48d29e0002c980f292efa57d607940b0faa8310f2a040065ee91a69085c042c0407232e90cbc8cbf4663232ec197c06600663819a819de0cf7034001a2819ec0cfb068301a580cea0cfe06ab034f897d0cbea079303b98660a4bf204bf839180f184c0925f281e591e2c0481428aa14590e88078d4787b2fd1178c05a1229da13e413ec078943c4223788ac40916450b1f588240a14550b788c5e47ffa21ec863ca9650443818c9122c8a06141b213150bd205c0425a22f7c09ea08bb02a0b47aa330a2f183c6c1455088829d0618f07b0512fc050c1633c3148e0031074e91526780f1c8e4695310f3b43d2a1f350fd49d8945e34666a4cf11a8a3dfc217c86ea4bd9439c4bd7a5e8a1c841e4c051665e8a1dd109bd2e660e892f4210bf192a9778587e0a2a84a9978349da1f77051543ff03ffd0fe29e6a42cc816541dbc8fbb42548217e54e4f0025df41ff8969a3b7a0a2a885f952f0515658412d4509520f1703c721e525d9432e919760d4e0c510f0f4200214551ffe844425cb92e69085c042c040721979197ea9d0465f0198010f61ec1467d8341819fc050c04bf10c510b5519d68c8c079507934aa08200214550b7889ee25b6122ac86e63b6124edb0d1488c83a822403819a919ac8cd74336232ec197c066003310339c19f4067e035501ab80cf0067c034081a300d5a067106a78345c08f8cb6d04bf0bc595d2a0422025e22ebc314d11987ffc10010a2a8fff4217010b0101c8cba432f232fd198ca9d0465d832f80cc00cc7043d87b051a9c0cfb0683033f81aac0d3e0286025f835be3bd186294b11478b92d2c1d8c851644abc9e1a5a30e40973bc9815642bc9da9e0012cfc96843bfd940b0602078381fba45e416f118bca9c14216832e90cbc8cbf4330a32ec197c06600331019a80d1c0d4e066f033d819f60d06069b019d419fc0d5606978787c963abe1e4603818101e9c8444219ea16a814f4160a1d8c851542cc81ea10888431e045330cf512fc050c0fac211c218a43bdc0fb20f7f2370a1da50b2c059907d3b28a07db4158495908574258003b190a2c895702cb49e18200214550b7884a92578214b00a5a0f8603d0b2bcc76c2054d256587be842f92a610b281efa95d0885f254c216500fa205154f9f227ba523414550a2ca9c71dff01e5095b2852a026f1191913dc4465256d91a8654ac165090b03cda0f2a0f26256912b510b2a1e5a8fc087798c7f051544f71119495942ee407a321e940b285ece0a2a89ee88bb0515428b32ad10a5449fe425483c5c957e0794957b1c0064b68f1e878f319190f2a05156542027b8952ac85825299244878b81e500a2cca8244a70255c1d8cca9b652fa152410be3bfe254f83c98951e0fff454fa14c888d227851f7f0ee68c7f0fff47a7a3ef90a6489ea0f2a0f26254985ed03c6ceff813dd118e2f680ef694c3085f23f02eff80ef31c160a2a89ee254403e5d7800085f1dff4463820032a101e8cc96f94a70fff42994a62a53721de40f02078403baa3be994ee076264f0a166493b41e1a0a2a84a924b68bb918fc09e9a2467111a43c60c9ee0f2a0f2625301298594ca0f6723f02217c93c21daa1ffe853224f12217de014f019d6f528ec949cca5b0c0aa11e4f92526b4787c801488ba1e9a023e2229d3d3846a819bf05155772322ac3d8a8a3a9017051543d22e4093e7c84a904f71291888babb920800842e02160203919748cbf4663232ec0cc00cc706a749e0a51a07c911e3c8fff42990f00910bf289e0b320796478f32768787c29f877dc05c044b3030580c4c85cd430ca981a4ed0f47a4ed0ec7862fa3ffd0ab005f82509a37e91bf686fe4358835980d68070803770375c0e2a290145ffa2abc0aa51f8a0802848247ffa156020cc2e846401a1c210d620dd6037682abc5e0e1f8a50070ec642cc8af891d7e0fde03c303f9a43dc1459136e052a04dd83c5c1c8c49f1039103ff80f229e1d076321d124f0c1e480e882a0c64f1a2c5c0e4407940e0023b191e3e0e8703c50165893b43c7a0e440ec65e043ec486ab034fa4ee41585400c355835beef763bc83ffe0a2a85bc462f23ffd935a856e02990f0097800042d14e0a217c1974865e465fa198519760cbe0330019880d1c0d2706a70337819f60d06069b033f80d240d5606978153135be3e1e053f1231d155c05c04517813d0182c04bc03132eb980c32a2229218c95024cf125c81dcc49a403ff01fc00eb926660a2c8ffe24cfa3abd0cb9238a0f2b26660ffc0ffe0c05876b55da43f5a0a2c87fe07ff03c9893188735439d21c790e5ac97d032e0255c0b304fba0f1a87fe0793a14595418865c91b506c646c7a1b250d6206b406b701c200dfc0e2e2ec505164295029581e4c07fe0793ae4401c8c078c03c803c598f2410010a2a89ee0217010b0f09c10010a2a84a90217010b0101c8cba432f232fd19760cbe0330019a819de0d270351033d81a0c06a4033a833f80d240aae0f578a741863c1ec144bf011b0f5e43ffd0ac2056d02220587d1ffc494303c8a14590cb8330503ca83b9a49ac10010a2a84a90217010b0925c880e4f60a19790a1805aa0236032f819ec12860e880e46028b2e4401d8c8f1604abbea89f5b8faf453a008a65f5f86b7c0cd48cd6465d832f819ce067a033f01a080d2a06ae033c01a040d280481428aa16f11ffe9ae74517828d8887cb2fd1c608c324122c85c045a3014d02b0414551ffec8d71506323ad0ada43452403811105100a9c72429aea080cd48cd66405a21ec19760cbe0517828d809ec3eb714e80339c0cf4067e0357019e00cf80681034601ab5c6941459919c180b0b0fa19701dcc07950793123710904851642488a4641cfe895791910e4603c6ae4400f180790621305154290814783c3e9df8918f0744072301e31dc2419703c8c1455095209ee40150515425491c8100541d1225d416f118bc8629431521864186c0609060b018c90b8093481aad0f170200212057220c8ac421a810d81c76aa0f42cc8165819ae8e7b472fa19801a3eefbe0ee5228e09028fff469da1a793afe8cbb0330021e8ae6410010902c889422b022b808b0090f024401d601d740e7e42cc816581d7e875242de2efbd8634868e460b032ec1a7606aa1ded8170114fca8d60f24487b243e9220490fe1e1b55f1016543b8c3b7d0b2c1f7a0a2a878a7ca10ed642cb0fb78240a145518bc8fff42991217d166e0b3a059d81f980c600ed642cc81fa590d484c204dd485483ff03ffd77de8d1e465f01a500d320d46055d22bbd182c2f5a0f14464943ca0145578048520051dc330a42a8fff876fa16603e8c130810f6e8d60a2aa9c71d411205d0a3c0a3e0517828d85dc8866a466b2335d19760cbe0330032e80cfc0682034881a681a8e06aa06a301ab41a9e097e2416a16f118bc8fff42220bb45134e85d602f9017010c6485e850a3040042de231790ffc0aae2411a1104134e84d142eb48118200216f118bc87fe07ffa20392e66053502af2a13817ac85c8619548131772219a95c9d202e0a2a852190190422042382f99193e064d0b0b38643c3f066a466ba32ec0cc0e7620a2a85210d6fb1f8d78a4100509048fff42ac0a4055d0c86b4038421c250e1806b106b3037580dda0e2706cb01b500e300aaf17880bc1c3f140412424aabc482f3285ed05a7019250998893a44e70c2e8c7506aa82f685771436414551ffc47bf44a7012a40a42051e051f81e458a36c7d4626b0762a3e291f410e9c47b20f81048263e5224980ebc075161982c5ba370af02074d08edf076bba618200a1209103c0494039e10cc23de51e0d54188e468f774725649f0ee623d821d380f9007c05e0331ec98d403bfe8e0b0516629e0ecf83c8014558f3884f2051d91c8077fc4789428b31e150ebc0e7f562da255c6760bbf0036121d810d620dfa6bd947901dff0a71c8f24c79503ca11a9e3c2c1d7858b685498e1507d903a8c6e2828aa13700a4046a003ca119258f1007518dc317cf23c2b0cc074fc14598a783b1a8d982a0c42412145516f48c5f63b021678167e0e67077f81f100faa9d89437ca1be91bee86b106b301ad41bf406f2070b0a3880c00860143d2a17d4179e04dc177222e395dc48b9e133a2c3c828ab1d3509b809ba235003b981c8c475003a211b854f2e97bc0be88180138c016882f23074e03e02a19c3d1414550b788fff5dff0a71c8e4c8e5703a701f0130c097bc143389e5d0a92060043d122f3c17bc2ee45771219a914cc0a67065d817017506867e034101104097204d444d3228b8145e436d44bf26ff810f404c26bc90e468e3d0516438f2255c25e684cd27dd051544f746418200a12090a2cc704440f8116408b40751562da15248e1484f22386039fd12ae08fe592d0efc03b04145513dd18fe8e10c4658c7f0516473fa255dab54efc2324c14550b788fff6371a3bdd2f7817d1143389e5d0c00877545e782f7817dc2ee45771219a919760682232da14c814cc0a67077d217017506986e025c81104316e04d443c3228bcdc251b743c751ab40a2c876944ab8f95625d4317d2f7817d1030025a2017dc2eea063d238b91adc06c90ef10b11939ee84f21e150efc1e5b414551ffc0fff439e01d781e0e07c807e783f5d0fb2a86713cba5ef02fa20f4e45e7818012d1004dc17722ea080bea0bee1775019a933868f3e465d8168410f6069123cd0ee603c73192588ca17dc0f1b0cbb3d3d078e6324a5f4488ca10660f1b37431ecd17dc0fa50515426e026e81476469803ca83c981dcd192a0f240795077303c981e1e8f0e472301d100f280f1603c801e308d14ae788d07078e42b81192d164c466b232d0a9e866386a983c6a15c44fb01de222fe241990bc005e2037f243140d680b7745bb21c562f8410011ffe843c14f887b05101c88d70250a1979197c33da08008b26172db1110108c11f20df28df7435881ad41bf5155a3fb41de2080622ddd17de05f64fc517dc1ded04004240a3ffd0d1c8d1f43482affd1976066003310339c19ae0672023e220fd5d2c3918fd6c3c5c1ffc46462320879184db874890f24079403b94375872301c888c708b170f0ea11e41e3e7e4a0f0a85990ec30796478b118c51e3e0e8703c501dca28dc1459589a0fff6314215b00ada056e192f81e41984414550f1845be426e026e8146e0a3b074381e400ee40f1f03c511835178c1c821acaa1e350f24074403ca015848c208b1e15ddacce828b23b1913ef11c60a2c879203a201e501e1e8f0e543381e398bbc89f704fb03b190f10c5e703c6a15c44fb02901435a01bf85d088708470b21ac40d6a0e2706fb82dd916eec5ed078f216353db4120918be85a502d3031e90b62125608008fff62ec21108110e0b1e053d0aeec5252af4a7854857103c6b176486d03b1a8bac444a058f29178200216f11ffe84420443916fc1e3cae31058f029e857762b9702a6a299c14cc080e42e0232fd0ba806601508a19d40d68a2ca0b227ce21e3e0e8703c501e400ee43bfe22d522f183904359543c901d100f28078d42b08b339163c0ec6620e3d7c9718aee4878b81e488a5a0e460240a14550a2c8ffe07ffb153909e4052904fb813e413ec072203c8a1d100f280e87078f81e281d8c878943c43146c86ea0f0e62aaa15b45e28c37303352335919ae866c465d832f80cc00662065d0339c0cf4067e0355019e00d280671068b8357c12fc45330787ab8a80f1a85711480a1ad00dfc2e84470b21ad41bee0b7645bba16a00b42455d22b10245911ae0a160943051547ffa21e81176050109310481428aa1108110e29f11f6f2140448b4385974243ffd0f1c85700be885ef07708856e39ef074407ff01c880f228e87078f81e288a3645361e15215b00ae0057103c721e355e28c53a21820ec684abbc0899dbbc2a9718a145509ea09e78a57051644a7012a966f414550a140444175b2bb4512deb97e0f2843753a45079407ffb0dd43a44078e42b68eff80f2c878843c4b14740f1a857105e3281a82a482c7966741455129c04a9028f028fc2c3e8401424123ffd896a44e942b6015b889dec4b9226b1140089748459022d01248124c0eb6075f03a7d0ec08bc66ac50401424121459103c0927024a01ce01cf40408024681cb50e7c8e5e624b22f1813ee04de5f71077003b301db81d9e0ed703b132a8a26e01db40ee0076603b703b3c0e3c0ed703b1039fc0ed2857014adac46a25c9135889a68e7a075f0f0203ed41c841d0c3c081def04014241313050a9244c6226522078092807386ad53c081f2aa1f541ecd1072080284824208024981d6cd5aa0904980b0723112e909240926162d87519e043ec2873781d680f8c3c031f5d05bc462f23ffd0ac2056d2252a2f1c0bc805e5073781d680f000fc707ed81db586cd121689020ec6624103b9889388e7a075f01f490ae2fb0a0a2cc4942245a1378892c33057d85073c21ba8724824121248124c0eb6074fa1d816760857105e3325a862fb121d18ec0738890b289107230fb09883885710f633dd80a2d0549223ba18080e78075e078381ef01f9e0edf620e3e3a828b30dd43a440ec65eec03c9a23841e42235c3b980f2a0790072301d107caa8f1686e9289a0f0d0fe642ca8fbe843dc4568593446385932ba887ffb1124153ebbd74533ba83978a219a919ae8cbb0330032e819ce0671888b0481428aa3179088832fe621182818140e091643193043d16aecbfe08dd111a0b788fff5de98a9e858f2e48858fab8e866fa19c919760662069d81a41debc10010b788c5e47ffafadc114cbebf03352335919760cbe0673819e819f4067e034101a5012fc04d144d3a20f80be405f1145f818c90b8085e85dfd0481428aa28b80a34050c179c09168222431e828b215c4871a84f205238149813ee04fa027c01dc81d0e051561e22137013740520028c028dc1e1e8f0e43c721e481e4c078c078b83c7c0f28078d43c501e590f1087895e59a16f116f48c5e462fa1ff81ffe842d042f01138113e29c1465d21979197e8cc6465d832f80cc00cc706678349c0d440d4e0356035781aac0d3e14d6a175016f60c371de8a3139152e0c0f0305018c917ac064a05ef815810ca285a102d4016e50df286fa4358835981bf40e27038c02e3918f485ec0c930481428aa31791ffe878a03c721e481e2e0f1f03ca01e350f2c878843c4af00077faa9c14216832e90cbc8cbf4330a32ec197c0660033101a281a9c06ac067d8343c0d2c067506ab01a103c3e1adf1de8a2a587c1e4395048b214040a448a17031922d1df58c145518bc8a160291214080c64af1d5e7f0977828b30dd9136e04de04dd83a1c0f140f1f03b901e500f240f1707ffb0df40f1cc37a7df1078e47ffb0ddd0f1a8f0e5e130f0f9dfe878d8793437482613cb583b9436883412341919760cbe0335019d2192c12050a2a85190286049c0453c1e280f250cfa08008fff61a290d4119760cba06738787c5e288cd6465f01a5086aa0564429f0203908790d1e08008fff42210a7c4868e203a0a2a8fff43350349c510084a821a32a7c43c508a670abd0a7a0ac90695434b232ec197c066a033a0787d44050c4a183c10b43d82a7e677fa842d14e0a32e90cbc8cbf4330a32ec197c0660033143249e59aa70519748cbf4663232ec0cc00cc706a7035581a7cef7a3c3e9f3a0d1c0d4e066f034d81aac0d2f7c3d051547ffa26e810f6229a1ffe85901df7a14c81a3c96460af13ae659fa89a78743814551e2e430b03ca03c7c7ca01e360f280f1f03c72f9343c6c3a1c1e2e0f1f03ca014550a2c8b7a612b21370137442cc42fe02fec39041cd903c602e391bf48dfb437f237f91bfe86b106b301ad00d6a0d6e035c01b080d9406e0037c838bc1af406c003660367c1b5c0dbb06df0373c0de80def071b0363c0da40715036d01bc00d6c2afd0787a3c390f2caa4545230144880e8c1f78477078c028b21e5985208b67215d101d1858242544523105587874145918be8c660653018b54f228a0e1e1d0482448b812940b6209471f770ab0011fcc2b05f7e0f0e862fa31e91c4e8714438aa1c591c5c86b106b301ad00d6a0d6e035c035ec0dc006f5037c81c000e100d7a03660367c1b5c0dbb06f781c381ace06d9037f036980d922b801e1f0482428b2317d84b889170787a3c390a2442631f770feb90d680d67035c835f80da006d9036f01bf80e040e1e0388818b50c5cc1b421228295d0c8c0c7a56398389d0e288716471721ac41acc06b506b701bd40df20d7a0366036b81b4c06c957010c5f463302fbc849c86b4163a2b681579c145980e8c102212ab0281144c3c3e84601e3a81c708f27ddc41a10316a18b9835641b480ab0b7a462fa1bf80e22062d4317219480c3c2abf171d0c5f43702371d0d620d6e071381bf018f486450b73410281410482428b2317d0b72c112449b01698194e05110573099e1538c12090a2cc03d203a3075d0bf80bfb201fa37e91bf686fe46ff237fd0d620d66035a01ad41adc06b8036101b281b4e06e0037c838bc1af40d9f06d7036ec1b7c06f406f781b480e2a06da037801ad80f184206052ba1268141d071e0a2c8a4602412145955fa41f702dcb0449126c09370513012010982085704cbbef88200a317d16ce0655063d22d990c928796430801844177e0c5605730138083b22ed660efa11d4082484be0232813651274843e098104014225023fd55800b1644278867823b0ac102785044d16ce079642412145918bec1c64633032980c5a8e2653c8a35b809340a0e03628ff2c240412090a2cc1981f77106840c5a862e60da02d990c40062202c4023f909340a57437021ac40e1b04520a2c8c5f46f7237bd0d620d66037001c507d8a295e0904851642c4023f909340a57437021ac41bf40e2752950516462fa387d0e2286b1035a0389c0dc42a0b18f50401428b229180f18415620bfa1ad00df00df6038a82d997df0885720c2023fd0900a943423a8119450dc387e0d8486c54358835b81bf4b1d616f48c5f46b381ae41afc0d87036801b640dbc06fe0381038780e22062d4317305b90c8904de18be8c7a4713a1c510e2c8e2e4358835980d6a0d6e037001bd40df2070806bd01b301b5c0dbe06f7836980d920b6643110ae0176b42de918bec13f063d29e441c4e8714438aa18b50c5c86b106b301ad01b4e070806df037bc16cca8da4311017b00ba428e05dad0b7a42f6904c50d6806fe0388818b50c5c8c1f146d02e3916cc8bb617260dee86df81be01c1e070a038c82d9917fc864943088307c8238062d470faa1680d622ed65f6a01b601b740476027004f08241218800b1005f944d70b20c50c8849911fd0afe0c49078c820b0c5f46fb01c5549fc145518bc894f044387d597d6e066a4319232ec16ae79be0f2cc102207840a085bd2317d169c05b9437ca37d91bee86b1035a01ad41bf40711070b018b50c5c8644060f880d45ff4120918bec0e34653902f40c5a8711471321ad01adc0df603628a8542dcc12090a2cc0ce02dca1be51bec86fc435881ad01adc0d7f06fd0389c1b0e071106e3818b552940a57461f81269538c12090a2c8936024e0295d0dc086e2435881ad01afe0dfa07138361c0e22062d54a5030fd538c100509048516462fa2918194e0a260316a387d0e208711471321ac41acc06b406b701ac00da206d406fb01b14098205b9449b0120110ae042602092599df7c412090a2c8c5f463d2a9b41c4e8714438aa1c591c5c86b106b301ad00d6a0d6e035c035ec0d8406e0037a81be40e000708070f835e80d980d9f06d7036ec1b7c070e06b381b640dfc0da60364816e50c5a8936024e023f914ae84ed15c0051482412317d1ffe8558024aa1b191b1c8d8f4364a1ac41acc06b406b7035ec0d8406f5037c8387c0d800def037f038b8807e405303cb218b50c5cac1114a5101547d8c16e618be8ca616cd0401462fa2058081a07ca4316a18b980888ca605b3231e90b1006100308811a447f4317d0b728645063d2479155941e306bd81e5a0904893b048b8ffb50bf80bfb03cb212090a2c8b7a42f082efc0f180b8e46fd237ed0dfc8dfe46ffa1ac41acc06b4035a835b81aec0d7b03610369c0dc006e4037881bd40df20d7a0366038d80da40715037801ad855fa3ffd02dcb0039148c094602893fce8200a317d1ffe85581fd72129918cc06564473011d0169e8c56020922b9c119c0480420c8afb82412145918be8b6705af016c4094a09470573831e914ae88fe5560019180a0c270c08d3048243cb21e307fce84a504a3bf298241214597f748a4604a3014487fbc279e4358aab2862faff280b7286450647018b91c3e8710471321ac41acc0d6e0368835dc0da806c50260894fc11fe88577df106f9437d237d90d620d66035a0389c0d7c0d870388823f95580062d43172b0440c2211a60a2c8c5f5fd6231987f5c86b40388818b90c8a064602dca47d452bc37d8219616e67ef088571fc1a10051ffe85581fa2223987f288e1f438821c451c4c86b106b301ad01adc06b0037b037d80d8a041242dca4c8424042de918be8fff42ac018b50c5c861e03290aafc171c8dfa435881b080dea06f902402aaa42dcc317d1ffe8558063d2fbb81c4e8480435881bd40df20e1f55570482428b22de918bebef8426101e307e8889470473811d009443f57435a038780e22062d5faa831e90c488e27438a21c59176c06b106b301ad40dc0070806d70369814aeaaff7e8b051643713f47828b22de918be862d4317218780ca42abf05c7237e90dfc86b1035a01b8058e80a574282bf0385bd2317d1ffe85581f948aac90d6206b0035e0365c1bf40e270253231e955fa8d8646c3a1b151acc06b406b701bd81bec0e2602dca18b57dc418ba09048b6705af016c409480516462fafbb811fe88fe55600215c7df084c21f7e046fd18f485050713a1c510e2a86b106b301ad00d700d7b070f8367c1b5c0dbb03870359c0db206fe15320ac1009c004ee028aa1e210f128f0f4285027980888fb820a2cbef70507817b53c4cf2d47874145918be864603080184414ae84694370a359835f4145918be86c246c3a1b150d6206b406b70389c0dc40e26150c0c7a85a7a1878ee1cfb483c3ebb3e08008481465d0339c101c9e1f048b2a20108c2121c19ad0b7a42ee05f98673a19d10cec8cbb065f019880cd40d06067f8114912fc11ef5cbf0645169f064618f53e55077301e541e2c3ea82c3f0d3b54e7069e86a72353d1976066006738335d4e541aa91aae8cbb0663819a819dca72a0a2a85bc47ffa18280a040c4e4643a30dc0bd017020f183e9c07930fa740f1a85164922a1ad07d3c84de65bb294b633d3b850f9b051642940291c09f404f807933e95838abe57862fa1e400f1a90e105bb22ddd26d01374435a0363c0da406d506d781be00e0a0e0f038a8f95d0bc005e20833237e91bf68dff4358835981adc0d7b036101b340dd006c006e781ad820ae3e70026093948200a120918bea9bb1f320125516cc8936032a011f908f0842a21df040142412317d122e05b104a3831e908fc85a50234a203c083805480aa90c5f53d3107287ffa15b81e2c079003cabe3a9dfea14801476f2ce085a29c1465d21979197e86614663232ec197c066003310331c0d1c0d4e066f034d81aac0d2f069f3e1e87930f3b10ee40e87078b81ff81dcc3de542168a7051974865e465fa1985198c8cbb065f019800cc40cc703470353819bc0d3606ab034bc1a7c3e191e4f0a7a028aa16f11ffe9adf7be3078c028b2f81109e409f703cb21e500f24078a078fbbf2828aa317909b8044402850148953a085020f60a18c90be4a59e7bfa89b703ca01e480f140f1f1e1b078e828aa16f11ffebcf803ca01e480f140f1f03c721e5935be0a7a02c70ef790a9884f40533014c80b808572061b016090b0885aa08e505155ebe226dc09b80a3f0290028dc1476078a03ca01e481e3e3dd70f1d09f70f2d07fe057f029e879663da81e0283c9d0904851645bd21e3039041cd9086282e3916ec8b7746fd237ed0dfc86b106b301ad00dc006f5070381c201bde0d8f038a8f6c4092a8b6642d305ff51f7e87a444fba93d82412145918be84a502d88a07118f489f702d28fbf82002120509048b7a47ffa1a391a3c8d1f465d832f80cc00cba0673819e019ae3d8004072587d08781f56048b212580f181c820e6c84314171c8b7645bba1bf90b4206b4024c2363c08c2049558ce2145913ee04fa0f590fff42210a83d10f477560f28078e43c9010010b788c5e47ffa3c7c79fe3d021e000eff85750bd1a178a219a919ac866c465d832f80cc40cba03330339c0d040d07068701a240d2a06a00355019b80cf0067c034301ab41a2e0a7a02a7229980a640a6702e02203908843d2003192f49c7a94887a7a8d0481448b27755683072f609028515462f224187a3e2f024282011917a543d3217d3814892fda063e04b381391137e8c3b0238812e82764f4b0084885800238817650be2287a097204ba143d0515451f01388643c16f11ffeafa942ad01758158e8aff084905a95e3f0c5e47ffa1564168e35e10c65051542540787d3b700ce7433a232ec197c066a066701a5814f4040042de23ffd0a9c8a66053381701101c9e2802292aef5156ca1160ffc0f5e1e7e87b983c53bfd85efa967828b23de9784889f7026f0120918be85e105df8d7b1218a06fe45bb22ddd0d680d8f038abc2c878b810010a2cbcb74279014a013ee04f803b90f365085a085e074381e500f24078a078f81e5977f6203a1d0e051543ff0f2f109b809ba051f83c3d1e1c8ee603ca01e480f140f1f03c601e391e4e878943cb2a405795606b4037f0ba111c2c86b506fb82dd90b5048860f28079203c503c7c77fa1e5a1dccf2d21e7eba651fff078c794f3bf0434721a4119760662069d81aa80d50ef7a1ffe853202c80aea5738c12090a2a87fe074381e500ee4079203c503c7c0f1c8f275e3b226dc09b809ba0290028ec7854319e4787a3c390f2c86b40fed0359c1b0e06d9036f01bf85d088e16435a837dc16ec8b7742d4016387900885723b50482428b2af0024420f1e43c4a1698143e1df1447384959e1b0f0a8633c8796435a0361c0dfc3c430787a7f6877fa848142412215c5382842d047fa12011974865e465fa198508d40cbb065f019800cc4068e069b019d41a5e3c4d14fca221c122c8496024aa239c0f128a7a030e3b07824123ffd10f61ec14787224ec5d088495470b224d8b9b414551ffe84441dfea215c085a29f9444f023fd3d82887a023501431505414591ffe84de0e00274890888087b14fc8eff877e0e13a503884a5503b319e435a01bf80e22f0860888087b53f30fff47bb0e9943cc42de90c5c862d5e068f05816ec8b7757df2389d0d62070840710c5f437ca37dd0d6206b507138385818f486440c030c5f46530194816ec90080c01056103c63c038bee0f7e87ffa14c9610c1e55e00ceff854fcef38b0fc34f95392a71e76c2ef4277e23bd077e10cba465fa3319197606600663835381aac0d3e0d6fbbde9db081638ef9ce99c7ffc120518bc8fff443d8a5945e4ca9f94319229f8187404454250012780b0a858642c6057282c7018a50c5485bc462f21864186cb9ce0b788fff454f2af41153e854023cb2f150c53068e55b9287b82b803b9808028482428aa145916f48c5f47ffa1560771089b7026e026e80a400a3b07930edf50f28077203c903c5c0f200f16078723c3d27c41063082a0a19d0adc295902fc06b5926400bff42e70d7b025740b5f0d6e817b4171c879642c702abc18f485da0713a1c511c5c8ad64358835981adc088e036101be40d8006c902092676c092a8465078f2af0110ae0480423f213e023c43ffd76ca856e77093b810a2d0790078b03c998f24762524c48df6429412b48241214591e4c3307499f0438424c40b7645bbab119256e9310424701e8109f41057447d844090d6c86b406b701c281bfe106651c53ade42a48ed5c1e2eeb7209028fff43472347d1976066006738335c3c3e1409240d0400428aa215c085a085e03ca01dc80f240f1703c803c581e4c078a074383c7c101ca95e483184f881974865e465fa1985198c84f20517828d819760cbe033001988198e0cf7034001a381a4e0cde067d834181a6c06a1067f01a481aac0d2f069f02ab875c684cd1d8f012090f2c9cbb5af60c9683a2a89360901051542de231791ffe84f6027a0ec4c75cc3afe54e82ebe0e91416f1097885d805d782dec0bac04b41d81025f8134e8886023903ffd0b1c054c42c2214c82b943ffd10f604c544cf29d082de231791ffebae614e82ebb9620e8b7b025a01315131e84d002f5018c90c300a7e0bb30b7a4787225f874f604d245c722f780bd82ffe1ffe887b044b11c08e000700912fe0bcf141b1d478bee03e7dd344eb4909e40f261d34215241d0e0772078f81e480f14e98e1e4c3a6842a481dc80a2a8f1603ca01e480f20078a074383c7c74c6906309f10a71c0a3c0a2f051b0ea39099a3a821772219a919ac8cd7465d832f80cc00cba03330339c0cf4067e034101a441a8e06aa033281a040d100d1f1d478ea880f2cb5ec116f2d410e91416f116f48fff5d3303c393a44097e1d3d82e39171e05ec02e022ffd17bc09a74269211040bb0347b750721d21fff0b7a562523c3d3800287b1433a70090b9c058e0919a17505c74e9902004349d0d288cbb065f0339c19ac1e1f5dc90b7a47ffa15600bea0bff430024ae80bda05da0b3da58c116be05b0035886b740d840aaf056b2abd8a5545f71983c1640ec041639d2e421edc274b0a440741e401e2ca57a0a2c97bc0be88720512ae3b1a74b00f1f03c503a1dd1b410010902851542de23ffd086c086e0437812240914045243352335919ae8cbb065f019800d540681034a01a981a3e0d4f054fa6b7c52ca378a054f214c856f28bae0314a189909ec307a745614560a2a8b171d02a15b07414ba141d0b8e868743a3a2214e38e89808a8b943451b3620828aa12a00a38051e724504004240a10d810dc086f73e307fe03dca15c03d941ff80fca85700fa907fe075ba15c03a84145571eaa7ef022a212a40a42051e073f2165857801d4a0ffc180b5c7aa3add0ae23a7a08008481428aa3a1c71ea39e5421b021b810de048902450e7c40e58859402cc0397d1c7684a904f70a48022843ffd0adc0452466b2335d197c0660034081a501a3e378a1b168a9e828aa3c7c724e078a1ceda27b873b8e4421d8e85981e8d1dfc1fff39431ca6ae759c8841aa81a9e6b9e572e39531ce4a6b7d0d548d5646aba32ec0cc00cc7066f832fc19dcae3a0902b98e1cd7232ec0cd40cdf034001a2808a088fa423e211b87376397a122d0400428aa281811740522440721979197e8cbe0330019a41aac2f94088b04004240a145518bc8cba03340339c0cfc0d2e034d01aa8122c857205030c3a1571c86704338a32f80cc00681068b014895f28097f0222aa594107e04211c7c218c90c9c16120902846c023e2337d0ce28ce6465d81980198e068d069701a6819ae06a902b901141088004a005832e3e4543c10010a2a8c5e4673a19d50cec8cee465d819800cc40cc70332019a819be068003450349c1a6e06a506a7032fc1a4c0d570228223e908f88aae0f37211b85f28080e429121050117c0a0703192e0180c320c1e189f2005023e2337d19cc8cbb0663b850822a219a919ae8cbb0330032e819ce067115c70a481c81414551ffe856e022a2a71c0cd48cd6466bad88119760cbe0330028e8140c05000503819f80d2206aa034081a500d4c0d4f0df1025fc155c29f41bc527e4828aa12a40a42051c028f391f9c7f8a71c6c40a83e1ffeb90e42b701e283c3e8ce7433aa33b9197606600663835380d3c0d570d73b9028763216603c6c1e28538e1e1f4673a19d91976066203400349c1a9c0d261c7cb107947da16500b301daa08009be20f0fab03519ce842124130c360c530400423701085725c14551ffe856d1c58a1478147c0a2f051b013d813dc04544335233594fde0cbb065f032e819ce067a033f01a541a7606aa0357019e00cf80681034601a500d5a388c03c50e3490f9885981dad04004240a31791ffeb8c1048b2e3180c6485ea17812bbcc5f24263e0c3205a90328a17c817bea3e6080085bc462f2221c0b541f58446f820395f4a05c042a08159917be05f10319225fd4b2ce1f408a8866a466b2335d4fde0cbb065f0198019740ce7034a834ec0d540681034a019c47118078a1c4c01f30571c076842cb0a4807cbc120518bc8fff42ca01660711c8b37059d83b596f282aee571c29200ed504004240a16f118bc84360437021bc0912048a14b28de280c6485c045ef816a42b2c1455129e04a802548148470bc387443962166071dc12050f14386b42ca016600ed48ed614e38e19048b412050ed087cc02cb0a71c122c8f974673a33b919760cc706a70355cd73c10010902a7ef0229210d80884385603c535648240a3179166e0b3b15ed8cfcd3f041aa80d5277e609028515462f23ffd57d6366f44fd028d80a380a3a0517028180a000a0715062dfbd0ad8056d02b707a7c0ffc382b1c1901e080f740f8f07ed0e0a43f8c3c9864be0f1607730e0b1704e1faa704ec9ca0ffc32780fe107fe0793a10050a2c8fff42ac0dce9178c3809473381d580faa9d8947abae0010df286fa46fb227d80d620d66035a01ac01bf406e5037481c442c50862e420c8309c184c29de1c8c074419dbb1e487ff03ffd0bd204b2055fa47dc20b4145916f487d54ec4a3d5d0df28df644fb01ac40d680dfa037481c44154e862e42a2982483a228018200211510cd48cd6466ba32ec197c0660065d0199819ce067a033f01a440d2a0d3b035501ab80cca0681034601a500d380671068f8dcc06eccb7c9458b860553e7cb63e047d211f108dc08bf1baba1cc4407410010902851642de231790ffc0fff5bbd8de35166c0b3702ce02cec0e620e6603aa83bf80f6a0f8707e301f951f9c07cc43f4a3d596a668abb42b882f1813ec0bcf02f48cedc0b80b3b502ea03b596f28b79f023d215d8082829ba0a82040047ffa2b19158e8bde041f817f9101ca05d029a8fb78200223e908f884140407220fc108cd21618bc86324391378882de2a5547ffc1001090285bc448b22d5c110e04a15790a2f7c0be405c044bf8a539a5bc1001090287fe022a81158115c0e3a03a081d280e98075403ac83add1d760e9e475fa11e80ae20bc6073f2cedd9dac3ff86e72375c471d01d280ea80eae474f23afd6e621d426ea68b170c0aa11f154189f3e4fd1a1cb1165e39ee0ffc2a0c4c058dd201fcc07ca03f503dec0f0c07f147ef325c83c72dd0c6e828e670bda07cd839485ed03d8c39182f682c2047cf83bd81efc07d21982330787ff02cd81ccc07b503f021f310fd287d44597ac13828b21ff81ffc36871b8aa2cd81ccc0755077f01ed41f0e07e047e301f951f9c07e943ea23d596a66b66402b8027d8179e17d10bde0d7b0676ed7ae08008481462f21ff81ffc0fff4319219286de28455022b022b8121c0e3a03a081d280e980754075721d641d6e8ebb075fa1d4108f40570073f2db500b3207524be885ef00a6435ec0a68a1684c5bc10010b788fff5b698db98153e8a670533020390b808540153d07fe07ff03ffd0868071c071f8393c0e540732039a239b80e728e77073da1cb90ae036d40ec00e5f82cab6b982de21ff81ffc0fff458b8dabd14ce0a660299015280b80b6b7421a01c701c7e0e4f039501cc80e688e6e039ca39dc1cf6872e472fa15c02fa2186e6d1304004240a24593d3c080e4e5ea16f10bacbc92080085bc47ff03ffd6d3e14d14557016910aea055e42f4813100b8084160407215002a741001090287fe07ff03ffd0868086f038e038fc1c9e072a039901cd11cdc0739473b839ed0e5c8abb42b805f440b4217bc1af618b78200212050b788c5e47ffa3a1c6cf684360437812280c64b5e15b7d36795ad82ba88240a3179122c863245ab8221c09428400453d0237da0a43ffd6782854902b70d7b5162e363d42b08d8f86cc6365c5afd87e9828aa3ff80e688e7b572d21664095238ee6ca00f7a1b2a8115119ae8660068faba8828aa3ffd09521e1f5b2787719b26aa0c8673ad9015f143ffd0b2a059903c50d9184f922ed70ed5051547ffa12a43c3e876a4673a14c814f478926c1c3afe6c680ebf03f4839ec1ef429c71b11a787d6c56d88a0800848147ff03ffd6bf6360e1b01b62c853f2b799b13aa0c8673aaf891976068e3ea7059903c50a71c6c44362008a9051542548ec6820023ffd0cd48cd6466ba32ec197c0660065d01a440d020694068f8c41d153e8a9e453381500407410010902851547ff01158115c0eae42cc839f90952173411ed0436039a2a83d0b2a0cd7472fa19800a64651a09028515462f23ff81ffe8b37059d81f810b2a059907dba3b590a6404a924b10e876bcb1cb816f50c5f4c5ba6b190bfc86450613179183ca83c981dcc07226bbf0bdf053d856483c601e4008008c5e47ffad5956b1e078a022a219a919ac8cd74336232ec197c06600331032e819ce067e034101a440d2a0d3b0355019e00cf80681034a01ab41a3e0d171ad2aaea16b60355e04bf8a3e552ca098e453d818c90a9c8bdf0533815683b44159208008481462f23ffd166e0b3b055da299c0a94080e4221348585bd21ff81ffc359b473301d540f6a07e043f2ad5e03f4c1ff85418b10742ea01e591e4e8b7a42f0839181e2c078e43a22869828aa25380a3c07965ac121e281e3e1e1f54f42339d08880cbb03352a0f85bd21ff81ffc35751ab5a39980eaa07b503f021f950fa885e105dfa86983ff03ff80e500e9603db21ee50f6485e105df815c0830c587d1ffc0e46078b01e450e88a57a1c8cd58e0888a7a20e88d5720a2a851644a7012a594bc14550888d56e6ab21e5a6a1a8a2f6813161f59fc01e2808a8866a466b2335d0cd88cbb065f019800cc40cba0333019a019ce067a033f01a081a0e0d0e034881a541a760d470355019940cf0067c034081a180d2806a60356819c40d100d1f068bb52e8240a31791ffe8b37059d8abe8200212050a2a85bc462f2d355147c0a2f1a822d43451aa097f02e02a594098a898e453d8d461166e0b3b1a42a4970ed14100118bc863245ef8d444101c84425f530fff45338b0b80b52c902080085bc42220cf14101cafa502e0217c4683013520800848142de23c7c155c2a0c5883ad36969e8091644430d06009a885d514250be744074100109028c5e47ffad384101c8a6702af2a138157686324497017c0082c89860258013494cf204b813df0c5e47ffa1104097204d45a0d860117d14700012fe098e45e783c59a21410010902851542de2317968821c00146a825fc0b80a9650262a26390ba8095f05e78d20469160f1f05570a8310c64b4a00291232580c9834b3048b21285696c08df101d0fff45338b0a93f4c12050b7889061a55212c0692889be04eb2176142541001101c84b44d6681838689488bb0272a11e908da26fe0902851542870285c122c89bf1a4a012d1359a060e1a25222ec272c12c052c218490c2b8d1294f2e047913c28b91c7a3c145518bc8a7b1a42818c917bec3ba09028c5e42ce02cec563c10011ffeb470453d81108101c8a670a9d0481428aa31791ffe8632448b21261156e0ac6432630ec8200212050a2c8fff478f8a831155c3454048b27a79127e049e053384971104e04b016170168408f409be1a212275c0ecc8f664c248255c0ae022dd16ef04004240a2418088a8402041f812d1359a344a445d847a828b2d1090ecc87a047b323d9d13ee205d51c527970f1d04004240a16f118bc8fff5a0983c7c155c31075a142221808822f94048b2203914ce14df42af2a138125c0632420b217c0130c2c0e09a50481428aa31791ffeb4181a0d818c90bd411ee45a3831fc122c850c0a45051542f80143426a410010b7884b902ec0a1284074120518bc8fff42220d025166e059c059d82aed57ce2b1e08008481428aa16f118bc8fff59fe02039678a851a028601434679a245a0b78afa502e0229ed425414550950078a67e905f109790f1f67d5040047ffa34ed1a7c8cbb06638349c198c283815770ffe07ffa787d19ce8676465d819880cd4068003470349c1a6e0cff06930114967aa84440b21a2ab814ce2c2c1577097f04c722f3c38002a0c478b09e5c53d01e3a0c649af002f50bc09190e856044c7a2e59795416f11ffe853e17d392278b0fa100109028e8719d8a1228100c08070483812154fc414590a52c7720a2c89f708c7226ed50a4ceb950641005669c120a0a2ab306469da1a791a7c8cbb03300331c0cd40cef0340019d4198c337344a7012a009520521028c86054670a339519c9a3ddc1f9c787e0ef00efe3c3f0fff59c3215b4660a078c19c62cdf43e6c1e350f141e1f43da81fa5178ccb923016ce0e1ede0fc63c3f337f03d881f341efcc93e0f18337c595387ea99bb0787d09f80728074b0b1183d9439980eaa07b5634b0fff43c50115108a0856c02b6821fc66c0335e459b039980eaa0efe03da83e1c1f8c07cc43ea27a7d400c1f493eb4c76e1e4c1e9f192f83b98668c3357598f07cd878b0c97166a63304649f0401424121459178c334c65350459022d08fe828b214a40a5409571945839fd1ec4145908f2333a42928293c0a52052a0255025585cfc2785173fb25c82412145918beb307598f0cc2509fc09ff07bda3d99178c332c03d0226ecfd7c100109028fff444301104122c880e4f0b822e80930855c04c7a257c0960615e0800840142412317d167c05a0073381d583b1287d5437ca1ac40d6006ed056ba15a90bf0054603d2a1049088242f61c8c074463c907b164df32f942b8878d828b225380a54095713c2876882f92f2197c72f72862f23ffd0bd429fa586f05155940a2538095004a9029081464302a3278077303c980f1a879645e301e281ffeb2ac42b681e30654e0f16028b2cb711ccc0755076b227dc502a89bb231d0b7a462f2317d3c3e8ce7433a219d919dc8cbb065f01988198e066a03400357819fe0d570229278a10888298044bf81750131ca96505e7818c93800064a05ef818050e10870a470b21ac40d6806b506fd0389c0e220df705c7231e916ec8c1f02d40315d185e19466552874e03d818609953b29e873fb29182412145918be863c073381d5809200ed744fb915e878b0100509048516594a2116408b40e7f44fb8c96847f41459651e89f7038f0b1183b4cca1865162c46140a87698200a12090810048d17dc0e5e828b226ec1c8c2c4608c7076987ffa1e28649a045442b687a7d93cc3bd9165e1e1a64eeb1db0fa50ee607930c97c64e207ea07bdb25c878b0c82193741f35927cc9ad0f9a8bc6647b0744028b2c9810a4a0a4f02950255c0954095613bf01c79001439198f241d380f6027a40f950fa643b0309e83612361d0d8a86b1035a035b81c4e0df6071302ddd5f7c2dda0e5a0e9f5f8d066a466b219b119760cbe0331032e80cfc0682068381a540d54068163c70c5e435501ab9435410050904851645bd2317d166c0b3e02d0018f01cce075603e20124018de07cd43f5276255122b1f4037ca37d90a54052404dd8bc5008a086b1035a045780faa887f0358035fc1b3c06d806dd01bb41bf4070d037481c442c50856a503504fc0171c862d43172213c0c488c2604bd823b93edc14590a50052903c80100516f4b1fd452f0297c0e9c07b051170f1f03a2039181e2c0fff43c6ac7910ada28804335233590cd88cbb065f019881974067e03410341c0d2a06aa034081a180d280d1763512c460f1d0686034a0345c0f1ab10518ed83b998d4414a91ec410050904851645bd2317d1ffe855802e3018140c0c0638031c818e81cf40ebe05c30171018ce0c6e07f322f1818ae8e1f438821c450e2486b106b301ad00d6a06c6038301b940e080df6038501ba83bc405ee05bba2dd90c0285fe44dd817e50b600acf024aa2a9d0aaa85a624830f2603c603c7d8d24b1183ea43ffd6218856102b681e4063361e5a09048df6502104a550390bc618a783c580a2c85bc45bd2317d1ffe8e4618aca14a813761c0043a2046381d8c844418ba01701171e05e9189b8263d0f1085cc02b02168416ee86f946fb21ac40d680dfa071381c44171c862d431721878c0dc14550b7885f118b101e2162d68a2f04f38c5a026a416f15ee4b13802ec01e250acc9dbe42d404580388c10010a2a84f517b92c4e0097209bf0407212c143e410050904b134422c81168116e0409020601230123ca25608008515428b216f118bc84f2027c827d80f128788589b817016270097f14b2813150c6484b0050b820390a44844202a12f05825c2f7287ffa17a40962263e0a2aa002140a83b19625228f958822279c09ea0789540d078885bd2317918be85d41889825fc1e1ea96504c72a3010c648bcf035a019280c0286fe038881c21171c862e43588307cbad41455099a31044222017c4145e30fa09a9079003a2039181e2c28010f1d05bc57ba8fff8597879682de23ffd099a044417b92be3961f405c042f48be004c7c16f116f485d402f8817602ff085664358816a01bf40b7651c88b8e82b32bc140ca0148a0a2c8529029520bf8228219a919ac8cd74336232ec197c06600331032e819ce067e0348834b80d340d3b0355019e00cf80681034601a500d5a067106a78345c155c3096584c0c2ec3c6ca38c3134100109028c5e461b018990c12063242f80194509a88b56025c8245952c2203a0f2a161f45e3017800bc40ee6079301e590a2a9adf03c601d100f200e461853abec9162e0594051786b9c78f41d1016f48b8e46fd21ac40df21d89184e03dec1f6c873e50031adf07230bf256004beca0a2c87fe5f8504004240a14550b788c5e47ffabf610a120a2f028d0c00812fe296504c7213150c648bcf02f4819280a1c0a170328032780b80891642ea012585f2c080e583b83c9982fc12090a2c8c5f43ff018e40c740e7a075f01fc11e9e87d243ed21970137628e2580481c211c2c86b1035a81b181bee04954ef11672828b21ff85f840482428b21ff85fc4304403e821ec41f2c8ef603e681cb41d3e0f4644dd817e03fb428e2424aa1c21111e06b1036881b580980136a0ffc30090793a100516f4b029431287000096886014d6681c210ae406b1057f02a181b74070d06230161908d4302b42568257809e21dda3f5a9ff30e4b04014241214596036881f02490249808120e8e43a8a1d810e9089bb027cafb8828b2c04d0e420779077f81dd51dee89bb50cf05165807a1c9513767fce0a2c9fad44dd81e801e8e87a550030b1702cc02cbc0b282ff203b8a7b147dfc100109028515462f23ffd0a18050d048b218c9168e05ea0643abc09131e8abf4413aeec8240a145518bc8fff54b282639098a863242f4815700a1c0c9e048b2313d0930af965e55074e03d803df930c08b1702cc016501d9e87c14fd1847c828b21ff85f90874e03d803e381f1e87c907bf2197030c08598059783b3d5f561f2a38007eb61c8c0f265f8b2c461f2d051643ff0bf050cb83c9e0ffc0f2743c82fba862fa18b50c5c8ca651b70ee603a22fb385bd28b7445bca2f142e0a0fd83ca83c580f1a878e5400a7a7d0b300ec6428aa27b975bc3ffd14f6a7be097205f109a90fff42f4812c84c7c31791ffe85f002f88bdcc3194100118bc87fe0e5ea1500108c053e3671040057c88fff828aabca462f4209c25a42639098a855c5c930515462f219a919ac866c465d832f80cc406aa03408345c0a4484ce0286af278200216f118bc8fff425901730101c85604423831fc5e0a18ca0b80925430050b4723dd0481428aa16f118bc8fff42b68a2010888066a466b219b119760cbe03310339c0d0406aa033c019f00d02068c034a01ab41a2e0d5f17a5824590a1814ca42f9017c40c6485c042f50281c131e852242e6031fc2b0414550b788c5e43ff03ff81ffe8a06179c2146835be04d4464b817c40cb085c0463f831f8131e85cc0ac10400428aa31791ffe85224d78014340930863242f50bbcc131e8c8744138271825a41434133e29650c6505bc54ba8fff82de22ebc16ac19460ca285810acd0bdf0acd059235cf0515430d0285c13ac8c4e4291213844df411117534b9dc31543ffd0adaa2020bd804b509990482428b2317d141c0a0f024aa31e9111e05b215af054604470ad6862f2325c0c98159a0a2a8fff45a38141024c4100109028fff5427215810ac40b47048b21285084404ea09790fff443d02d1c0ac084984643a14d80b788b9630070c5f45f705e4518f485ec175c0e2787ffa4860d9b43ffd0cd48cd6465d832f80d2206940557015790878087a393905323c430482462fa12940caa145215be1f3a08882eb95101048147ffa11105100866a466b219b119760cbe03310339c0cfc0682035501a501a2e0d5f048b225f85d2a887a0d6faeb688e1866a88fb06018d6f8522828aa31790ffc0ffe07ffa14285d2a89a74268a325c0cb08c7e063f817c412de28bf0ac10481428aa16f118bc8fff4268a2699145c050c0286817c4122c863242e026bc00bd00608190f0515462f23ffd0a1409a74291213450be405f104b7818c92e6628bf0643019082b04a4052f140b7a4300218050bd805f6171d277e1ef7051647ff01f850fd4895713c28ed785932e6282de231790c340c370319218202e0414554fde054d434721a41197606620673834ec0d5406a80f0f89f3935be0a3b53e9051544f70aeed5d443ffd10ee043c043d2dbc95ffabd08200212051ffe8435021b039ed08a28595066ba397d0cc005323bf50cbb03551adf88fb0bfe823e259b45834209c24c429fd26542bf808008fff5714a15b85c7c8405073b0b7e8397410010b78adc5171ba14b00f348b1e51bb051557188115113740f3e16f28f3783352335d19760660065d0339c0ce20b1e571d04004240a14550b788c5e47ffa1f440f7c0f96439603e781e6c856d04dd021ec510097ed4ebf819a919ac85e902f5032ec197c05c04673833e80d2a0d2e034d01a800d54067802a0824590c648a0605ef816a4187405d94f0b815990840097642b9023782c34100109028515462f2b7a9086a04360437021bc0e6c0e475507a29e81374066a55008cd6828aab7145bca89ba133ca8808200214590b788c5f47ffa1e7814f40b1e15cb8aeec0a9aa0320533829980f3885c04f2901750541eaa11443f811080d682a9f040721b880e2a2c02063d2a4a414ae85061e5f048147ffa21e8537c89164673a2c793fc4170114cc5eca0800851547ff020393d828cba432f224ec129e0cbb065f019a819be0cf7034281a3819ec06961633226dc09b80518051b828ec0898079507930b6703c8c317d0e2a0e37166f8c7a87730b665162eb1820f18051645bd2b5dc0f2c879016c3a14a41c8c07440787a3c580f1ca86742b801784177e1240171d2d7c078b01d1016f48e4603c7215c027c412400ec288b385c74145912ae2785168b215c03b4c15840f2c8482428b2b42c5aac85290293027dc13ec04f9076321e210f128e4603a203c3d0f200f16046b87fc40942847a424aa16a008b8046005bb23c790df485a606b30365849d4120916f4ad1603c80b5110bc20bbf072301d101e1e8f0e478b02e39218a1ff1037f22ddd4fb4125608028482569b2116809240e8e43a329fd052028b76435a016a01b0e2c8809430f160200a120916f4ad27421d01c950e48a4405480a47280d6806fe03888b464316c41c90d6806fe0388818b51e1e848245bd27fc4092a8f0e53fa02ddd169c2c730ec708fc45c7414590a4a0a4f04ab0255c4efc2d07076b81c781cfe23df1d8f0571072301e401e2cb4120a2c895713bf0766828b2b37859aeacfc44fb813e41d8cac670f130482428b22de959ca85e105df82fec0e880f0f478722e391bf486fe435881ad01b4e06e006c7841f1092a8508052ba13544cbc1d101e1e8f0e5441a1ad01b0eb26e187c76ae0a2c85250527814a412ac095713bf0ec68787ab3340f1a9f584240a3ffd127c0a7a13f0854d95d4078d8200a12090a2c8b7a43a203c390f1aaca242f0817f0177e0bfb05c7237e91bf686fe4358835980d6806cd06d3838bc1b3e0dae06c781255141c04cc56550a7dd169c124e4324a20dc139c25ba080285164523827d809f209b644b72203c25f41459593c89f7058f0ec696418a20d0d6806fe0388818b90c5a8c0f0fac22de908d4046c0763223f908b82c8b05c72188408e01e26171e0c2604b3a9f58200a120908b208fe02360e7f862fa1b091b0e86c5435881ad01adc0dfa0713837d80e142a9f07130a52954cc38994a54aa7d4b94317d0e108709470b21ac41acc06b5071381bd81b8c0df7160f0c7a846b9f588ca28b0a43b702c5f458b8a83150de1e5a0f2a0f26072301d1162d4b04c74fc3b980f182c43150623c5858a087ea43eaa15c045ba76260f2c85165625a255c4f0a3b1a0f1c8570162324f882480723a2f7812400bada7f9828b213c80a520796550621e401e2cb0ee2fb81f3658728bc652bd0f0f5433878e82de231791ffe85e902f5017010c64854102f8056682de22eb82a74a1380b48858c3ea70cba465fa32ec0cc0066a033a850243c3ea37a0b182a7e0ffc2c130fa10516462fa3ffd0ab00a2606530187814ae85b95508828385a7c158430165ec218be861011f92a1182ec054e828aa253c3c3e9ec10673a19d119760cbe0335019a4088aa83e0a2c851205132a988200212050a2a8fff43472347d0d20a87b465d819800cc40a3b065d0335c0ce4047c55d1a2039093c043c541f07fe07ff0606457cc3f5a14f6a2e20a2c8ffe032e032d83f643ff857bc07ec42cb0fbf87ff02cb80b323eea1ffe868e468f232ec197c1006434a010f014ce2aee101c8a670a9b040042de23ffd153e8a9e45338a3d9101c8bae065d232fd1976066006a70355835be18a61ffe8532141a0a9f87ffa9f842a7410011ffe868e468fa1a41197606600331032e819ce0cd70339011f15756080e53e62ba38240aae987ffc29ed49f49f8151662a7a088408d60902aa0f8200212050d1c8690465d8198819740ce7033902039122c88ba11f50d3b434f234f91976066006638337c0cea0cc6023e223e9080084814236011b8122c88ba101d0b7a42b8818010c02855642fb1369828b2a85055fa2b70450f8144815fcaa6e0800848142de210d4086c0e760c0d2a0f865d8339cf0fc10050904851645bd2295d55fe8bde02fb02e39171e2b5b1533a125509340a0e047f2120109800426023b012f84d7c12090a2c891714a98a9f8188c2b0704d7a1301099204c802828180509c0056c09f60ace811feaac0047f2129910ae046942d401e350ae80e87090b03c7c0f28079643c4a48843c74100509048fff42ac02398128e041242dca2d3d0a7208ce05d3a1201181e085703c6a3c7c1d0e077203c503c5c08008481558da10d4086c0736073b01cb91cf6a837541f079403c901e590f1c85155587a28ec0f128a7a02c70187023e42a7a0b78a9c702e021e25186e058e14f689fbd4404ac1111cc08e7097d04014225023fd5580084e10cf0bfe48fe04da8200a120908942af60224a10490944ab0208028425021408ff824121128122e04a202520111855502ae6435881ae00d8408ff556008678200a145916f48fff42ac01ac01bbc0dfa038d0104915ce06565560236191b0e8d66035a01bc80dec07040371037d80e140a5742dca2ff9169e88ce1563a2e78173e2bee16f48fff42ac02e390bdc8bbb026491fa94e1840185bd23ffd0ab00b9e030902ff90e128e1646b301ad40dec0df705a785b987ffa15600d8406f5037c8387c11fc85b9431722bd85a7c10050dac8dae4358835980d8406b2047fa9a3447f41b481b5e06e203852a4c8713a42dd54b4aa5c63d41be15234aa28317412090e288e2e46b3035b80d800def03648a9c516cc0495449b05b985bd2317d183e06450322016e517fc8b6642fb037bd171c8d661bf70e27438a21c550d620d66035a035ec0d840e1f06cf81c381ace06fe54c90401447f21201084c11e21bdc8def4358835980df21a9d0b73048245b30a93424ac12090a2c8b7a462fa18b90c5aaa25151802e39183e0b9e063d29a801c4e8714424aa1ac41acc06e0037c837bc14ae8b66024e05b9828b22fbc144c2a1645ff247f052bc2d994b9412090a2c8c5f452ba2838141e0505024aa31e909c005b105f787780094c89b6447304be87ffa14c80b18054e48fd8584824121459122e051215122239c11cc2a250312212f817de26da49362dea08028b7a447fa23f9105e04124427026d90bec0b8e550883098234c18b90c8c295e53e6145a126c23fa0ae21245435a28c085bd21bf902bc145508a48a3f08a30ffe0f23050814af048154e0a1979197e8cbe0330033d80cea1f58122d0cbb065f01a540d5406810563aa5940b5218ca53a0a7060e4440560a2c86e2508504e60f11059035cf0bef051304da82210221cf60c15390ab415920a2a8521028f0787d3bf0313a080085154254014703c3e8ce7433aa19d9197606600331019a80d00068e065f833fc5382097f0229278a1098aa980420a829ec2a7432e9197e8cbb0330019a80cea1e1f114d0cc7066329c187ffa75fd0878087a3b4308ff441788fe8200210b410bc203a1ffe887b03cd1ec182412317d0ae21066487089f6016ec8b77437f216b816bc06b4024aa1c549ecc10010b788b7a462f2317d0ffc0fff4407210c10cbc8cbf4663232f80cc00cc7034b01a901aac0d3e02e022e3c182e062a462722a58185e061a05f3818c90acc8c7b02f4016a0190e85a102dca1be50d620dfa071381c68171c8c7a42fb065682f4063282de2339d0cea8676465d819800cc40680034f033fc529e170224a805c042f484c682412145918be8d8f06fb01c540b728c7a45a70432d0a241256110e0b570acd051547ffa281c0bd4263a0a2a8fff45031f8c83c6a1e390ae017bc09201d7482b8016b42f78124035ad05e9092784c6828b2144808e80b5e094d097f07ffa17a40964131a0ae2a0aa16f48c5f4316a18b90c400c3e134a0b8e862fa18b50b100c3e09ec85b9829f28f682412145918be8fff42ac0a4c1122e0512052ba283c169e0c7a42d885ba82412317d20f88495463302d3816cc16ea09028cba465fa32ec0cc00cdf033a823e91176245a0cd48cd7465d819801a7606aa06a79df9874fa166073fc10010902a9070228a19a919ae8cbb0330032e819ce06710407211f111f4846c045d0916820023ffd08781ec14407211b13e5c317d0e14071503002180517de6cb60ed085961f2f051542de2a3347ffc14550b788c5e47ffaa1000b808a66054fa1a390d20a87b465d819880a4006aa0354018a90c528608030c863282fc015c03004265909ac2ffa3d8211520a2aa2f31fff064518f50b7a437f01c44171c86200c5b051547ffa26e810f605e9022a219a9518a335a1374087b0ebf811510b80866a466b217a419760cbe033f01a0412fea0da5112145a080085bc47ffa32e81a76080e429b05c082de23ffd14cc054a029f289b829f28408240a12090a2c8c5f46c7836bc0dc4070a038a8a20c3eac0451448b221fc092c049542890295d141e0c7a45f782ff90992136a508017021ffe8595059783be90a643bda422c2168509c2498c388c3ff80f8807e143e6a1fa90ae2811e1cae27b50f950df6510f284e0c650b7645bba41c90a24a07210ee1ec1449da86487ffa9f3908a8843c3b5508be138f0fff43472347d1976066006738335c4f9c04544453a4a8010f47a7a0b327e4a0d6206b0082505f802b805698328863285c7215c0be8c15c00bf017bc0c010516436a81b880e14107c42f68283c132e8bfe426b0a5785bd2387d0e2286b1035a037e80e140b8e42fb0bfe87ffa16880c1a321e18bc8fff42af2190455dc3ffd08780a670228a41f82a74159115fe05d608490a574289107c820023ffd1a768d3e465d8331c0d1c0cc63e870a67101d058e4fdf0fff443d898e82de21a390d208cbb0331034ec0d50062a4314a3058903c120918be924548708419922d286b405bba2dd9128e0d8f038a848910caa411e219685b1244905165405a76f90a2012640e2304824922a2f1821c206b405bba2dd920e484a502d890cb862fa76f90e2286b406fb01c2816ee91fe16ed0495421f0412828b25f442faa17bc13fca14a83bc493f22ec5105436670cbb066f9620837ca9f506fbc37dd472210c5435a838591f8c19a919ae8cbb0330034ec1a3e9f821ffc0fff434a01a700b482aee183c18aa10f62f5a268e4316156c2b1e0b788fff454f22a7d14f6479609c013ba0d680b4e20f90d8f4fed21ad00dfc419a0d6206b506fd0389c1c2c10663fa304814fdd0fff821e1f56865d2575023e410011ffea7bb4299078850878087a0edc09e55101c8cd7429f019801a3e99f21ffea7b813461e2187ffa299cf2ec80c878f4317d1efc9dc105e302a9d0dd086e9435881ad01c4e0df60385041c916ec8b774300a16c493a43ffd0ad8056d02b703df9178c618209048516462fa1b181c4e049545138c7a82b805ef0300c3ffd08a888a7421e1e28828b2317d1c3e8711435881ad01c4e06e2219b062e4324a1c411acc1c620a2c85250527814a40954095603c60120516f48c5e47ffa15604e448b36059b8167016740b3b073301d541df607b503e101f880fcc1de243632363d0d9086b1035a01ad40dc8070806ef81bf80dd80aaf03fa29d0d165e059505b7816d00b6c07cc457303edd1fde8fee42b701fd90a640ffb03faa3fe80ff80ff707fb01fe80ff207f807f3a14e90bc20b9f0c030fff539e83ce94e6c856c02b72002939ca2efc47b085b54a430b7a45c72178537dc14550b788b7a47ffa26e810f6045443352335919760cbe069d81a50157c8bcf02f4817010ba80b8e42f0a6cb85bd293190ad8057005b7816d40ae20b6e138321784177e0b8e46fd21bf90d6206b4037201bc41b1e0e46078b09b75383c10051ffe8558057d26ba057bc1f35291c98144c34a686537a09bdc4df426fe078b26fb821a038e80e409ba64dde2dea0e64075403bf26e9822a81c700e849ba616f48e5603a683d7c1f0c1de246c7a1ad00dfc0b8e42f626a0878b0391816f4a6d005c7237e90dfc86b1035a01b900de20d8f136d81e40ef14100509048fff42ac01164116e0409053b015f04d1e8591446905ec136529b211d2c07b413501de283ea89a81349c120918bea6b2459f89b090c2499f616f48fff42ac011280c5c871046b3035dc0da806f2132281f7115ee8ba6029c821f82664317d4d4026a103172387d0e2087114358835980d6806d1071381c604d10870a032489a48260c18493484317d0d8c86c94358835b80e100e1f071702ff90c5c862d43290307c63d41f54fedc2ff917de31ea4c8a07dc07531de284178412821e021e83c601e28114f0d77036a253f878b014551ffea670439901d500efc0f8613310f3b932287dc87ffa16440a6415364cbe3ffe0802858942c52215854743ffd0a620532057b87dc828aa3ffd4cba062d470fa1ac40d8c0e460ef1211540e38074203a681d191374087b022a22c7845e896860a2a8b7a462fa3ffd4c900b8e5225837e90dfc86b1035a01c201c3e0d8f038a82ff90c5c8652063d218400c2298ce4c8886b103631fcc82c8a032828aa2de918be8fff43840387c0c5c8b9e061301848183e0bfe4329031e91c5c8d6e0364898a43bc48434071d01c800e500e56039221c994c3e1cc20a2a8fff422a81c700e840e9603a681d191d1e8ea644dd021ec09ea050002c8a35685bd2317d0f6207cd1291a1b191b1e86c9435881ad01adc0708070f81bf81c5c062e4316a2e39173c0c1f12180bfe85bd2317d0ba805c112d0096c84be007cd1291a1b190d9286b106b701c201c3e0e2e0317218b5176c061e12e40bfe828aa16f11ffea5e312ec210d01c7407200394039581cde073c12d30724828aa16f11ffe873203aa01df80f680f8607e383f3c4b4c3cee16f48c5f52de22ed80c3c25c70ef121b190d9286b106b701c201c3e0e2e05ff218b90c8831ea0a2a85bc47ffa11540e380742074b01d340eb4075e12d307468200a12090c5a8e1f435881b183bc48459045b81025270c14550b788fff427e0393c0e940eef07af81ec50f7007bc03cca26e810f61d7f02e022998163c788609048515462fa13080f202538427e027fc1c9e072903a503a5c1dde0f5f03d8a1ee00f780f6652c5a1884499c1eb608008401428aa16f11ffe85580225018b51c3e87104358835980d6006bc036b038181aee06d4037281bc84a7e8bf612ab821f808248a760ec8a107849a4095f03d021370088817330453a75fc0cd48cd642e0232ec197c0a66065d01994101c8416422e022fc117c0f6743d52309c2bf410010802851542de23ffd0894080f04130112409b407a0426e01110114e866a466ba32ec0cc00cba069d8347c101c85c0429f12268200a3ffd0ab0044a04cba2659083421fa0802848252908948d4a268438021d039794a4c062d470fa1c410d620d66071381c680da824d7132f051543108933872743a7c0e5a778a16f486c646c721b250d620d6606b701c201c3e0e360717018b549ae0bb617fd0401424122de918be8fff42ac093dd0d6206e4037881c201c3e062d45db0187817fc85ed063d238b91adc06c90ef121164116e0409053b02c780af888d20802848245bd2317d0d8c0e27038d0778908b208b702048935c49c28bb6030f02ff918f48709458f03598446886f22f4f0fff42ac018b50e208d66058f01b940de42234453b057c862fa2fd80bda0c7a430f06568200a25e8136c8429177d0b1e053d0237813ce047c4339219880d202a7a0802848245bd23ffd4338854902b708b3046880f161226210e84904249942ea0170447d0a4ac4ec4a1be51bee86b1035a81b441c2c1f930983040145bd2112847b0a3f1420601c210e1486b1035a01af00da206d60388811240982862d42fb02eec4db4100516f48fff42ac011284736a36b51c8876390bd81d890384a1c2947b08d66035a010241aee06d40388821f8099885d20c5d0401424122de918be8fff42ac011280bc20bbf05c7243141bf48dfb437f276240d620d66035a035d80d9a0da706db01c201af40d9f06d7036ec1b1e06d2038a87789098084c1422c81168116c04090206021f80892245305ffa133117de096e463d218442744317d0bf405ed04db231e9097c8c3f2d030e46482f0b7a462fa3ffd0ab00b8e46fd21ac41c0e0e1f02f72191031742de918bea4251217876380c00860145c7217b41bf486fe435881ad01c3e07150316a194863d42de90e1087094358835981bf406d405c7213290ba0265e18bea3f1438421c250e1486b106b301ad01c4e06d403888265d0c5a85ed47e50b7a51cf217500b820bbf11f4290253b128df646fba1ad00d6a0711070b23468200a317d1ffe8558022508f61081223f1438421c250e1486b106b301ad01c4e0d77036a01c4410fc062e4316a265d0c88061e18f50b7a462fa18010c0285f405db017b40c5aa05f18f523de11f208f650e388f620a2a84dc04dd01d181e5c9ff13bc50c5f47ffa15600c6a11d23b1323d30ef121b190d620708070f9ff98200a12090b788fff422a81168116e0742074b01d340eb4075e03a3221ec08a89d7f066b21701197c0a6602f481a500ac085a111d6018010e10870a470b21ac40d6806b506f701c441bee062d42dc218780c402d9a16f485f405db82ed80c5a8e1f4388a1ac40d680de706f7037d8162c0b660b710b7a51b708d740a2aa36b45c788e443b1222470ef121c700e8c89ba47150b7a46fb237dd0d6806b503888385916841005090485bc47ffa891c3bc48455022c822dc0e840e9603a681d680ebc075143a3284e110f6205d022a275fc1d4c8cd742e0216440a640660053d9de591af08dad46968d560802848245bd22e39218a0dfa4ec481ac4448e07080ef121164116e84e216f485e105c7243140dfc9d89035a0363cfe647b1422a43ffd0ab0044a0ec7217b00e128d6606bb81b5010fc265e3b1c85ec025a81c25248c265a0c008bb60c5b0482428aa2de918be8fff42ac08b743b1222fd42e082efc0bea22ce438421c250e1486b106b301ad00d8c06d1036b037580dda0e2706bb81b380da807110317218b50c3c0bbb05dd0188446020aaf056b221fc462289ff03d6a1360163c09e7046f01e8108f884dc0338a46d8453c100518be8fff42ac0112818f49de24322018440812040c043f0526d2fc2896e026604c08200a12090872087615ad0b7a517aa1784171c86fe435a0363c1e2c7f321e2c8bc614ce794a1374087b3c430b7a462fa3ffd0ab022de438421c250e14a05d0358835980d680dfa071381bd80e220b8e43172307cbc1481c062fc2de90df28df646fba1ac40d6806b506fd01c441c2c22ce05c7217840c5c8b9e0c030bbf02fa8600858b81654164e05b403c802de9452a85e105df82e391bf686fe46b301ad01b9e06ee06c78375c455e223411270778909f80e4f03a503bbc1ebe0f6750190f668200a1209454622a8421c821d8102e47ce1ffe85580557887ed0bf089ce1ffe8558027e0393c0e52074a077783d7c1ece8aaf0299089cd44f405f80f410482462fa3ffd0ab0225c427e027fc1c9e072903a503bbc1ebe0f675019014c81ecca26f113d01e810bf00600438421ac41b9c0dd6037682abd139c14551ffe84dc0f10a7a6810f41e30366d0401456ba15a508522a3e08028b7a47ffa1560089405f5030021c210d6206bc036b037580dda0aaf056ba15a5085205de026c044885bd288b44468224e0ef121b19448e86b103840387c0c0085f405db062d4316410d01c7407200394039580e60a0321cbd0b7a462fa1b191b1c8d8f4fed01ac41acc06b403840387c1c1c06fe0300218050bf28b8e45cf01948316411540e380742074b01d340ea2a0321d4d040147ffa15600894056110e7887a8442e8708435881af00d8c0dce06eb01bb43bc48aaf020608745151e044842fc05698200a120918be860042fc02fb843f616880c3e031e91c4e8714471721ac41acc0d6e070f8367c1b76070e0364818b10c489de2422d022d80818097b09dd040147ffa156008940dfb437f235980d680d7a06e781bb81b1e0dd70ef122abc0818044823e704014241214551ffe8434021c821d81c7407200394039581cde073c040b81cc10a6421d1435881c200c0085f80392a13703c42887a396d0dce037691f38200a120916f485c102fa818010e108709438521ac41acc06b4035e01b180da206d606eb01bb41c4e071a06bb81b380da8071110da210e410ec2b5e08028b7a462fa3ffd0ab0044a0ef122abc0812040c02b4a2b5d10fc0bba02ef011210cac062c426c231e90c2204c04322025b8266486550868071c072781cc80e588b2f40050401424127a5c408e20bf45e30855d124e0e3a039401020102e218542b0882f10b1a80d216f4844a10bca170441fa060045db0839d0c5a8712435a81ae843342de942d08e1f4388a1c490d6206b4035a837381bf4070a037502e390c028b9f0553a2bf82a442de918be862e4316a85840c00a1310c030b7a438421c2940ba06b1035a037381bf406e9109e8b8e8200a120916f4a0c742b0883a108b2045a045b812480812040c108b084e10e10870a502e81ac40d680dce06fd01ba40e220b8e4317218b50ba20c1f0553a8381187c152216f48c5f430021805425c062e4316a2e780c8806522f1b0b7a462fa3ffd0ab00e1f438821c450d620d66035a037e80e0c0e27037901bd81bec0b8e4fcc02f5c173c0b9f02fca2bec0ca880ce16f485c1107e818010c0285f405db82ed80c5a8e1f438821c450d620d66035a0379c1bdc0dfa071381c101bec0b160fd582d98300216e216f48c5f47ffa15600e108709438521ac41acc06b4071381b940dd207110317218b50c3c0bba063d22a9d0c2029de1e2c800a16f48bb705db015550c5a86ea435a871285bd23ffd0ab007084384a1c291c2c86b106b301ad00d6a0dee06fd01bd80dd2071106fb82d3c0c5c862d42dc22d990c400b0e0bcd0b8e905e2163441822002427e01d2901a411541d2c80d20f620e9f0396a002903e882dd178c07b1074fa00282412317d410e89ff074b81ec50c6c0f6747b3282a940ba85f502a2966187ffa15600c00860142fa882610d620d7603668369c0dd00e07070f818b90c240c2702f7259b09d9c100516f486b006ef037e8171c8a6f0309018b90e20871246b301ad40de406ea02ab26720553c1005089420024204810301d3e8751475325ea42f1281c60802848242250249c081008170396a1cc11cbc97a90bc482f1810cc81520c02a0684b44219101bf4a05e0c5d05f502a28ad685bd2317d0c00860145f705e45173c0c7a43172389d0d62387e16f48708438521ac40d680dfa038882e390c2418ba16f4855642aaa29bc0a8a17a605c725e4423a837ea1ffe8558037a81be5019c2de90f9a9d8945e301be51bec8df7435881ad00d6a0dfa0388838580c5c862d430021805173c0bb6171d0f1640530b4f0b71051547ffa15b43f368a37051d87fa508d8046e3e71051547ffa7fd04038856d100f880090e84074d0fce0e8e828aa1c9509b87fae0a2aa0034390039581cde072d472f21c95178c04dc10052279c09ea0e4e4393276f91c3e97870e2320050f7b87a683d381e09366d04004f8d048183a2077890d8c8d8f435881ad00e100e1f037f06b1c18be86004317218b50ca462d6099a7f3e08029fb309050b7a46c7a7f690d6805e105df958f839003958fcdc12050a2a8518051b828ec08f88cdf4338232ec197c0ce7033d019e03eb07a1a0ea2778a0d8c8d8f4364a1ac40d680d6e038401bf81c5c06004fcc06018fe627f281e2e7f060e880e463bc506c646c7a1b250d6206b406b701c200dfc0e2e3f57051547ffa7ed90ada0f0e43b9026e8fcdc1151114e887a044389168200a12093f5a8439021d01cb51cbc85f8094884da83c6a5f3c3c742de918be9d8e05c7248800c00860142fa1b2d8200212050a2a846c023707ce1140c7c5a09b81e9a0ed507a70f3d42de918be8bef02fb05a1063d417d8300414553e488a3f051b828ec3f103b1a168c0462093105b004478ad78240a3ffd3ee68740077701e15165e059503bd21df10adc085f0299065190cc00675033c8785c122c846c0f21047c8200212051ffe9f63422b022b81d7e9e56447ba2cbc0ce48e9e4331015b810be05323c811f410fa8a7d7d10be7a7e08f88672433101a403ea67a7e0fa48b2f1fcd088702d504a187ffa15b4110e11461ffe856e3b01040047ffa7cf90adc085f023e2337d0ce48cbb0331032e80d200a9e453f8203914ce2a7e08d8046e0f9c9e548f9d83e990b283efe165e05951f2f078a0200212053e56080e4217022fc11f48cdf4338232ec197c0ce7033c1e868240a32e9197e8cbb0330033bc0cea7a1a3cce7a7e0d608d67435b21ac40d680d6e038401c541bfe5d8a08d8046e0f6087c38122c8ce7433aa32ec0cc00cdf065f877ec47d410010a2a85bc43ff03ffd168c045e0f5a26a6c11f48cbb0338232e80d220cbe0407278640cca0678034a01a641a8c05353da504004240a14550b7887fe07ffa11f119be86704338a32ec197c0660065d0339c0cf4067e034101a441a8e0665033c01a500d320d46066b878643d980450422082218101c8916429a822fc168c1a9b0f0ba1059157e8579428202e5c5eb412051ffe887a043d81134122c897e3d790cd64f04a32f80cf0785e0800848147ffa10f010f440420a2a85bc43ff01430134e84a14268a2d58f504145519be0cef047d228d8f0bc12050a2a85bc43ff03ffd112c0886048b22d183c2e8abe455da28180a0805c917ad05d617cd1e970f2d04004b388481820027a147ffc12050a2a9e961fff0b2f0f1b043c045f811510cd48cd6466ba32ec197c06600673819e00ce208f6447d211b0146c1e17122d087a022f011510cd48cd7465d81980197406710407211b847b412050a2a89164f14011b00b5408a743352782519760a2f033d04a182002120508d8083f252d07fe03e822cbc3f8c3ffd0adc078a028aa3ffd3c400ec64254879250a6479521ffe877c07d3a794808a888a7443d1e28875fa16543a941e590b2a3c7a0800866a466ba32ec0cc00cba068f8203914fe2a7a0ee404004240a78fd08ac08ae047b219c90cc40690153f040047ffa78850878087a0f180229d3c6a080e4f130cba8240a29fc0880054d4c7f89168200219a919ae8cbb0330032e81a3e1e22101d04004edc1da2865d81a3854fc32ec0d1c153614fe15363290115210be3b1a09029d760a2b0ec642cc879683b5216647dfc16f13530317a1ffe887a05a30117824c4203919748cbf4663232ec0cc00cc706a7035581a7c77e60800848143352335d19760660065d0339c0ce20916423e223e911ac77ee0adc77de117e203a14f4779635be6b9e27ca339e08a88cd743300347c153c8a7e246704014ef4a23f9105e08cf020921380109c13ba090488ff42402239c80b4347c2a6c15b40888229e09049dc20a2d0482428b2317d141c0a0f024aa31e9187e0bef032b2251cb40c12050a2a85bc43ff0199819ce067a034a8351c122c894f02d50237c094285664212214380bac2f9e0c242e3a0954763e1ffc0f7e42b887c5862fa18b50c5c8c3f0310860b0c0dc12050a2a8cba465fa32ec0cc0066a033a82459129e0887114f0ffe0c0587d685f7865682002339d0cea8cbb0330019a8197e08a74221080e8200212050a2a8d3b434f234f9197606600663819a80cea0cc6048b22039129e0440114f04824ec60c5f84ab049582f601784300c27ec13fe04ca0f330482462fa1678167c16e238c00bff4300a17e00bc21ea20a642a7e09028515469da1a79197606600335019d408a8894f025409168200214551ffc0fff4e7c210b410bc080e465d21979197e8cc6465d832f80cc00cc7033501a000d140d27069b8353819ec0cfb068301a900cea0cfe0349035581a7c0aae03ca074d838001c0244bf82f3c3a8e887b04c721579157c8a0605039b4482de22de91ffe9c6005c7217500bea05c04300229980bb40aba4787216840bda0b77485b96308240a14550b788c5e43ff03ffd3a42887a043d82278112c091644bf0143009a289a742eb02f9909788c9f244b15d50a2d0481428aa145939f60916424b012a03a261d024294074543a201e5a358c9b1836250b7a4e88072e03cb416f118bc8fff4d6f86bc015768abe453302a5c0b8086294315218600c8018ca1ffe86004300a2fb80bea0bcf0bd899c3828aa253c110c229a0f28051542de22de91ffe9c810e47272ed0b421cd24254021e808a894df43352335914cc0532065d832f80d220d3b034a02ab80b808abe42ea02f3c171c9cd80300a17843cb414590a500796478f217840c246b1a0800848142de23ffd396c14df4533829983978866a465d832e80ccc0ce7069d82039122c85c0422081500097208df0849164308a50b7a43cb262dd177e05e1171d04004240a14550b788fff421e021ec39388cbb033501a3828121b364b21824590a320674433aa19d9197c0660033103418197e069e067f9b898200212050a2a8cba0673819e80cfc068206a382039122c844104a781430da1c2de91ffe9c000e0122f3c383c1c5b443d87180171c85f5030022efc3cb42de91ffe9bfe0e0007009179e1c1e0e2da21ec38c00b8e42ea017d40c0085da0787217b42c6086b102c701be424668b774ced81a391a3c85a1078f232ec197c0532034881a5099542de90b9c05ec0300217e0797412050a2a85bc45bd23ffd387c8cbb033501a001a4e045444a781470122c8675433b219800cc4069e067f8349812fe0aae04c70157914cc05c042ea0707c5c7412050a2a85bc45bd231791ffc0fff4673819f80d220d3b048b225fc155c094f022a23359197c0681034a01a70157c855e4533014c80b8085a442ea03218171c898e02f60f0e828aa16f116f48c5e47ffa12a010f4045443352335919760cbe0348834ec0d540694055702af90abc85a105a3829980c6485c0432501750338685ce171d0bff42fc0f0f828b226ec787c14550a2c8c5e47ffa6ed109bc0f0e443d86f8909500a06022a219a919ac866c465d832f80cc40691035501a501a2e0aae0d6f8148935e0050d0c020abe8240a14550b788fff4de102459129e08860a04a14300cd48cd64336232ec197c0662034101a441a7606aa034a01a701a2e0aae0d6f814893694898702f481345134e85d60b810c5e47ff03ffd19ce8676465d819880cd4068e0693834dc1a4c045245571b968240a145518bc8ffe07ffa6e11129e04a8028c8245919ce8674433aa19d919760cbe0330019880cd4068e0693834dc1a0c0cbf034f033fc1a4c0aae0dc7a225c2c868a670a6fa15790c8205a442c80a9f8200216f11ffe8452421e021ec101c897e0268a12e4108e489e080085bc47ffa6da910f4045443352335d0cd88cbb03300198819740d3b03550347c1a2e1adf0d780537d14ce0a660407217010a80058e153d0481428aa6cd90cd48cd64336232ec197c06620673819e80cfc068203488351c0d540694034e0345c122c8aae0d6f822180a1805224da186d29179e0bff45ef0269d130e25fa18bc8ffe07ffa47b90abc8c86029905a48200231790ffc0fff443d85ccd12fc04d144d3a12e408440be6464f84a187ffa229d2468590e0a2c9b2c429401e3520cc16882ba705ed18f51af143c6a145916f48c5f483306c3130f898b74d8c013780c8a0b7645af831e91c4e86b1070386bec3002504a0a2c8c5f4c3e262dd09bc064535f30c5f45bba2dd933b6064502d81440828b22de918be90660cd4a61f10c8a04de0d7c82dd933b60b5f063d2389d0d620e17030b22e780ba2580218be86f9437d21ac41acc0e2703820608c63d46af03c6c12050a2a8c5e47ffa2d1c125e063242868522820e0a7682de231790c548629460b018240b8086180c6505154bee8c5e862fa37590dd886b1035a81be40e2c4d520a2c8b7a44dd817e017fe86004b3da17380bb42e3a0a2a8fff443d01404168c08c6093105e1244118b7431721c410e228d66035a037d816ec8b5f02d81a9d828b22de9247010660822a215c33dc1a3705bba2dd90b4205a805af816b40b601a6a42fa82b38159e0b8e4553a67c40a620b9f029c01805149c1a780d40818b835206a5e090494a018bf0515450301178c1841794557414551e3c8ec643cb21e210952058d2c970482462fa6a21169c0936063d213a530c2389e09048495436321ac41af60db6023404e9870fa1c410d620d66036301bb41c4e0701038c1a0382412145518be8ec6427a827b80f1087964317260b01c3e8c7a435882d38bdac10050904851645bd2317d0bfc8600464701490149c09bb026f031e928808e27438a21c55126c06b106b301ad01b6c0e07070f81b001b3e0dbb036c860050c5c05c10cf882e7c09d20aa74270014f0109e08ee04bd813b80f2c85154d1ea13d83c4414551e3c8ec643c4a1648095259fe08028482428b22de918be8fff42ac011280df286fa4c3b81ac41acc06bc0363036780db00dba06eb01bb40e1a0e27038d036dc0e020718055785d890a480a4e04dd8680c0bfc99b54212811210944041242d801060105e167b4274815100a8a04e005c7225ec09dc0bd706238195863d4100509048b7a462fa2fb80bea0bf7063d22e3933588b4e024aa16c033e20ba742a8814e02c8815aa08028b7a420c1767828b2317d33b686f9437d21ac41acc0e27038c05d89149c09bb026f0677117dc0bf7063d261b8324c67602ff42ddd16ec8b5f30dd040145bd23ffd0ab006f9437d266cd0d620d6602d2837780de4070402f7258c1173e084f02a20104915ce082f15f70482428b22de918be968805c7231e9268e0e2e45bba35b80954095603648495856b21514a7ec66c10b6019ae2cf710454b8ea15100aa2619e18be85fe4324975e8200a145916f48c5f47ffa156008940c0f0773061f1136e052a0292029380a5009bb026f02ddd0df286fa46fb21ac41acc06b406bf81b180db00dce06eb01bb40e1a0e27035f036580e0806b906c382abc30460c7a4322017f90bea0b8e45c7818540c2805d10270065a9247010454553a151810cc856802a2020b8105e0c46049d0599011de611a3282849603c4264940f1a8fff42b701c880800851547ffa1e591e3c8f17078f83c391d0e07720787a16400a64087b0ca5210b410bc080e480aa32e9129e0886065d819a84534648d28128cd743300347c54fc3ffd08a89409043d9244824121455092a893b02d8063a4326a077143b221da11c7604f6325f04014c98023f911fe882f08d319280905048247ffa15b8324688570763223fd094408e6023a11f3828aa13d83cb4641c32240f1e4240a3ffd0a640f17078f81e281e1c87920787a21ec08a894df433522d1890d410010902851547ffa1158115e0745443d8140008a891c509cb05154254014841d0e0f1e43b903ffd0a6463fa242e339e1e2e048142de21e591e3e078a03ca01e480b2009164673a19d5197606600347035380d3c054d4627a2eb82e0432ec3354145509520788428aa13d41e3c846003910637d10be63721ffe8f36443d98bf8200212051ffe856e02990164411f48cdf4338219c50ce48cbb065f019800cc40699066b81a400af08579422a2229d0a9a845805a3010f010f604210773900683cb23ffd0b24078d42b70217c08a891f911f518ac0773189e82412145918be852a0255025580c028495432213f3828b22fb816be060042dc214a009bc06fa46fb235980d68070403888608c317412090a2c98880c4982ddd0a5204aa04ab018b9092a90b81c3f0516462fa1be51bec86b1035a0389c0e220c7a4317214a0b444145916f48c5f4c3e214a816ee86f943588389c18f48644060f941085bd218010c02968805cf1791828b21be51bec86b1035a0389c0e2217624294062e82d28145918be93f8463d212a80b60546e0df286fa4358835981bbc06f2239706b11b6d040145bd2297814be0e5707bf21f100f8097d5154f0482428b2317d13f609fe03d523ded1ece89f606138273d0c5c8db746b30710828b213e413ec1ea60904851645bd25ef02fa20b8e4c1da14a80954176249f9049582412145916ee86f949a3a1ac40a4806c606cb812550b60129a11f484984338232f833c42de91c4e8715435881ad01c3e06fe0317230985c742de918be8fff42ac0319817dc05fe45cf05ee83088c7a8b3985c0828b21ff80cb80cb70fe30ffe0c0801db10f9c859a0fd9180d42cc02cbc3b8c1da10b323e9a0ffc180703e8215c07cb41ff80ae20ade0fb105ea0c650aee14dd05e9131f0c5f47ffa1560191c17ba18be8fff42ac031980ca846d618be86f9038405d1416ec8600432a017e518f48e0e46b307148240a14550cd48cd6465d832f819ce067e03408245912fe0a06131d0600426c21c210d621b5a195c4fa60a2a85610bda226dc09b8078c077317cf8241214590dd097b82eb704824be085168241214590ffc07900787a3c581e4c079503a203c9d0bf017bc0300241990dfc9240435a012a812ac4fa209048516438424f890d6204aa04ab01b1824ac1e401e2c5ec20bd2157a0b422afa0a2c975d4295012a812ae095603a2177f837425e1c374c184057d42de918be854505c7243141bf486b10384018010c028acf064705b882e88aa785bd25e440c0087084358837e82c608545171d0b7a462fa2fb80bea0c7a45c721c550d681bfa0d7086b9435881ad01bf40e2703851762863d22d3c16be16e20904849543632363d0d9286b1035a035b80d7006e8038401bf81c5c1770077317688200a2de908940a5e052f82058081a08660aa917642c3f0ba6020921518553c42f00f2a0c5f4833018012d100bee18f50f2603c617598b93956d87138c7a862fa1ff82d068c67063d85d2910ae0f274ba683b980e881727208b174b0773106683a21240839103c5c2e760ee603a21740862fa1be40e100b774647060183ff0490027c4172a0b44161f828b229380a500ee603b9172f835a837dc5bbc47e422a410011ffe843c043d165083ff01d10248013e20b94a4198793c1ff82e1e3c9e090486e84374a1ac40d6806c606fb02ddd16ec8b4e2c8b040147ffa15600df28df6435881ad01bac06ed037482abc15ac9628421294aa828aa145916f48c5f47ffa26ec09bc118e03c903c7c0f280ec64787212a410f6045443352335919760cbe034881a50155c16ec02ff22f3c17ae0c8e02af22e3916ee853102a2837d929fc2a9e17bc07fe0920041501e4e84004240a14550a2c85bc45bd231791ffe89bb026f046380bea0bf70787a3c391d0e0f1f03c503b19171c887b025482e3c08a8866a466b232ec197c0cba067381a081a7606aa0357019e00b808632428685ac0299404d4448b21104140c080e445d012610b420b4605bba3c790df4861406b301c60324c1001080285bc47ffa156009720baf040722098082485460b4c82dd90df28df6435881ad01bac06ed037482abc2c5084250ad50482428aa16a00b600651465701e59183e062e470fa1c410d620d66036301c60092a8b4e0c930b7a4300218050bea0bd7171d072203ca963f828b2287c4efc187011bc05854b36847c87ffa156016ec86f94358837580dda0aaf0ad316210cd505b016ed0cba0673820390880245a23f0337e0802966702ab220e8106c132a08028418041704ca86cf036e812f6277a08028fff42ac01c210e1486b1035a01ac01bac06ed037482abc15ac85554553a10940832104a101c8cba465d819a82c86229e0c180460047d215e50ce08cbe0d3305b0092b0425082504004240a5024088240422a50156d0af183b9816f49622442b8587d20cc055642aaa15142a3e0b8e45cf85fe862fa3ffd0ab00dd603768389c155e15dc0ad3040145bd215590aaa854602a2903b8b0f161f865d8d3b8237047c83ff0f27828b241982ba689bb026f014a02bfc161407438576c787c12050a2a8c5e47ffa2cdc16760755079d248e010f60ed642548115119ac8cbe034a02aed157c853105e782a9d2a3e17fa0800851542de2317d1ffe852c029701d340f349238043d83b3909520454466b232f80d28055e455da2f3c0b4205fe45bba2fb80df28c7a43588e27862fa37e90dfc86b1035a01be40e2a548616be31ea0a2c8fff43b90572510f615d3426f0f0e865d8cdf862fa18010bea0bee063d24d4d0d681c560cd406750a0489168200a2de90f24159402aaa2a9d0a6204190adfa1704ac74100509048fff42ac011282b4e8e9602060247829be85a105bba1be50df486b106b301af01bac06ed06fd01b9408900aaf0a070a778200a145916f48fff42ac0490020a8041245c725049084a05f50300253b509bc0aaf42f7237590d62381e16f485450817255980d6806fe171d0482428aa145916f48c5f47ffa15602acc0aa7429882e7c14de05fe4300a2fb809bc0a4e063d2389d0d6206f5037c82ddd16ec85a105a7a16c029be94d10246053fc0eca84a908a90c5f437421ba50d6206b40713837d8a90c10050904851645bd2317d1ffe855802a20151825b8102e4a8f81ad00c0085fe46b381ae41b0e06d9036e01b780dd20ddf06f3038780e220524052702e7c0ba00b9e04bd854650aac862e02d08541816ee8412457381be50df4882f041702be80d620d660274837581c4e071a06cb01380155e0c7a449d053f516be06564a202128809dc311e18be8708470b21ac40d6a0e2706fb831e916be2dda18be8bee0567831e916ec90b71c4f04004200a2de91ffe8bcf05cf847b90aac84410a8301049104c080e465d232fd19760660069381a488f3410050904844a022c81168081208fe10cd0e46298d06b40dd30b7a462fa1be51bee86b1035a81bb41bf40e27070b02b5d20cc0b8e45af817f917ae31ea18be8ad64376a1bb90d620d66037c81c201bf6071405bba2dd920cc0b5f204d0481428aa3ffd29a21409022a212a0122c8ce7433b232ec0cc40d270693134987ffa19a919ac8cbb065f01a440d284d260a2a888602860475ca04c100509048b7a462fa525d14bc0a5f029801ec00f880f8e03e4810340f8094aa45f702fe8154e86e84374a1ac40d6806c60713837d8092a8c7a45a70b7782412317d293686b1037c82ddd16ec8b5f0a4f235981b1c0714208f044a06bd01bb8a4c411280d7806ed02240ad68a49052381ecc07da07d7918e862fa18f00fc807e8231d048245bd2317d288886050607018e00c740b8602e20319c18dc1454081205074286814404a35236191b0e8d66035a035bc0d9c06e506fb046d1286e8b7745fd01194126e1464499981540096c20ee09048480447fa24d8216c944216ef040147ffa1560089406c246c321ac41acc06bc06eb01bb40dca0aaf0a1ba2b59101e11221ffe85580225010c420ae86b246b3a35980d680d7a03770375c23688448055782fe8a21c3c98a09c2a9856b41be91acc1b9609048fff42ac012550d8c86b1037a81be4169e2dde08028fff42ac13138241250a4090086c246c3a1ac40d6806c606fb012550b4c2dde080284824467011980824849542a301b190aa886b102bd01be45bbc12090d608d67435881ad00d8406f906c781201202c2dde1e2c48e216f4906605c7217d42ff42de914de055105c7217d456b44f9c28ac317d1ffe85580300241c917dc06b4063d21b980dd20e27453b82a9d0d620acf037c8b7682412317d0b4c05a5024aa31e90d928d6e1c5d05ad02a2056a872301e549f24145909f0051013bd0caf0c650d8f092b094f044308a7865d8d4e897a81e309ec4120918be8708470b21ac40d6a06c60713837dc825c2d3863d410050904851645bd2317d1ffe855809da231dc1d6c05c2031a042f11f5e92d2487081c210e12870a427c02ddd16ec86b106b301ad00b5a05b00358035fc0d8c06e5037b01ba426528495482b9316878b13ae87ffa15600894087e04b704ca862fa4d540ea210e105bba2dd926d01374435a0363c0da406d503828383c0e2a04c109bd217880bc0106646fd237ed0d620d66036681b0027220bff432a05f98200a12090a2c8c5f47ffa1560191c0c7a42f7219540b6205ae09122125509f00526027d024d8126e04ca4877225b9101e11e218be86004300a41c90ca80c8e21070b7a46b381ba40dfc10570833015550aac86004300a2edc173e2e3a09048516438421c290d6206b4035801b18248a9057027c013e826b08917049b043dc8774120922048947092b074424e5127416ef0b7a437481bf820cc0b8e4300a4d1c173e0b7645678aa785570abb8330069e862fa1be51bee86b1035a8389c1c2c0c7a45eb8601828b226ec09bc0528074701c940f400f4f03d301dd40f44463a0a2c84fa0274236d91b6e86b106b301ac01b0c450a155c2aea0802848247ffa1560082484780872224d8119c2d3e1ffe855802d80223c16ec86f94358837580dda0aaf15af05a6040781518881c29dc082485460aa90482428b2317d256e85b0027c0291c09f4127244ff812380f4085f809488136909b0888e097b21ad00e14060042f004199097c8dfb46b30d9f887b910283ab03bfc9314100509048516496b21038103c0439021d021d8124e0738040b839790e4a85f8094884ae809b484d9456b2287c0a8a04be46cfa1b411acc06b406fd8419881744a8c1dcc12b3096622de918be85c5063b818d0234242f2090492bb07b301f001e8e90e105bba2dd9248a86b406c78426120cc916948b184579208c41f20f184ade18be86ed493e86ee891c2426d0dc486b4248b040142412104008b2045a075b03a390ea288fe42fc01b091b0e86b1035a037e80e144a2e0a2c8a4703a212928200212050a2a8fff4201010f008a4845444a7812a0088a89164334a32f833a43c5894541b591b5c86b106b301c201bf610660c01040145bd2317d24e684ad025701e040eea8ef742fc013610dac8dae4358835980df20708038a02ddd16ec8bff45af8323863d449bc3c744150248049ae243419aa1e4c1054092001e3021c21057083302dd9208a85b00374a1ad083941ad03854120918be859e073381f1021c22dde08008fff421e0105408a88abb466b232f834a416f11ffe85c04557017280b98157a09048dfa437f21ac40d6806ca06c7824e824ac359836a4442884f41459137604de1e5d041914ef0516462fa1bf920c686b4032c819680e2a31ea20a81063082b8419881cc10f022a410010b788fff454f22a7d14fe0a670533020390b808cc646638d3e82e0229982a7411c0250c12091b1e1204092b0a7a23c50b7a45e302efc1efc2e3a197c067809310916465d8ce7843d0454865d868e8200216f11ffe852c0296814b80f7c8f7f42b701539158c868e465d8695865d81a3854f430d82e04115110f4245a090485164371037d814ae849c16ef10cb432a0600826484c088fc068e85f784d888db0671865d869a845f85a48358870886e3a35b837e42a3c2b541a410c5086620d51096f09a30fff4229219a919ac8cbb065f01a440d280aae157d0a660b810c3e061f8478830e01638153c868e465d834b80d3405720b0508ff42402251c80b419a909a88cbb0d0506b103840600837d237dd1acc06b50382038580bdc180615ce2bde18be8648064782ddd2010180619ac8cbe0d0d0cbb033f01a0812fc134609048516462fa16c4094a0c7a452ba389d0d621b820cc0335e0bdc2ffe1ffe855806c7837d80e0a0e0f038502dd916ee85ee0241217f90bf285b00567812550b4c1172081205558385246780d68427a090487084385238590d6206b4035a81ac01b0e06e906fb8415c09008b7645bba251c8584120916f48c5f48af2124022c6109e435a037d81c1e070a038a82dd916ee85b002d8831e90b4a0c8e08b4841980bfc85f945db8170422e40555489688ff87ffa156020ae8432035821ac40dc806e8053b8aa786fd237fd0d620d6e036101ad884e4120922148947035a037d85bb4120918be912b488521ad01b1e0df6038281c280e2a0b7645bba2cf8092a893605a7031e916be05ae032a0450520cc8dfa46ffa1ac41adc06c2035b0415c2404100516f48fff42ac017f90bdc85c105cf844bd20ae8426035821ac90d620d6603740373c0a902a9e09008556436221ad43754120916f48c5f47ffa1560213c86b406c7837d80e0a070a038a82dd916ee8b3e024aa24d8169c08fe463d21b090d888654035881ad40d600dfa03750415c20cc055642ff22e7c2f7410051ace0d87037481bf820ae106621470a770aa9040146b3835f80dd206fe08722415c20cc055642bd01070234c10050d8206e9037f041980aaa885605878478821409b6887221ad020e4906646fd237fd0d620d6e036101ad88714359c1b0e105708fd0b7a437ca37d91bee86b1035a01ad40d600dfa03748385820ae10bc0833018010c02855642aaa2edc173e431618f4865514af0516462fa1b880e2a0a5743240c7a85bd21be51bee86b1035a837e81c2c10bc171d0826101d0b7a462fa1798179c2ffe0d621b1a0d621be608028fff42ac0119808ca0a7721490401424123ffd0ab00936024aa1b190d6206f505a7a15e8119c109f0aa9055642aaa12010838085608250d6706c38415c47fc12090a2c908718bf0482428b22de918be86e206fb01c280e2a0b77430021805191c0bce032a0420c210a107244fd813f852bc3d3d0bf01f6a09048c5f448f816c00fb431ea19ae86601a3f0482428b2317d1b1e06e2038a8125518f48a0e05130a5782412317d1b1e0df6038501c54092a8b7645bba1801169c065418f50b7a42f0017885c74120920b2317e09048b7a462fa13f00f680f6f07bb82e391bf490500dfd04014218810c82094120918be86b046b3a1ac40d6806f906c781c5416ec8b7745af816c018f48b4e092b040145bd215550aac854502a3040b90d680d67037f010490a702e3a0802902402aaa15590a8c102e435a0359c1b0e0412420e0480862fa37d80e14071505bb22ddd16be0acf063d232382ff412090dd086e9437521ac40d6806b50363037d80d880b7645bba12010b600936092b04004240a1e281e2e0772048b220390cea8660197f0516432e0180116ee8e16435a8df782002120519740ce7040721eb80f84245a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16258 20353 == neg 8 ||| pos 20 ||| neg 43 ||| pos 52 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 43 ||| pos 52 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16258 20353 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 43 ||| pos 52 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = false) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 87, 104, 168] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 43 ||| pos 52 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b43 b52 b84

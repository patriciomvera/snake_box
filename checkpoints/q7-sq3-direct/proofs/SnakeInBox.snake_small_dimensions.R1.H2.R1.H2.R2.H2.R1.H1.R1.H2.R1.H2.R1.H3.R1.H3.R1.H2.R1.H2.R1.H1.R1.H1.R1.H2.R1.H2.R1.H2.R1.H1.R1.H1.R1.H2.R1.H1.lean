import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863667727)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 114912455614661)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 114912724033677)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 52232238784583) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835899593))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 148707174052606756504830124) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 70926084202601)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 14228021332) (.fork (leaf 123159664394326) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 14362239062) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15033327712))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x29f23ffcb7ae84b003a481da00f2a07a047a301e9adb6c241d0a7c8fff2de622298122e0745076783bdd1df60780b6db0907464fa3ffcb72a8524029301d400ea40edf079701f281f2c07d207d323ea81f5e0f9a429f213d0191e067002ff01478b744853e44338256cb73086a04351235198acc8ceb033c019e40b4a0cea0348033f895a88afe293d07ce853f21e1916be095f2d01344251b3686ce073d0402a4c7414f913d4095b3a85053e45cb36dd4b71a85dc060301f841ffd6dae0a7cdb8943cc83d3adb556e151dcc077e03c0db6c87ff96e001ff40ffb07dfdb6c829f36de4b6ee053e6dbb218840ffd6dae1d5405feb41b07e4b6db1150b6d1053e47ff821b80e880748075da3afc1d8c04f4b6d1053e44f55adb827a03d1ec6456d7d0eb8077a079f01f781f7c07fa07fb96a0029f41001b6b4840c03d101e96d6dc1729193edb3542ea01888188c0caa03b103bfc0fca0b9a032901fb10a7c86702d9d2169416be0b5610d423c6d0ff08a3e032521b050d888ceb067b033a81a1e0d0e1d04c620ad01210b83c1405fe057fcdbc820036cc508140ebeb5b70a7e42e52327db5bc8ba6077d03eac0fc405cc065316c700f18895f07eb22d7cb404baa746cda1b381cf4100a9319053e453f223bc1facdadf433a02d78b404842e057f828ec0a7c895b2d8216c0120b886e546e721b380da20728039f15d4c4e0b628a14fc8a462c5121602cac414f94e0a58a26c5527440189e063207f5b6b8c1fde8b4e2d0a94cc07434c6aa23c121a110d0a9bba4675833b80cf00a87033e01a901aae06b1033f14ca6b8652f090d9c0728039cd77fad36853e820036b69102e05feb5b305feb4d9048447ff969a4b57e88a6048f81d100ed0077c477f01e081dd48a7e43bb21600b58452ac433a168610a7c895b25c122bfec8dc14f916be5a8b0ecd0400429f217291ffe5a8e4258812c812cc0967074783b380f2c0798079f01e811e8c07a603cd36aa516bc0b5f2d368f06829f229f9b404842e2d4d019c0b4c00f0644af8ea9d1b3686ce073d040287ec03cde0a7c8a7e433a16a501e0c895bb437053e453f2291cac4a5a20428d0f27ad4523afc1df769be0ce169a21ffe5a86075d83bde94a414f9b4fe875c03bd03ef80ff80670b4cd04004483a14f9b4e088a7022a01dc80f00067003ba369c8469a51ba1dd705a505afca56a7a7950fc3c15698e0ce169823c14053e43385a6383a4da0d829f228fad31c1fa5b4c4da06b4c15a1fa52907fc2d1187e9829f23ffc147c5a5243ae03cf81f7c07f943fd01ff00fd2d90b45ad163e43fa417291ffe5a4a45d383af81f5607fe2b678ffa8200217291ffe5a32425883a3c0f2c079803d021e980f3485fe2d19950b8b4700f3b45ab150b2d0142d3c9eb20f3a479ba2d6a9414256c29f43ffcb45e0ebb98cd05fe2d07a14f90ea20754076301d599a788afe04ad94420a3023abe0eb8077a03e95a1e85af5a038647d0f787ff83bd8b40a1fe60a7c8a3b1f7957ce853f21d9912bf066a1a1e86894675819e01a0e0cefa655053e44add881843701d140ea407600763814f909e94a5216bd642e1e2c8b5fb217587a029f331b81ffe599d2cfca1d481dbe0fa6697687ce853f21729193e8fff2cf32175017540caa03b103b1c1dfe078103ec03fed22a053c742550257cb13c3c6e1ffe59e043b001df81ff4d2ed0fe1053e433804540b3b0886e03a281d241d55319a1ffe59a12ce983bdc0f41667a09088a7e6cd4a2298123c0768077301dd9b3628518054f02a7c8d42d29760cd21484148c0edb43b636280117611c12cdc81de5a21ad30cb36d0b4e0236156665df42e59a21a86ce070d81ca2962c29f9b354559f03b3361fd12be1d34a52f529814fd52ed2cd283cdc1f6f668a1dbc079607cbd90b8775d8f287ff81d10a74e3aee1f7f319a1ffe0afe2ccc21df10b001dda0a7cd96f027a03ffcb324a8af1f4d053e42e52327d1ffe598142ea02ea819540762076381f601ff686702cc103c6d147d64f2b2e029fa1ffe597e6a1707a0aa03014f9b2ee87e00338017f80a3d43de1ffe5973477d15ad47fd43ffc9baca34d1def095fa73f0fff2cb6361a43af43ffcb2d2d8f81f4f0a7e6c92a19d00b005957428c02a78148e1150020021f38a85c589b4204010281d7c0762b26707f0b131595344f301f381d5f624222a007ce053f359610954095f082e21b951b9c86ce036881ca04812c83d439f15e18189e57912ba98a288b25c542e03f801001120ed9364453811501dff6246b26687622c788f1b82002241db216886f021c589d8200217290aa805560787afd381f7487ba4433ce44829f23ffc1ff40ffb075d83bdc0f400fa607df827aa6eb414f90a840a8702a285f399bae06c546c721b2119d60678067b033dc1a0e0cef034558d2ac7da1fa5b20c5905296f0fdeac82216007ef414f9b1b08e4646cb83658754e0f16451d82bfec50d63d9b1f03e6e0bfd45e2191e54001f3d543f2c7922bf8ad6b4dceab3f63be0a7c895bb13d0a7e6c6d212a80aa40a9e04af84171b1a8878946e721b380da20728039f01e29a5bcd2d76ba995e44085c28a2af39540c457fc9428242219410b6205b2a50b0a7e42a9461fa991a1001120ed2cd08b60114908a2ce0044938414e052c3ffc0e940f2f079f81e850f480f4f029f362d90bfc051e029f219c01e6c8b5f05ab03c1da6161e7a32800a7e6c59219d2c58d62c0a7e63cda0a7c89ea079b22bfc0a7cd4f38603053e453f228ecb1448a46241ea1b389bea1fc2ae9c3dfab12a14fa0d12bcba796758850a7d07464e92be96ac4a01fc01f6e053e43c523bac12b753c61d8e0eff03c0d6b3aabe0765877583cdc0a7c85ca464fb0f2d12b6588342ea032a80f020a3b0433d79087db81fc2961428ec10cf5d56080284844457022bc09021d9a085c04014242229f91ffe580c443b021e809200749075501d79081c081f0247019d0b0d085800eb1579d447796185741c8e4e46cb836a8435c1941b05a075a6c18b60ddb0948e4e43942365c0d9c0e0f038601c441c8c0e6f073d019390c7c0658465f018b8b068559ca50b58482c18064e85cb2f38d18fe0e7745df2365c0c5c0bd702f481c300e220e3a0723015b915dc059e05bb85c6875ba2d38a9a1567e0ca08cbe032f0aef864f21ce91b3e06d610d758295e6ca1b381c4d604a0ca0d81347272393d0e508d9706cd01b380e180e460737838581cf4064e464f3032418bc05c6432c22c7c18f60ad60add5811288787588388a38991b2e06ce073bd7f3853f219411ffe57fb4337019d019cc067103d003e9c1f7e0658473d21b381b363aa72acf8f17abcdb5e99afac57f447cb814f912b75d56afb55fc64812bcdf907b0400429f2172912b6575542aa01558ac18905c630fa37390d9c06d1039409025907a873e1e6f95390189e3f4e07dd339103dd414f90b00095b07dbd7558200214f90b9484b10259025980f2c095b04cfa34790d2086914675819e00cf20d0f034a819f80d0c542e0483a29f915fe4b630229211450f208f374225137d5123486ce043f8249c1c2e0e1b039409025907a8f1e423d2e838905609eb0793b596108d856d31e7757a243cb03c19a85d5b4614fcd79d47cb83c3d12befd6e15ff072e15ff06ae1ffe07a007df950fca5289bd946b5219e00d12177b8f230728ac5305ca464fb5d550c440b9a03290c7c814fcd41d433a577d853f22a7820b8c83d5204a37392db8f37e4812ba0ea8eb07f26976b37d50d9c0d9b070d838b80e340728039c8e83815fe576e6b6995acea8e410050ff085852bb322ae816d40b266714056e83fb2e7e88cda532a63c121a110d0a8ceb0677019e01a1e067c03520355c0d62067e206fd70caba782bfea8cc29f9148c483d6a722409857fc17d829f229f90b948c9f4302018140efc0f4703f101730173c0ca6065395b440f18895b043381fc1a5dacdf543670366c1b740df606ff0386c0e340728039c813e0741c570a454f04171ada656e2241ea90251b9c8fef462781b440e7c3a001e6f83e3d1fd6846c045d919b473e28d07434221a1519d60cee033c0343c0cf8069a03520355c0d62067e231782bfc456a92d3156f0a7e6b3882bfc1fd688bb2b72a2d381fded6e625a4a233cadf60f8f42908a355e02c241d08d208d62b76233ac19f404526b78233b80cec068839ed0fff035301aa41acd5ba21ffe06a5035401ac80acc0b7f15ed56e31a0f4782447d233aea75c29f9153c105c630fb5b4c1b9c86ce07f7a1b440e50483d5204a2d380e7c3cdf1fd70a7e454f4e0e853f2291e706c14f90b948c9f4603818100fc405cc05cf01fc10ce005fe061da3f5997240d76435e21600a3028ceb033c0169416be0cea068781a148c421e320b0007f098cd053e42e52327d0ba8062206230189019540b9a032915a840bfc06702701210b89b788afe294107f2829f229f9148e0a46029083c6d0f8087c944ad8219c9c8607f242c0122ed81483a5c26faae8380d9c0dba070d81c6815fe567103fb222ecacd456846719c8dca71a359ed19d6069c050f272d108d204ce2b2f09fe8200233dc19f40d07034c8114939ea462f04ff210582204100516d40aba02e4b449c8d8ad4ce2eb7053e453f829acacbc04fe44fda11641176096f03fb23d797fba5d6e0d32869a4675833b80d380cfb9731053e42e52327da8b4d61942ea02ea8188c062403b103bfc0fd8d62744ad82bfc0a7c87f242c0122edaa4648174e880e970085c07f843670e8381c2e483d5204a28ecaa8a482b03fb2e7e80f92c66d2a8d31e0908d80685467591bf50cf0069c0535819fa5cc520f5740090261e36b1f29c1b06505d53aedbd1b2c8d9b521ca365c0d9c0c7e0737839e84ef81962ac1655df455383a9c0ee2079903e501f800a7c84f407dba1f699e0922ee15ff03520800853e42e5212c0096204b204b383a3c1d9c079503cc01e6913d40f37429f216009176d1dc2a919205d3a203a5c021703c191e7686ce1d07028ec1c2e483d5204b5514133ec82b079d234790d228f274675819e43e52846c0343022de5a4c454008028b966a669571d155c0aaf03aa01dc80fc455ce457f1205d0d9c0e1b07db34a6c2b75572911de07dc4db2c78b87db21f710b010e0e08028b966acd225a812d604b603a403b3c1e8e04100ca01205d0d9c0dfe29c2a23bc0908853e453f228ecab3e97ce4362a363919d60678068f033bc1ad43a090dec91c1c9262079143ca214e4ab3c851444a70129608bd50e829f429f90a7264fa0b3c05650add0affab31529337b304004483b53e1ab06886f021c010e41d7c4d3c6ac20fa58113e8746421714da80e989bd944cf01ad12da52d8e3a7233ea080089076ab92229c08a80efa2aba214f91476086725a4a341d19d60d670decd33c83b2a8d36706d55c19c1814faaac6c3c06ab634ce2ab046f4082644110429f21518150c04ac2a68af310decd54a5a67043c0443381fc10a7cc8bb42c00e970aa4648174e880e8381fde86ce070b920f548128c4f0637920ac1f1e846c2aa283fad169c46aa0ddd21508150f54fe172c863005b502ae8177c8bef9b690b4e23c1319b408f8c6fd467581a110d0a86864687834b80d380cee033c019e413dca1a6434d019f80d2252f6248189ff829f354910a8c43c060e391c1aa8cc3c082c00e970753448175d0701b380e72483d6a3aa40985a74e138483a219c826404524228b04c0827c17ce2a82a6f651ace8d6a4675819e019ee0d0703449380120a60927815f04004483b1270975a4ad4468f2347d0d228ceb0677019e40cf80686a645053e43ab01dd01fac54e544ad828ec10ce41322088104c0827c17ce9bcb0685433c019f808a2844a022449aeaa71078985cb31dd832855379085c442629c70f6682003337537b28d6746b521ad919d60678067b033e80d12067a0bbdc99fa5d6d31e829f21516333c106a99d4241d193e85250293029380ea0076e079703e580fa8090f0245019501f34cb83429f23ffc085c548545fb152700fa2c8791d5386f650bf8078646b3a1ad11ad4895b051d833ac19dc0678067d01a800d4c06a906b30353c151c8b7f030e030dc08a28572057b211202b3414f937b28d674675833e80d40498e03c32256c14765488054723e7d0c380452443d81f390b000b6a055d46ee829f228ec169d386694d0c98e029f21e19147628af240ba74400d9c0e17039401ce4907aa4095d07151ac3e742e5979ce8c7f073ba2ef91b2e0bd70723015b90b3c1722905607c15e599519579cebf509c4f07d145a7011b01f3e9d434bada18c8098c098e022c937103dcc241d0a7c8c9f69f9210b8a7fe5439429301d400edc079503e503e580fa80fae07cd227a8515e481743670366c0a3c05fe1d5381e1912b651ee3a8517ce46c7219e01ad41bd9a529095ba5250400429f219c0a856840c076701e600f4407a503cd350b50b003cde0bfc52281e6f053e42e52327da83485d4065501d881dfe0b9a032901fb113d41e0a2a0e14b5c3f942bf80bfd36f20a7c85ca6a0722e981d7c0efa02e602e7813d4053e428f017fa8a2d502c0fb405fea66911502a02b501915fc52d71d5f05fe9a7954036a000eeb8f05131990bfd43de0b014b5e09600748076783cb80f320f4707a703cd922a005fe2251a2bf8a5ae1e720a7cd3e9425801d201d9e0f2e03cc83d1c1e9d319e0a7cd3d3476701e540f3007a203d2819c00f3485fe029f227a8a7b28a3e04ad94f627e7cfaf4783416a0169e0f3a479db31c479bd4f181f6c053e44f5014f90ce053c8451f01f680eac05fe9767533e0f1353a00a7d053e69e0a1d400f940f96a74104004483a14f9a7748817048b01dca9d0537740a7c85ca69da22e981d7d4e820800890769c794e5ca746840a0437810e00e8c853e44f514e9915fc52ed1d5f4d3c5f4b339210cf414f9a73c0f0f03380782a9c8414f913d40aff29cc23edd7ead4bb60bfd13020a7c85ca42ea01d881e368670051f017fa701423be99f54e291d8c078003d3533d829f34e0109600ecf04f503cd9a52205fe03ce2650295653774a67cd36a03cd14dc40fb45377457f14dc87e7414f90eac077404f514db294a5252053f41211123632ad592322bf80eac07749c8f04846706af1a8a6945364448db2a7824234d2176d2d354048321209a6a48470024921b951b9c86ce036881ca0907a873e79bf0dbf6986cdc38200a2318104e8d965f8d0365c1b7e360109052b201d074dc7a5d421b381b3606e1039412e05120c84825d071382d238c17f9f5ec1f926f14341d7aa72eca0908849808cb053e42a305ded355c6eea0ee8075607cd14a1c29f41a810d448ceb033c033a80d0a116c9c270cea068781b1422d821b848a0c0dfa446c9c2a70021214124e4e01935d10b108e0814f9193ec712294b01881187e9040030a94c412086065c25c913ce864fa32b99246bc56464ae83a34eee83aa5fe0b4f240191eb08dbc064c464bafc790c720c76068f233acff3c4705169e0d0f467581b040c988c97431c831d8fa641001120e845c045b02069123484c60e83227d84cfc29f9a5cc52b843a883b781f2e1150a5bd0796079f14b5d14fc86742953b37d5153d2da2a5a252d3294d029f9a5b08a9ea55552d62954053ea0de903490d9d37d609088491a57952b9429203eac0fb14b320c3937d2a5289bd946b5219e00d120d8e08e0d2bd82b8a15c11576b262a5289bd946b5219e01b1c17cea525053e4338017fa902429f9a53452aa454f1187d0d9c0d9b070d81ca00e723a161fec22fd80a7c8670a521053e6953819c294bc12110ca0c8b442d8817251c8c872446cb81b381b2c0e4e070dc6a485fb5294853f219b80ce805fea52106a0638606a2857fcd4585a73a06857fcde5857fc416829f34a090eb8077a079f01f480fbc07fa07fb813d00a3d2e7e14fc8b8e42a905c682e5349e9175607ca03f003f1c22a01e0aa1ef0400453f21729a40884b00258812c81d1e0ece03b401e540f2c079803d101e94a450525942a90257c20b8c61f4783278281b8e86e643670365c1b3e0e1b039401c440e204ac8a415053e453f30290886ec43643670386c1c5c071a027a0147809a08d1e468fa1a410d228ceb0677019e00cf20d0f036281a680d440d87291903ce99ca685a802d303c191e76977b25a312d390a4005220793b2eac3c942e5916d40aba22bc3461d15bc90bc45e7102dd0b3816160a7c842e28ee03c1913d40a3e04ad948447dfe8690433c019f80d784fe742d403ce916d40aba057f811490c40887b030540b5882e2fbfd0d208678033f14829157548221e7485a89ca70b6a2361a21ec15fe114a120e853e464fb47010a480525029301d400edc0edf079703e580fa80fae28eda10b813d451dc03c3228f812b60a8e435021a850d448d464675833b80cf0067906750346c1ace0d1a0348033f892c84e6104d322bfdf88d44c453f414f914fcd1d603c32257e710414f914fc8a3e2701212a80aa4105c630fa371d0dcc86ce08a80365c1b3e0e1b039402a390e22071022b332b200b503e7ea374875403b901f880fca1150951b1e0a053f21729193ed18c465501d881dfe078107a701f60173406521625a1b051b0e86c44675819e419ec0cea068781a441a1c518f27012154812be105c630fa3c6d1b8e86e64367045401b2e0d9f070d81ca089960711038812b203fb414f9085c09ea9539518143a883b781f561150973f0b96461b076580ae28bbe50b4060088a8145f10e900ecf07a3cb9fa8a6145bd114c077e9fcb05a823d611b780800853e5d0491c688d32512f10350a7e67a7938090aa4095f082e3187d1b8e86e643670365c1b3e0e1b039401c440e204ac828ac23be82ed2878c47f5a16a237d41001120ecb9f44538115008aa04560403012181ddc876542d43b58821713d3c0b94d13c477d01730173c176965c9035d91af68ceb067b033a81a1e0cff96a504004483a29f98fda88a604538115015fe4bb225a481d9512be40a4754f479f4256025582382c6810687a493019d645ee0802848445cb219410b92a310472331b151b2e041906e3839dc104e884f0214015b90bcc130842e08170009248658424c0197934bc2da8157415da0ca08724073d12e688754ea9e7014169416b40b5605af81001120ecb9f4437810e00e8c8759475b31b8d1b0c8678033f0219c44f4100114fc85ca47ff82a9c0aa80aaa0555815581d4e0eaa03b883b980f320f9703ef03efd0fc207e402020203c173605d0283e212a80aa4054a054d02a780aa0095f04af041712a6e0f0f46e3a1b910dca86e646e72365c1b3406ce06cf81b441b6e06f40388839181bde0df606f381c400e7c07da685f2169680042bfc1f6e865042c00219ca1468b6a02e3342c1169e0fbb42e0019610cb3025a2eb41ea01fb201ec509a4898626fd233ac1a3604c96429818810c151a8a1f7485a80bad07a807ec807b144d32134912dc098626fd233ac1a3606c50264a283c90a604f90310230fd0c140c2604ef226ad09cccafb4443033ed0cfc8cfe4233033b80cf00679050381a681b0c0d4625d587ba83ed229f9a00e85a5281383c3da0e88a9f9e693f56029f229f91ffe0c36057f940ad0b2c1f4e1d53940b01f748fb7606db10dd74b841601d4d117980d9c4b4e6033118e41b4e06e10378838b80e380e5a02a401f090f7485840316117900c008abb056f22b3c133450394bbda255c12b40d0f43442f1e019d60cee06bb01aa41acc0c3f5f9082dfc184c07b1457ba1118278c327d894e4058061fa1858195c86c54675834780d4006c1247633aa9dfc531c47dbc3eed0b4c0fba66db0fb7829f22d3c0b50095b07dda3ee97eac1f4e043382bfca01e900a473ba39ed1b2e0d9f038881c401f6e8aba05b502b980aecbef615d73ade47dba1b3874b83a9a06d381b840e7314c214fccfe242a8815389fd80f0f67fba869516b40b5607ddb3981141e0c9f443385d6a7fb42bfe7f753ddc192e864c431c818a4195c86c5635e86c687dbb34f67f442d7c7eb60aff07dba16022aad3d3c9ca72e7e0e88076807734b9f8200a12110a7ccf5844ad93f3d115c045803a201da01dcc4de7636f045b094aa0afe0777a3ba98d2c1dda080085ca67b8a2aa815560bab07538203c173605d003ed33dfc9f4a4fbb443385d6815fe1ea00f822f1202694327d195c86c54363236390d908ceb0677019e019ec0d07036081a381a740d2f03450325d0c98a163043385d6809927c029f1a886727cf01931189e3f56057f93c5829f21b051b0c8d874362233ac0cf00679067b0343c0d440691068713df4151c847c450b04d28483a327d195c86c54364233ac19ec0d07036081a280c988867023e24f2893b4327d0ca33de6120e92e4423e2125093b4219c15ff025a0d828d874675819e41a3606918d714f6503ab01e680800c7ac236f129a173e2916c252a87d509caa1fa29ec44f4f2729ca6885ad02d589e9e040042e53397d09620f3a479da219e36753d410960074803b481e641e0eca6845af8f36a7a722bfe69e4100114fc85ca672992e7d154e0554055502aac0aac0ee6040782e6c0ba00f0f43ed22d7c9e1807ba678bb3cb40c98cf3203e1214809e0abc666775900a829f214d84d3c8a56057fbc788483a14f914fc862c07dd33bc50a4007c2431d014d8192e86c1534f233ac14ac04fa068781a700d943bfa448d21289447c14f9193ecf0342a082a182ef6a69e03452193119ec062a7e610a7e429113c15152c06721e3333949d53cfaf515ff34f69db0cf004fc94e88853f2327d0f848520277883ee90c58064c4360a361919d60678036281a889dd232ba9dda3ebd638322bfa69ec402996888e7a4939baa78483a14f914ae062a0547219310d828ceb0341034f80d500d5a10b001665128e0aff1f90853887dda14f914fcceb8452b818a80c9886c14361233ac19dc0d2e034d13af40f84a1630290011d009fc84590240236fd1b2e0d96073b8ea9c2015019a9d488fb765a3216003e9cea9e193e8cae4362a1b1919d60cee068f01a801aec06c103600325d18f4cea5429f214a812de0a8e450b9f93857f9e848483a14f9193e86c143612361919d60cee033c0343c0d2406c5034a0355c0d44177b06572406d14d60a6a07dba24691354492b03d4b3a249c923eea08bc857e120e853e464fa76d50c7806c143612361919d60cee033c0343c1ab406c5034d01a882ef60598459b216f0094408cf048d22958151c8536050b01420195c8fb7426921f690c54058002170fcbc09fc904f022c88ff8e9ece1f9fe887c28200329a18f5846de1cf8a2d6816ac116c252a83f9d11ae47e710350aff7dfb0a7e4328236591b368d97036701c101cf4100a3ce30b6a9b6f114719f5115003ed03f5a6eac22ede5c410011a3c8d1f4348a33ac19dc067906750343c0d38069a0343047049714cb85797346fb08010cea433b233bd19d60cee033c0341c0d320d3a0344872325c54106a37f412111cee873e46cb81b441c8c0dce2dc7051e9c05040042e52407909a484b9025c3a1886b3a1ad919d60cf60683819e80800853e44ad8e7c579a623ea9c1641727e4629fa1477105a1b8e86e546e72365c0d9c06d1073781ca00e7cf39e96cf29a2108d2d2608008907448d211010940041596930cfa06bb01145187e844688ef461f886f053e42a102a1c0a8a17ce66eb836390d908678067b033bc0d14116c824b46de08b649fc829f2219c147705f211de0aff029f213d092843f6a08028b96455702abc1f7c0fc693c71cee0a7d4d454deca359d1ad486b64675819e019ec0cfa0344819e82ef61d3d0228a112a6d94b7c456403cab79cf2ab451e90dbf46e32365c0da20e4e073b839d9e72cb12d0d82c91846758343cbbdc26ba69d42da80bfd36c60b00191c0add044881e704844328334f09b3a85b2075d03cfc1f7c0ff603fe02e3d1c8c872446cb81b381b2c0e1b03f4a1600754f17d20802848466caa21d810f40eae455d0160087c536151e5e07cc03eb01f641f36858002e4a39190e488d970367036581c9c0e1b1d53c0688200a2e599a864d7826b8a2a9c155c0aaf03b901e601f2c07e203f2c9cd85cb219410c4a0c4e07ed302dd0b012efe9ac24d6c26b523d1c1e9d357e0fc00fc79abf053e6534335949abecd631fad053e43f62fd803c15352609604d590f354d5b476783cb80f33130a9aaa87da42c00fd8021d486ce8d0b4a6866a7214f91f34bf600f05019c25b15351d0a30053e66a42fd800ce12d9e0ee92a369a880774244749c282c0470685cb21941181c060807eba1602351c10ba06a43af80ec4fada98144cd846e3a1b951b9c8d97036701b441b540e46073f0366c0e50073e02e4a2e3d15fc058002e01345c22a0079a03f601f681f6c053e464fae5410a3005fe263fa19581d7c0efa03384baf82171336c22a00fd72685218841d8c078003d303ebc0fc807fe02ff44a3853f22e590ca08658432c814c8226c8c6602ff02ef93c140bdb267d81fb00fb533ce0a7c85ca43d1017387dfe8d1f4348219c2475414f90b948c9f663fa301c0c080656075f03be80b98061e4338035d91af6cb920675833d809a489a646750343c19ff2eba0ee80f9a93850401440f0104421b4100509088b9666072365c1b2c0dd70379038781c6c0e4e073b81d0899708aae0557815641f8c07e624f1332f0164c8719438d236680d9c0e470374cc008242223ec08c216e20b4504014242229f9172c865066329027872a0854e02a402a5c0a404c6f263f02e3d1c8e872446cd01b380dd006ee06f501c481cfe4bce0249211c8095288ff65dc2231810ac044c02d121638163c1136178f13235181c060905d7813084e342e590ca0cc710573019610bfc07da1cbd02ef90c1c0aeb457f01e681fac3eb6938d04014242217040924846125e7223fd0dd288e7059d81b38104e871a444f05801d4d4578829f218841d8c078003d303ebc0fc807fe027a017fa546c29f9754e4c1042a701520152e0a470291023f808fc0fd707ed01005090886506616331010b8205c0024921961110e4bce460f01ba50dd48dd643670367c0da20dde038d01bd80e8204e65679820d8261410050908865045c7b2f241c8e90c406cd012490e240719039a076f0104e85610573015e10b2a865e03070c6b87eb81005090884d6260e02e3d1c8e8d9a0374037a8979c04924254a2138104e8419220704844328217040b800492432c2221c979c8c1e027221ba91b3e1bda98160fd797fd048446e78391a6004ea9c7ed412111b7e86e04370a365c1b3406ce06e381ba00e484bce0b710b8f8200a121197de4bf705c7a170497b2124a09088e474392236680d9c06e8037092f3a5e1c10050908841a047d81184092485c105c7a39191c8e8d9706cd036581c6c0e7f0413a10a0109c05a265e684329163c44da979c8dcf437421ba51b2e0d9a0367036580dc0071a25e584808230c933853f214c65e24239c16771bbe080284844443822183b7a124a0a64432a47b612020dca0724073d4657a34d0719847b2341d19d60cea06b38e82639d410051b3606e10413a231847fc1dd25d84341d44ee1a161f3407ec9759177b92074b970b950fd6973f0c9f5dfc28fccf46c12110dca0de6037c01c180e3c0724073312da424942bfc7d3a48740e9e925264dfc172116dc5ee6970b26ba19d4a2ae4e71a33ac17bc5d720b948d1e4348233ac0cf00d67035e05da42eb414f908f484fe42348295882c4131811ac8d7291761f3a15ff2d9a08028b9646cd81b840e120e17070d81ca0907aa409448321209741c4b6f0413a10b015be8bd70acb040145cb2206c083c0adf45f78ad699c40a7e836740d288a84b629f4e921d022d926fe112d266a193ecb4c432b03be82ed28d76435e235ed19d60678067b033a81a1e0690067f874f42ef623d944d322bfe481c10058c2c1212967685800775cb489e01053e83f901f3a546c29f9153ef29214fc8a9f0805239dd1cf4873e46cb81b380da2fb8e14fccaf3447792b19153e0520029112c549656bade43670386c0e504068057f81f3a59142bfc120e8c9f6591214940a4c0a4e07d7116d07cfd1305589687c94360a36191b0e8ceb033c019e419d40d0f033f01a45e2a41001120e853e42e52229c08aa0917077f810181db48ed765800c0f11ddc8596031602bfc44f23c96463b8ef6e2feceb790d9c0e1b0394101a0775c1349134c898604b7013c509cc8446043d889f82002241d0a7ccae4445381150122e0eff03b2a256c10ce047a4683a1a1515fe89de0a7ccad243c32256c10ce4842435021a891a8c8aff0675819e00cf20cea0348033f847b2c903134d053e42e52327d951a8b9a03290b12d1e36895b0433ca9b857302aea2f3d2a3095144ab046e3a1b911b9c8d9706cd01b441b7e070c036f038580e7c09064241240288e0c45562553a3e7d0b4c1f460908ca9a238312a9d1f3e85a603e8ab7c445d7181e951c85ca464fa2e680ca42c4b4360a33ac19d40d0f0e9e85dec15ff246220148e77473d2b7c41b2e06ce06df8fb7c94b24a8e43fb216983fc42bfe260c2bfe2614366d7dc324fe0908ca78253f236fd0dc2904f46cb81b381cee100a23831034581e424190904a471181e31c197dc2fb7e1b8e86e446e72365c1b3406d106df81c300dbc0e16039f024190904900a23831155981e429f993c2866e054f840291cee8e7a439f2365c0d9c06d106df8366c1b9c0aff94a3090656f89027a4ffd28b03b2c10018d32081a63df47a482e52327d947c86220623032a819560eff05cd019480c9086c14675833a81a1e053e44f505dec3a7b246208008907429f328a9114e0454022a81158122e0ecf03b903be8100c04861de1a27a8945849350ecb053e44adc81b829f21729193eca0e4603818100cac0f4703f1030e91aec86bc4675819e019d40d0f06c3027a82ef60fd6650881e31754e2df112643944829f228f822d9219a22a0053e64fea3cb81f2c4a0503c32256c147d22fe93fc090656f8902787dbe4953022cb6a39d538f9aa4fb49c2829f228f88dbc47826433033ae42a410b893ce086724a1014f91e6c078956f889320813c3edf07c3a3ddd1f9e85198c45040145cb22ab8155e07dc64e48fb6829f3239511de4921057f9275893908ecf079703d1c13d5130a0802853e45cb22ab8155e077207cb01f8813d40fb643ee32725085d128e0b0110b69332a70608a80a2c09336270924d58fa7490ee040042e5211450890044a2079926b919d60d76061fa88e90c2806c842eb233d87d7e068a9339040046750343e4ce410010a7c8cdf02a305f394f8606c54364233ac19ec0cfa0345011450890044a23f5081a9384c88e861784ea88a81262d085c498d029f21478120ec990448bc6eda251a3e697ec01f3a1facbf600fe10a7e42e52327d92ce851805238148092f08c070302019581df405cc07c7a18791aec8d77435e2a2f46bdc14f90ce004004483b25b9114e0454022a81158122f1b9692d0c43743670386c9172c5dd1f3507ce9173494e43b701f524ae41a810d448ceb033c033a81ace06900e9e9be5829f21f39886e86ce070d9254c0ce00f9a5eca45f8829f228dc147407c1480c07b9a4a5a3f598a4e1fc2928249469173449c2ef739ee45479ee1829f214680a3847036230c4a68200324e4483c12111b2c9d8e49aea365c129cb7b6114e0454022a8115a44fc1dc8754e1dd2110e492714fd06c546c7233ac0cf00d1e0677c7ec829f2327d0a54096f924b0b6f0298893a8547273ece88c36390cf0f3b20a7c85ca464fa1888188c0cab077f827a83c15243a0d8286c246c3233ac19dc0678035d019f80d7840df91cd490b464b31064360d23bc15fe053e6480215180a820a86134f0c968200211498942114691f88691433c8361c64b41001134c84d2647a82069108e48f208a30400420b011490cfc867806c30c968675233ac0d82325a0d720d7691cd0cee033c01ae80d780c1a0c41053e42e52327d915e85182469a1888188c0eff900f0cea4677a725d19d6067802348341c0d1246f020b11150057f814f90b948c9f64622301c0c080efa03c6218799130095b06bb2493a433414f99178876e03c32256c908486a0625ac84da45948b9a067a1602459c14f90ce047eb224e05dee0c05033d74b8e83a1d9e0772145846ed82002241d907e8afe2446210b8913a88a7022a0115408ac0917076781dc81df40eff040301219de1d2260913488670f0d489044338f1b829f21729193e8c07030201e3113d446c622d9053e44f5121d0e9ed21d08b6414f909e828b0244389c3243dc14f90b948c9f4603818100f18861e44ad835d919d60cea051dc866a43c26eba43b51c4d21cd21b243b512c8bbdc1e250b001e2a19d48cef433d28ab919d60678067b035d915bc14f912b6486742c003e6a43041f3a43041af11af68678067b01a1419ff2112120ec78246758343c0d8a17ce242a235ed276e0cf6048d233fcdb3d12a461fc241d0d7893b7033c024690d0af2d60d4086a246a3233ac0cf00679067501a1419fc047c641788fa8483a327d0a4c750a8ee0483b90470728039cbae08483a14f9193e8525029301db80f0c89ea04ad819c0147c4566151d0400422921145082a582a08028b96432001904177c8bd702b7210a056b414f990308772077d03bfc0eca89ea051dc6ed829f228f88f5823da3c1520360e0c072408752172109088a7e43282fc9d22228cda3d45053e42e52327d8ff68622062303c6d13d4095b064b21b051b0e86c44675819e419ec0cea0348c4c7829f21729193ec7f14603818100f1889ea237d02bfc30f414f913d4067023f582bfe251c35aa38dd1b78e9ec241d12348aff20a704004483a14f90ce0175a23d61194811f4847c44178105408b447ad46758343c0d240d67048d226a80940089e467da19f919fc8cff4677019e00cf20cf6034a01a781afc0d8606a3035ec0c988c9750af27e140a5ca090254d040046b3a35a90d6cc68b4675819e019ec0cfa068381a240cf4047c440d2241d08d0479012350aff8f050d0746872856c19d60cf603620193142aa7f9e0b94c79f46872856c19ed1ae6120e85ca447d211f1116e0468048d2343d19d606c109788325d0bac85ee237b0aff82f904004483a249c08b4160a113d0401440f010440fb8c4374367036ac1c36086b8ee904004483a33e81a0e04524228a23e908f88927020a821180940426a0c620c5f79b7040145cb22ab8155e63b60802853e453f22e590968096a04b5812d81d9e0f2e07a383d3808200bb60783a27a812b61bae23aaa153010ce053e4338119481e4cc722638e8dfaa35b91d3c10ce4684632911ca8793429f9151e472f07932219c81d00a7e639c03c7d0a6211114367037f88e740794428a2233c08f89c9703432450191acf2cc8c5d1bd212de09a6507f274081a3c845c0675919e819d4fb7a14fc8a5e078fa219c15ff04c214fcc72246fba54dd1b2e0a77029c814f12c7c14112fd88c4f022c912dc32641b38886e1e72793e172a1ace8d6a4675819e01a0e0d1e0344c621863fc0c186bb21af119d6067806b381a40df2c33ac0cf00cea06b381a4074126f9675bc86ce06cdbbf787c3a3ddd203086ce221b8fce82140827823e2fbcc50f51bd44d3435d90d788ceb033c033aa35b4fc6c2694f2850d22867903433ede845b08fa91138827a36285c982002241d114e0454022a811581df60780040301219dac4327d0c988c975d06a18a5c9651b680b94867a492b1bc782e5233a90cf48ceb067b035d80d8206b6064ba19313f0a05e0244309075f7fa83f91a3c8691445b833ac0cf26eda7dc8187a1c8c92b31c8f0dc743732365c1b3e0711038811428675833b81a3c068e8d7106c422b704c909a546b30a7d0d0f034281a42310c15182f9c86c546c7233ac0cf00d07068f033bdf8f435d90d788ceb033c0343c0d0b1882741cff628d36865215cc8652080284844457011600f0446961ddf0712484885c9845d04b908d171a4616d40b5a055d02c99255a43aa0b94864c462b018a40baca18925ad0d6746b5233ac0cf00d07034492d4870dc578829f21e450ce05d6a080089074212011a009a4891a4db40d1e8200217291a0e86864675819e419d40d67034882069134c84d2425cba178675233bd19d60678068381a2631041001120e853e42a305f390d8a8d8e4364233ac0cf00cf60683833bc0d1408fa632a047c82422194116ae80b6117408b724790c9f6321103a00c989f430315032b942e28d8e4364233ac0cf00cf60683833bc0d14fb7a0a7c86c1436227b4119d60cf604ab033a81a1c866a14fc85221eac240291cee873e46cb81b441b7e0dce813d46240a7d05ca4675219e919d60cf6068f01ad8134c84d244bb22348295025bc4ffcfada30c44705f8f44705d0d412110ca086e50392041710b6205b20b8d44b303bc44c196f89181d11ce04720413a79f809248dc743722365c1b340dbf036f038586ff0241a0ca084824bb9a36fd0dc285c006cb81b380cb08dc777dd2c8442eb2295c1ace9e4a42dd458d22faa1492260d1776260c12110ca085b105b301fd10b928aba07232391d1b2e0d9a072701c483b3e865214fc854e8aab040145cb276590be80be702af08d645a3c1005120e8a7e464fa14940a4c0a4e03e901e198148443760b00e9708af006ce07cfa36f80dc20e1722da0f5610904890642a481530119e045922ab0da8d20301e1c0eb3302796c82842c021481b9915bc8d9f0db9a379c8b4c29f90a40052203e0a1ee50c5845aa463b826383b60143a0b94c59322ce116791a3c8d1f4675833b81ace069a02eb225d84fdc1349098ca3e20b948cea433d233ac19ec0d1e06bb01ad839ac269a3a7a885f06752a23819d6069913f7457c4242219410b620b6603e9017258ae60e464723a1fd11b2e0d9a055d039380e241d9f15d745724292115e08ae61f4216d405c947232365c1c9d01a20b51157e74b8406822b703e7e2604241d0a7c8c9f42d41157d0a4c095b0ea121a810d448ceb033c033a80d0a06907e3d44bb5f730fd900d8286c44675833d819d40d0e8997385c08030400429f217298a4e8554055502aac0aac0ea703b881f780fc007e107e381010101e0b9b2052110dd74b806ce06d3836f80dc20e17070d81ce480d00670028f03ee98a5e0f0f42d40fd9023820867203a40968200a1209120c88cf1bfc0209d204a08e76ec7053e42e52327d898c450943110311819540762077f82e680ca40670028f019250d8286c246c3233ac19dc067806750343c0d74067e035e018811834977b0e9ec0df820021005120ec4ee2276a229c08a80455022b01de81df4080602430ef01814844375d2e01b381b7c06e1070b8386c80d00eee581e216a070bc1d961d7cfada0a7c85ca464fb1309180e060403fd01730173c061e621bae9701aec8d77435e235ed0d9c0ceb0677019e019ec0e1b06750343c1a360d1a034281a4019fe4068028f03fad8992c46148e0816a1f8f45dec5168f11a1a1cfc7a180c0ebf077d83ff83c1444bf894d08678947114f085891098821277420b50064c4314831592eec1b0525c88ceb0675116c82d339258687a1a250d148ceb033c033d81aec0d6a0364223b86b381b1511d500a204ed12453a7ac41d845f053e4338449f820b0211c40d414788938177b82f90d0f4344a1a2919d60678067b034781aec0cef06b501b2223fd11e51a1e86894345233ac0cf00cf6068f035d819de0d6a0364078280bfc05ca464fb11fd180e73062f9c0c3f4310217293a049d1347b3177b2239c476861304f1829f219c00a3d05f20a7c85ca45cf019c00bfc051e0ddd235d90d788d7b4675819e019ec0cea068d81a4019fe3c54788d053e6221a30180ec0077e07a383eac0fc407fa03ff01e310fe0867002c006ee981480d7646bdaea9c19d60cf6220e910d91a1e0cff05fb05dec08a2888f028f1cd4a20f9108c2ef644260483a114520ac088f048d303cc20a6219e27530e7a884f40cf6052040291cee8e7a46cb81b380e1807287fb10ade43862386d1b2e06ce073b84029faa474f50cf49d3a216b0cfa48a7a33ac1ace867a0d12c4172163053e433806ee91aec8ceb06751d3d88b7a19e8242229f90ca0867420de90f2d0a480a4f029401d441d4c0770079783e5c0f980fab03eb01f600fb20f9e47872160012be0a47208782a9914fcc3ea4e9ea33a919de867a4675819e019ec0d7606c701ad82f9c1bd9084f818810f60c36d87b5053e453f3072d0a88054521eca33e919fe8ceb067b0359c1af61bd908a790adc0f6089eb0f510a7e42292114584aa07b044f581ea181bec11d20aa833ac37b20d7621b68620853f22e5987808bba05dd81d900f040fe643c72160012bf062e0a7c8a7e61c1a16000fe40fb703c521dd80f38075803ee01fc40fe00eaf03e70257c148e439d42170ea9d15b60d9646cda1b4148728d97036701b4483968e6f073d01ca80a340c9e5d0007c4a118014f98396854402a2814700a3407bc43e2240610d9c06e51f94a31f884960a7e42292114584aa044a022403d9d81d205391e2b87c947abc29f9172c86506180a2edc0bb80c0606070303c0c100609075f81d841dfc0faa03f083ff80fe28f1a44af8291c84610db28484327e0908853e453f30ca8869abaa746cb21b311b368d9706cd01b3883968e4606f781b940a8805c942292114516de0446212a812491edc893b053b813c113d60448207487ae829f30d201efec344028e4180a1a201145868408961edd053e42a241cb8223012110a7c8a7e60e5a14680a8807c84229240610a72087b036701b940df00e260224013c115de89eb05b781eb90924893b81d30cfa467fa33ac19ec0d0f06b381b141af6177b0be71060137b2053e453f2453c1edcc2b703d7227ac0a34051c218721f211efe8434052f1053d43acf10a0802853e453f214680a3807c847bfa14e414bc414f455322218211e1c120802853e453f22e59853e8aa7055702abc0ab005de03aa03aac1dce0f9603f101f940fb8878844af8291c7ea8c16003670386c15bc856e421702fd88396854402a2814680a380f8647bb30b1c0f64be9d053f2114908a2887b0223043f8858ac2d004d5a297813d67b860de48de746cb8367c0e220e460373039ec7a1c15da229e425508a30a7e429c90ad919f48cff4675833d81ace0d7b061fa309809e089eb03d5305660ff429f9193e84524228a21ec21fc42a744f581ea981bec155208e833ac1aec42420c410a7e4f70a13c114bc0c2603d5230fd25cb037e0a7c8a7e614022a7812be078603b303c3c1e0e078c078d81d181d1c105c46e3a1b951b9c8d97036701b441cde07282069290250e7c3a0e0217032798396ba00028d07858200a14f914fc8b9660cd1090512d4096b025b01d200e940f2e03cc83d1c1e9c041003ce23c1d7ea8c160052381b381bf40dfe21181072d0a880545028d014700f288f26612581145088c425503c8a14e409dcc24f028a2153008e271ea120e90560447903cc37b210b182070a7e429c813b98488145219f48cff4675833d81ace06c506bdc1be82a6023ecbf650564b3dc100509088a7e60f2221b810ee043c03a903aa80eb0876007638207c1d1c8a470e88108913a7a8cea4677a19e919d60678067b035d81b1c06b60dec888e9157414f914fc865060e5a15100a34051c074fa1d3983d686ce037c01c901cf410ea42e422db80b78065846630170019b40cd720fc83a6909e0989804f5907d11d2e8bf620ff0114908a2887e043f811280890426a193e8cfa4db9233ac0c187b5a112c131c4228a15c97dc033ea172c978d4737a365c0e140e4e056b02ef9157615ba172c8728039c89025741c06400e040c9e853f305010a7c8b965faa2e9700d9c3a0e039c9033d81b6042e1fb001e180f180f1b03a31072d0a30051a028e09025193c87855faa8784829f306ad0a8c177b4687a1a250d148ceb033c033d81aec0d6a036406f6511dc121114fc865042d8816c81d740ef6079f83ef81fec07fc07ef23c590b000a4702e323919821a1c9214fcc1a744af81d1a0c0506688300886e03a401d440ea80ebf07630fad91d5e87465fb002fda067c100509088a7e420902098115c08af048f03bf80f04077643b321600148e1d3409010a471112239bd0e728d970367036580e483aa702e4a2dbd111414f982888cdf82f941328221040042e5304c082644110022921145827c044a0224103cc37b24167430a088e90bac9ce3035e220690cf006902ec70400461fa8ab80d78881a433c0105899bc37b91bde8d9706cd039180dc8073c7a1f05ca461fa1881184e6f6a1b1c86c8433c033d819de068a82290a7e452f013910de88dea46cb836681b2c0dc703700ea9e04f504c082644110209f411583c52291df9141b150d8c8d8e4675833b80cf0068c068f01a3819de0d6a0decbf1f867d2f54de8c5048d2f9c86c546c721b2119d60678067b033e819de068a022930450228cf46008a48451608e86f6479d4f4361ad486b6433c033d80d12067a822905c850d484ee8be7410182002241d10fe087e3a4d410908a3070443832365c0d9c0d961d53c0d28483a4158111e40f30dec86fc427529053123504004483af46008a4845142250112081e61bd913e18206920a604160e81091a82002241d1ad486b6433c033d80d12067a048d2414c40d421f8e7d4359d1ad486b64675819e019ec0d070344819e9f6f4114908a2887f043f1d2a83cc83e5c0fc207e407dba3c3d7ec1033e0800c0c50b950e1b74c705c002e0bce882c00e9707ea8c0a403670386dfec41941193c864e462f1789855502aac0808080f7f9f0d9646cda1b4148f28d97036701b441cde0e7a03953ce685b502ae82c9415e5816287114b6d900a82e4a43502bcc100137b2bd1806b3a1ad908a28ceb067b0341c0cf4160a08f50d9b49aea1b380dca0e7a1dba10eaa02c8a7e864fa35d90d788ceb033c01b141b0cdeaa120e853e464fafcb08104bc78430b030fd1aec8d7a46bda33ac0cf20cf603540351819fe0af642292333ce724241d193e8cae4362a1b2119d60cf6067d035d80d14045243102246910fe434e193e8651202901f090bfc40631d0f0ff0880ccc05e431483ee915741d9f46210a7e4787a1481eac4ff3d754e1f5a4787a18a880b40fba600da18291884fffa00dc1489e33c327d805006204306032dc807c1ea614fc8c9f5f99817f8801e0f0f5fb00f6507f843d58429101ee90c54401b430501830196e231003d4a3ee980768d564db4402f8200a2c59161e845902d3023fd1f7688e70413a15783b360886107f0d574356233b819ec06a10361034de00e435d91aee86bc46bd233ac19dc0678033c8343c0d340d8606a308fcc324c241d0c409b7206bb235dd08a484514675833b808940d0f0364a4c99ffd1000c0c408d7646bba1af119d60cee033c0fed41a34069028eb0c9f43050196846200fba42d4019317ec83a197ed3053e452b8327d7fd206204305032dc0cb4231007dd222ec162c8d57467701a101a3e06a17fc106bc46bd2f3490cf00679045b01a140d200d46023d21349142c406e172ca310455d01838593015ba08028b9642b8a15c11576055e1d9b0bbe87dd211b1b6dc14f97f60bfcb44adbf6187dba1f690a7cbf600787aff0c0ce005fe7f850a3e0a7d0a7e5f9981ec513d607a95fdaa33ac19f40d1e06bb01149203c89b60c410d0f034901aa00d8a09aa7e950907429f229f9193e85fe1fb0a256c1f6e87da42c0019c0147c3f3303d8afde51aec8d77435e235e91af68ceb0677019e00cf20cf603410343c0d2406a80362819f00d34068506a3033fc13543f4a0229211450f528440422502498276e8496049387b85169e0a8e423d2297811be87ba4284014d893ac1881187e860a030b08c401f7485a81fb20fda5124c08b70f70a4b900a52064c43149f1d8483a327d1234bf2c432d1e6f8687a7c3519d67c127eb83c3e754e858006cda1b39faa41f69754e8d9b436703edd0b00fd520b003ede0c8070220dca0724073d0f438875439dd16dec12a79be3ce307dd22d387ddc241d0a7cbf3f048d211287e588451457ba296819fc8947275d053e464fa21fc0a580452467da33f919dc0679034a035187438fc9a7e4288960f6086a883640cae843383c3d16be1f6a089404514d563ebc921c89179e33cf2d0888c2a39195c8ccf5865095f0e5ebad5844b030bc2be4fc444d34e82409a4bf04134d04ba74370d9646cda1b411b2e06ce0368839bc1cf4072a7e13040042e52114970b032351e2321058172e25ee741c2439464f2f37c79c6fb620800847c447d21090105e206a0800bc3c0b950400429f21729096204b20fc9a13d1f73421ec0c141b7208a5113a1a0f053e453f2291c148c0521078321e491e4e84f40268a34793e7c347e0a7c851e3d41124e1aed0dbf06e73edf8c12100a86758d4e82d73d71823e223e908008907445b0117091e4121114fc86e506f301be00e0c071e039101c901ccc3ec65f650124914ee898609088a7e448d814c5ca2c29f90ca0bcac45c7a32bc0a783cbb16ef27c3460b22bd9956b9c1864fa1aa00d8a0cae45bf0185857d41001120e853e47ff810200812040a0437021bc08700439021d012300e88074803a881d500eb80ebb475f83b18080404050244813d1f4ac33e919fe8ceb067b0359c0d8a0d7b447722f90a7d0a7e5ea8a10b87bd83e8f44afbe139f45a219c0eac8b5f0e8d053e5f43a151865505f3a0a7c8a7e5f31a2a7c20148e77473d21cf91b2e06ce0368814781b7e0dce1f09a14f9120cadf11ee4a120978a224c8075b21b051b0c88cf185983a7919d606781e8e08dbc0d38067e0288215042284f8d40eac853e42e52327d191e051e1f1ba219c0e8cbe431f25017590c280c3f46bb233ac0d5006c5057d232b90b780cc61e34af0e9e4a4327d1ace8d6a4675819e01aec0d8e3cdd0a7e42e52f8481d2c89eb03a62f8e80bacbd831acf04c5030a8770c61fc219c7ab01d1a0b948c9f428c0f8500bac8d67435a235a919d60cee033c035d80d8206a60354835981b1c0620461fa8629193e8651032d0192514fc8fff043381d190a400e9e431e0159816fe2bde7c1c08670e8d053e452d0e8710c187a3214fc88ef0290014881d3c8e9b44c7031dc193ebdfa4675834780d720d76036087e4d0c40864944b78196860d41a080d3806b803628c3700a7c8c9f465728a8d0a6c0c271c0621441165cf26a0a7c8a7e42e522e5c10ce075643a32257c16be3d930db9011410a8c05410543015100c40bd4806bb235dd0d788e964675833b80cf006950697035fc0d8a069a036481a401b0c3dc914673db7853f22a7c20148e77473d21cf95be20d97036701b441b7e0d9b06e70241978a424c81e288c2cdcfc429f97b283dab4290014881d3c8e9b44bb0315c13f69f9342850649853f2f56113d6074c50bc2479c23c404e8465da19310c92899b04c382d9c18f48e9e50b1843a93b0685a604fd81b3847ce40967adc29fa0a7c85ca42f10305c0bc00c16074b23abd0b000670053f2f6047ae089eb03a6285e119d60d7620a1053e453f22a7c20148e77473d21cf95be20d97036701b440a3c22c946df837386166bc51120d0a7e5eb6a291dd66c14f914fc8c9f428f0f5610a4005221eab83a791d36bbe9465721b1519d60cfa068f01a6408a09f934543014284fdccab5c52429f90a400e9e431d30db867581b14be7414f90b94bd2242a2814680a383d3a45cb8f51886e4305c09727b4a0b948cfa433f26dc919d6067802f1030581a3606900268a85e0264c1729193e90dc467d233ed0cfc8cff4db9233ac19dc0678067b0359c0d8a0d1a0348035ec0bac8c3f461382f78195c84d14306097b9e8ea5f390d8a8ceb067d10dc9e8c10dc82e528dc117bc05f03df10cfa433f233fd19d60678067b0359c0d200d7b3a3305c95dba05c882e52175979ec0620461fa1830120e853e42e52327d0bac8c2705ef013491a3c86904675819e00d8a06a20657214940a4c2a3a08008d76435e233ac0cf00cea034801349134c898f377706900bb19155860b812e488b4f2d02494193979c6327a0c9cbcdf193d0b964328218f818fee7f2172c8650431803178177c8c7b0cb10b96439401ce40c9c8c9e463f9048846bb9f28483a14f91aec8d7a4675819e41a1e06a806a30470412348a8e44a38251857bc241d0a7c8d6746b5233ac0cf006a0034484704a26c14c4553445bcdecc117040d4162911f49ebe1aaf046908f91eaa0ca10d0f4344a33ac0cf00d1e0677835a9e50cf28c53f439bd1cec8d970368836581b8e0dc649192df120153bf5453b9f2582e52e82409a4a2344200213492ec6e86e0800851042f92109446f4945177f0deba08008907429f2102008140438021d0101409120e9e5e34af12c0a6c063a030b089e45cb28c3f42de035d978020ceb03aca1a081a5c069c1dfc02379e29c1001120e85ca455502aac0ee20616061fa35d919d60d0f03540246916fc2bda0b00eb360800bc4e120f3c52120d100a473ba39e90e7cadf106cb81b380da20dbf06cd83738120cbc521e2881165b9cc29f91eae89eb1ecf177b70b109ee77f524c609090484510f81184249410e008740eb6430b02de866402bea09928ceb1a37040051eca74f43ba2132614fc85391b9e82a99090491340e0d04b1025904d08200a121114fc8b964328211d056402df10bb9af0040904865846dfa1b810dc28d9706cd01b381b2c06d906eb81be81bf60716071b039580e0c07241dfaaf0110b080b8f448d814e8168c85a2465f019800cc20aa646438190410ac0bbe5c5c2209d11368ad702b6013b017b48514426004f88320a32d853f25d79dfac256c23d419415be223e51ca8219610dc28b6b45cd053e429b0a1e8316064983708386dd72c12110ca086e50392039e80924977d171f04844bb9a43a90b8205b8092505ca464faef842086062046572178060521b161aec86bc4675819e03fce0d860c9309761de50315c76c889fe467581a691a3606c50677041190d8437a9068f835dc3f2690400993053e4821a295c1aee9e6802e52ef044fd414f909e8ef02178e13fa0802853e453f21729172cbb9103b2aee4876e48a9602a88402947b08e77439e239e9172e0bbf051f08a54453e8d9706cd01b38259c070c037f0366c0e503a8005df23bb951600774513c87659192e8abf063788dbc0c74082743bc23b6911d60997145f3b750a7d053e5db8a14f914fc85ca4337015442014a3d8473ba39e90e7cadf105cb814781b2e06ce036881de1457ea36f06df837383df60c97526401b0543223b6a0a8aead20908ba510ca1053e545801479dac42e59754e86d0521ca1b440c8072de08028484522f090254872ed820b94869906bb06de04ff41b3809048906437281184118c049242380827829f2eb501ddcbafe1d878eb790d9c0d9b03708386c0ce00a7e42e52ec79766a05d646b3a35a919d60678068381b041b1c3b384291014801dae8eda464ba19310c54063a208d053e51af076582b40827853f2ecc10a440ed744bb1fa5853f217290ecaa14945e3825d80c988ed74360a1b11147e0ceb067b03b690d380d0e117288ea847bc172975cc07654433823dd1a0e86864687233ac0cf20cf606b381a440d8812a90bad0a7e42e5212a812be07655d5a0866d1a0e8d0e4433833ac19ec20fe46b381b100bac8bc70c990a7e5d7c212a812be3ab410ada19b8bc28eb790d9c0d9b03708386c75ce8a7e50ad8ebac1db485201040076584c7031dc46b8913b192f3ae143ba2ea9c120c84824230b80a9d6f87659d070c9e90ada0808242219410dca0724073d043a90b908b6b02db3a4f9d53bacd829f2eac40ce03ac0457f88a8d44f2450e09089d340e880e98d120c8482436701b940e4810ea42e421268129c124a0b9485d646b3a33ac1a8e0d56035801b041ffe064c431482adc942c14f90a8c3aa92f9d0a7e45df8ea400ef0baaa44af8e8e5d3f4ea99d41c1b15254e866e750410060a7c85ca42f202f180ee88eeb5d4d0e985085c09a64348a19c0ec9412110e188e1b46cb81b381b8e072408752172116de5b8a0b94ba741d41a1790178c09a6468f21a4519d6067903628361c2f9c19322f0aea020868086a104f0c561d0f864c853f217290954095f03b2a866d41fc868442f202f1d457429f9085c3a7044afba3982e52e93874808d6746b5233ac0cf00d560360836382f9c176445e3064c839401ce5d0b42e590ab41d960775a2ef909088650472721ca11b2e06ce072301b941cf410ea42e422dbc16dc10eb0925053e4338076d50c7806c14361233ac19dc0d5a06ab81669166c976442bd12ce829f23b690ce00a7e5d15a1538747008670ecb05ca462b0e8350d848cee06ab85d910b1285e405b3879ac21d497761daf0a7e443381d950ee885201956888882222b9c14367074400e50e87a227a5d9214fc8521742d060c09bd04c6103517c637bb08b725c9081a44c785d685cb2e83848128c9e42b8215c517de0bd7177d1c0a172d05ca464ba193118ec5dfa080084300433081a820021ad938608cf6021802198e45c2e590ca08640063f02ef90c5c19620fec8b4e0ff10759475b23a6d1d3c862c031e064a845d081a829f2256c22d811f209088a7e5111044450d9c0d9b06dd01b841cdc09064241288cc737e84014242219414b3cb9cd42390787008e2094e046721721106e0e4746cd01c00739c8caf065f8a2b064748838533c12110ca0849246e3a1b911b2e0d9a072301c840b908b3f03350b879c5202bfdcdec2a993b587c7a0a7c86701c9923e680f34053e5ca7a1f6809e804014242229f93c14397e02492371d0dc886e54373237391b2e0d9a03670367c0da20dbf03820389c1c8c0def03908366c1bce073e04832120972a008c7046303f580fd80827421003f3916d40b8f42e4ad0bc170e8aa64663014a444e2090743ba01d581eee8f66513c830bc112c319d42429dcf910fa1b380e4839761f9d0b9643210336d0bec169208028a7e45cb2194116d4357212aea9785171e8482432c814c8197e05c106dfa1b811fac0d9706cd036580e2c0e4e038c816140b24b316420f01580104e8bbe421002f6c0eac07ec03ba03d594f861d3d5237103d0803053e43f60782809e807da07cd03f587284077418e78f779a178aa687c7a76d47f7c1211118e090646dfa1b851b2e06ce06e381c50222284925c9aa2da946fc29f94bc285304abb077403f6078280f34053e427a392b831c92e987cd0e4903b2007da03f423f5846de8e2e0802865056f88e42422229f4e036701b84120c8482422c8233c08e808e71238a209d1b8e841402310365c1c8c05c942e4217000cb0865905b737d08200a121171788d9706df81c100e2209064241211c808e808e7024921b910dca86e646cd01b381b3e06da0378037bc1c6e0d9b07170379c0e20082742c20105008c40837020f01f681fac0a7e47bba3e1d1f9e87560316089e40c928c6f031d03f39113438cb055322e594ad08c26061783d9909e084f144d5a1380133485f90db6217142d0c29f9193e865052b4230bc1ecc853c032c219644f862c844657274f412ec154e0d8b048446e38375c0924840145cb211c80b820482527aa36fd1b2e070a038b038d81cd6058402d122fbc714e88560ad50a7e4254a42f59c741001120e853e5c45a2058102e0917077d03bfc0ce0388e057f8e23c0a7c89ea113c8e249469ae19a0ef0b03c11b78c9791a6b87e91c521b38469a44460a7c85ca464fae1510ba80baa065581d88173e0670057f827a80a3ce1de222286ce06cd81b841c3609065c0504829625a1b051b0c8d874675819e00cf20cea06878346c0cfc06bc034885dec187e8c2f1c2c385b8200a44453e9c06ce06df01b841c2e0e1b0483212096ff08d6647b29d3d0e8184c9820028f653a7a04c6398904014242229f9172c86505bf7044450d9c0d9b06dd036f80dc20709070b8386c0e50090642412233c701437fd5bfc04094104e88ce4210011c011ce042c0214812490ae08ade437221b991b9c912c45e7836681b3e06d10547829780a600bbe46f78379c0e7c1169032c22f6c22a033e2066302bfc0a7c86701bb18d0943c1438164db9b6419bb108afd702285a61c0687c683d621ed1523690b53a7b37ff1ed50c3f4972a6d28200a1211118c221f0413a124908580dc7456f2365c0b20864a185e0987486337f80200a2e59104e842c613f0401440d810783b2c0ade456b211c808e824714fca1d818200a121115fc05801a0a824190904845904678de7108e42df10473811d009248dc74372a365c0d9c0e3a07230366c104e84140463011883c1411501bd4219640a7c867003e703edc0800853e42e52df01096204b204b383a3c1e4e87925b252295941ec17296f588ebe02e605da51aec8d77435e235ed19d60cee033c033d819d40d0f068d01a4019feb1321ffe31a70b5307c44757b7a68657218e8324c194116ee7a1608008c9f52b429f0c0c2c081a4e9e832b9098c1ab109a50484429f229f9172c86505ac92d805135c369e1b98087886e7a37524231045406ea68d9706db837dc0e080e460553212980a780492437221b951b9c8d9a036701b440e420df6039401cf8685e065845c7a32f816ce113044b7025f8177c8bdb0bc2814786ec4376303e7010010b94b75c425903ced1e7485a63d7b36db1f750fef4bb4a3e3d607c06bc431e178887edadd514320303911b82325d18ac12ce227d3039457f24f8090904014242229f90ca0b7014253011c04a9aa55d4553219800e08870546cb836681b2c0daf036e0209d43cc083b09cd0484453f211c40a724a22080085ca42aa015581f768fba43dd218b00b4c98b214fc85290547829780a6411500200212110a7c85ca4f050d9286d4637044238812491b8e86e446cb836686dbc872102de02e1d198c06701b858dc191554055607dda3ee90f74862c02d3019312ebe16661fd6976947bf2c0f80c5849de1fb6b03969373701429f219c1b7b410050908849246e3a1b911b2e0d9a06db81b78119c881b11dd048445cb21941129c047002528db791b2e0ddf06f7039381cee0742032c233186ce88c26030c02ef9177e36df07dd01d65b134db6db6e438e81c8cce16198cdb46080085ca4555015581f7687c242d3018f03b6a975f166d36ca475f03ad91d36b0b3113c893050b342e596d800b8f52f0a39190d9c0d97037881ca01bdcdae6172cb336471d2365c1bbe0dee072701d086ce88c26030c030fd177c8d7646bba1af11af68bbf0675833b80cf00cf606750343c1a340690067f8b130607287320a7c87d147cfa19c00b4c97de08028484453f219410b0c08c704630d9c1129c04a60238811c0094a3366510fa7748104e8529029901b380d9886d0432c21be01d0e0d9a0368833180de0072a0f05045406ce8b64a06130d904172cb674461301860177c8bbf6c6b0b964278a336d0bf0266a08028484453f22e590ca0849246e3a1b910dca8dce46cb836680d9c06d10382039181bde072106cd81ca0204a073e0413ad80c154c9e674294814c8184c1e0a032c233180c300bbe45df8d92822a036416c6b040042e5212c40964096703c927e4d13f49e681a3f0907429f2327d0a4c0a4e03e8a1f050ce0063c061fa2879227435da1f6e053e464fad8991d7c0eb6474da3a790ce0063c061fa89e40c928d7643151341829f217290ce00c3f46bb235dd0d788d7b4675833b80cf00cf606750343c1a5c069c06b381b141a34069006af0361819fe2c4c02eb2327d1ffe21cc4657216a518ec0649431501ee113dc8d7614fcb5ef0ca10484453f219416bdab58319b3012491b8e86e446e72365c1b3406d10382039180e42073e0553214f0685e783209088b964328230d86b90894e0253012946ba4b58705c7a39191c8e8d9706cd036580de40dee039881c003c3809ab02772299d09e08bee06578619853f22e590ca08c360553295350e088caf06cb81bc90d74100509088a7e45cb21941186c049246e3a1b910dca86e646e72365c1b3406ce06cf81b441b6e0ddb06fb81c101c740e46036d01b781bde0e07039081cc81bec0de7039f026ac6b300aa6429c814f0685e08ee432c22e3d1036042912e7232f82260861945d704c1853f21941151e333618b925f085c7c14f914fc915819b10cf8868e48a8f1ab781f380ce007f069693478599b27871204038ea0ca088c71abda887d6ae486ce033081c04533c121109248dc743722365c1b340dff072301c85a4cc1211129c22e6443f0484453f229780a64351344630d5286ac80492510fa1b392f0c1005172c8dc74372a1b991b2e06ce06cf836b81bb606f4038601c600e5c0e6706cd838b81bce082742c281358085832e4056fa1649179c31ae080284844328217140b20352d02492371d0dc886e546e72365c1b3406ce036881c300e64073607430366c204a073e0413a196108583518056fa336d2266191a08028b964238811c0443e88274367036590d988e66074387c951b2e0d9a038601cd86a300cdb432322fbc22662b7e172c8c36030d244cc0bec2b7e0802848445cb230d869ecb336471d238ed0e3c8e3e46cb836680d9c0d9f06e381bc80e140e1a06dd01b600dec0730024921358119ca1e60238020ec083cd3760802848445cb230d869b2894e023809785171e86ce07232391d1b360e17070d8365c1b3408274379037a81cbc0837041d8107809ac09c7460fa2eb80bcccc860802848445cb21941186c049252942371d0dc886e543732365c1b3406ce06cf836dc0de80e46039701b780de006fe06fb0379c119c8b8f427c0135810360837041d819a811dc89c7428aa307d175c1332090886505a4a012491b8e86e44372a365c1b3406ce06ff838e81c8c07211a4c83f6d6074333605c7a2e1d198c0caf0533a406066fa22bf4eed227283282231c14ce8caf05b59a6f8242225386916a21f446381b380e0207240f058a67853f2c0e869009e1c4298036591b368d970367038e8666c978668f00b8f4723a36680e000a67432c8782995cc19410cc233364533a38fd0da21c0a09088a7e43282878868a60aa64a9b81c110e0a870646cb836680d9c0dc7037901be81b5e06dc0377039780924a4c8026b095354abab366027c81964197c07f003e734268242214d0094c049246e3a1b910dcc8d9706cd0367c1b5c0db706ed837dc1c740e4603970381c0e420de7026b0d0bc171eb2c103e70d0b9118e0eaf029f219c0686487bc42950f57829f2cc4d14741ef248be19420ca08b77465f032bc0cb207f0053da14483c14cafe08008907429f221bc08700439024603af80eb2874c475b2c2cc0ce00c2f0f00077a861fc121114fc8dbf437021b850dc48d9706cd01b381b3e0d96036c8371c1bae0ddf0379037b80df40dfb038501c581c6c0e4e0398839ac1cee074206d3036bc0db806ee06f501bf00e000719071d839581cbc0734038301c900e1c0492449d8cf540b0a115819f082a9914ee33d659eb853e829f229f9151e33da199b02e3d44c2cf620a7cb35019eb219c18abc3abd9c6c100514fc8650423901704171eb39859b322dac3c30065851f52ceb53b780827446302afc6776228c4222a2978137e33bc19dcacebd275c3219267444cc159c2b7e172c865045df28a3112fe09bf027082f690ad805a444cd019a44ef41005172c84d6044da206c492a8acf022201908190c05a245df213e416340b1b02c602b7d0bd005e602830271c533c29f90ca08584127aaccd816ee85a24553232bc159c053a0c8b0a7e42c28456066d43384453b88984154cb336171f0a7e59b10cdec154c853a03f80cd210a7c8a370f890a7e42e52327d151e333605c7a97850b7805c20298013e03b7431df029f2cd2114740a370f71335019b10cd990f9ccd924a9a8b6b4abb0a7e4547b360829f219c1782c1fc00a7cb34842a28194166183316032c2cd0d0b8404200238012a51ece844606179dcf853f2194114ee22610ede02a99171e866166870a7e596f214a4151e07ce667f0401453f2209d118cccae0a7c8a7e43380ccd4666c25e1432c814c80a60caea489a194208028a7e43282cc30662c065842e10cc7d3b780827455f8165166480c6b452f01408088a20fe172c8bae05e702b5856fc7b503544cc4d1eceb2fa46178225808e21dcf4254a108044dc1941197e0661164f053e47b3a30bc21620c3f4bbd84eb86bd410050ca088c70463013e0104e8470197a0299d195e06590330876e8171e85bc11308cbe865ee1fba0a7c87c445350f6783e223d9d0c78b96a08028a7e461b014c83e4a9ebb52f0a17080898085602150164015be851408998191925ec30d8157e0abe02220307c0984271e09088a7e432829535154ca55d432c814d00a7404a80f0c029dc197c04f9026b01f380a7cb2bf181d014140ce00907429f297753e1a2602448d29a8514ac9a7a4e309d930889053e43380cad13b260462181d097751eae92ce13012305cbb141110119ca71802822c0e809828bbf4bbb0484429f2246c124c0670645d1aad0d8b0580194a239391c9e872843952365c1b3406ce0368836fc0e080e3a072301c840dca06d00483291b8241429f964da8dbf437021b850dc48dc6522f2365c1b3406ce06cf81b440e400e77037401c200e0c07240387039d864f60aa65922a22fd93ac121114fc8650424e029982f122e3e09088650424d01264171ea49343350ac9d25dc1211172c89064241222fc09340461024c8a088177c8bfe192da365c1c1e070c0737815944ef4193a0802865046cb0371c0e4024710413a215c0858324d05c7a2e1d19ae066a4f410e474392236680d9c0708070d8159456fc96494764100514fc8b96432822a3c19ac065853be02ef951588bef05ff03178197c0adf53be893a82e52a3e147b29d3d04c78269912ec175a0908853e453f219416268852905478126409380a5f029882998126c25e90483236fd0dc086e14371237191b2e0d9a03670367c0da20d96036a01b641bdc06fa06fd838780e2c0e360727039dc1b4c06e8038401c480e320734038a01c900e1c0e76027c01961198c317444f502bfc63ea31f147ff83e99515e964a1ffe0ffb52c9216003f941729193e865058e7296493d140b8f42c0016140b78066a066b8c5c848bc2f0518d00c55c63b88c070302840e43db4c0e863a4853e43bc21da91dac8ed7513c86f101474868e0f78853e451d089e5350c3ffc1ff40ebb077b81e801f7e07be4200a14f9172c865047ff82b9844f2317f051d09a85633a0f6b58d2a1658634e05a942c3018b00b080649463783f7d62e48618066b82ef90b428abb0567815e1104e8bd6107f06ae513b8d5e87ff816141fdc85a607f522c99164e8abe18d704004483a14f90b948c9f4853042c4185e091a461fa29b8112e0d7646bd233ac0cf20695035401b141a8c09d7465722a390c54093f0324a2bed0be00b2f0213056685cb230d848bc8c7b05df242a817fe0c9e45eb815e00b0415c662e29e8a4903225808030fff02c281fa90a7c865052c922e3d15fc066a066b8c5503b2004f403ed01fa11f340401512c01fb00a7cb15707eb03d991f9e8f77451d1e098200217290962bc6a08028b96461b0b9110c9ca48042fa02fa817b609de028a8160522a0044e11138209d0840085b446781f680eac313d03e8b13c87cd313b83f421fb00a7c879a07eb01dd01f0eaafd1eef277055c00c0986070b1200ec8211840b6c09064ec1a36fd0dc08d9706cd01c580dd00708038c81cd00b0a8922619e303c181f0c2cc62000f3b07dd81f440ff01158057f8121114fcb10a424d024191b7e86e146cb81b381cee070661a5310842c0303a853f296940b928aa64723214d01b2e0e77618b05a6079d03e7c1f7407f608ac02bfc09088a7e586c8c3bd093409064370a1b380e0c3049154d0401429f2924d0d9c0d9b037082419090488bf02300233c104e902507bd21080085807c5428c8c34186d418a844f219266138c2c614fc86504657816e04a4c30d012d282a990a68c3160b003f6e08c205b60483236fd0dc28d97036701c800e4824bb4927040142422c124120c8482445f8118009340461024c0233c6078303e18290a2490840042c185821d650b4c3ada61462e5a0a7c8a7e43282c1e90a780658432c8c26d0b4c0f7a43e2a28e861383f6e21d486ce03848386c0ae08ade45e78565982e0b96829f22e591fce87c647bda18b0146e2cad45df81fb90b001cb00875244b00b9286ce07232391d1b7c0e1b0394039a81b2e0d9a02b822ef90c6c06f206f7039fc17cc113604d5a513981d22e590ca08c3602c0043a90b9286ce07232391d1bbc0e1b06cb836680ae08ade4379038181c3c0dea038903978179e04d6053da2b98195e0aef4261013883084160021d486ce070d81ca00ae08ade45e782ef917b6ab7a14fc86504812a29d80d9c0658439101c9125dc365d0c9436fd0dc2a5ca46cb81b380b0007200392092ec492685b660750fef42d30feb8777216983bc43f6d0b4c1fba1ffe0fee42d301fa91fd484610483236fd0dc08d9706cd01c580e32058518140fdf889e0649855d016e4593414f914fc8fff02cb0ac805be22eea4473811d05f062fb40553214d05ff20ffa07fd83aec1dee07a007d303efc1f1c8a3718068be203f542e591ffe08bf048321b810dc48d9a06cf836980e1c115017ec22bf81fbe87ea42af011083b2c05714eed883f83282bf75117e0906437021b851b3406ce037401c640e482fe157f4216e00b6c0658466b2f7b8200a24e9171e883a059f82cec164cbdee0ca0af0457760335832c4194157f02d74432c216e16cec19411ffe08bf0483236fd0dc086e246cb836681b3e0e06037401c641cfe070e17df03dad14f68cc6066b0bc115f8005a942c32faf835729de46af429f90ca08fff029e019610fd48fff17da8bebc7f54b7dd71d41c1957e486ce045f81b84483429f90ca08fff029a0be21082808bf0483236fd0dc08d9706cd038180e2c0e3603a101ba00b082f9907b5a14f05bf21962172c865044e704ea514f68cc6066b033680b428ace05df22efc44f22f155216218a418ee19260ca0abf816d5019615bd8b5d21c4e871446cb81b381b2c0dc70370891c4483429f90b949e7e42c002bf85ecc853c15fc2bd1d22b02f05020a01748174e0ebe077d01730173c176943db24b94e4541941186c065856ba216e0117e090646dfa1b810dc286e246cb836680d9c0d9f037d01ba01cbc0734073f81c900e1c04f9049d22e3d08821784059f0b0a40c2206360cc50484453f22e590ca08c360663032bc0a782bf848ac022fc120c8dbf437021b851b2e0d9a036701bc80e2c0e3606d3037a81cbc2493426b02d9c126e27180cb6218481d5e0ace056b82ef9107e8bbf04b70bc140f9c2f1d4ea80f6f8200217295e3284b23c9926cc578aa22585e243f6e193e8cae49761ed583148bc3d0c1894d20a7c862046bb235dd19d60cee034904ba10d9210e009a913a70f630650577ca32bc57f088bf048321b850d9c24815249a2dbc7e7419411ffe065856ba222fc120c86e04370a36680d9c06e8038a01fa94b9485b832d30a7e4328230d809048dbf437021b850dc48d9706cd01b381b3e0d96036a01b641bbe06f206f701be81bf60e06038b038d80e400731073581ba00ddc06fc038401c640e680e7f038301c500e48070e0553214d05c86a5ca457f0ba245d6e065856ba216e0117e093a42210bac42c0c1941195e0cda1249a2d190b6c161208028b964328219615ae885b8040d822fc1134093a441d01104083809ab174b82d1d58520adf42c222ef90b2a8bea05f3018d013be04f84f930b96461b02b38177c86191746029ed09980a2e427c2319c507429f90a72099a13bf040145cb21941186c0c6f066b019610cb205b805c7a16f01674059e173a222fc12748442041d0160515beac293da704014413ab68c193eae4407cd03f580fd82e5842300b9880c6c06624305045405cb2862050c60d76829f229f9172c8bae0322a14e41ecc89e70617897b064fc29f9172c893a56788b939175c0645429c8289c089c216e172c8c3605df2321c09f204c10503816050c6c05740cc5046144910fff07fd03fec1d760ef703d003e981f7e2e350fd50650432c2b5d10b7429e712752dff17190afe16ba41941082808bf17160169119b42e1a0800853e453f22e59193e865047ff82b38177c8bbf1702a33180a780a76066d03dad1f1c8b4644f3828dc0b08858602d4a1ab91abe8ceb067b033a81a1e06c50e4521b101034905f4657231dc09900649431523f6832821961170c0b4642c2216e9679c19411ffe0cd6032c2b7b1117e29e7139f093a85cb216e859e60abf05df22b396c4439dd480c8d970473836fc24141005172c8c3616e5812091b7e86e04370a1b891b2e0d9a03670367c1b2c0716071b01c800e32071403870209d159e0b8602d12161108c205ba167982ef917ce0adf42b822ae82c1410050908853e45cb23ffc11ce047402d00209d1f1c8d96436628f94146e0d9706cd03fa91b7e0e0f03860399c0e6c09064322a116408c0049a05d702f9c0f7c8adf43160b25c2b2c10051cfc8e7f46cb836681b2c06e0204f05b816c38b674090486e050caad9a8200a239c167ea2ae08028b9646dfa1b810dc4a5ca46cb836681b3e058006cb01c200e1c082745678b0a4177c856505f38adf87ff8161808c205a944832357d0dc086e1467b036680d9c06c4038c81c90171e8b3a0593a313c3c1419260802865047ff8b36809048dbf437021b850dc48d9706cd01b381b3e0d96036a01bc81bdc06fa06fd838181c3c0e3603900395c0e620e77037401bf00e100712038c81cd01cfe071403920396c104e8658432c8b4d45a8085b8168ea2b3c566c85860230816a512748d5e443d819e169f43ffc1ff6b4960a7c8c9f52e522bf85a4a8cab03b103bfc13d49f1a0b948c9f47ff8301c0c080ffa52e52b47515fc0acf061d2acd90d788586033c035782d4c3ffc5a408fa652e52a2bd68ec3ffc59de07ea45cb230d80b7025ca45c7ab44012748461159b215a4177c916e15fc85818200a1211172c8c36024c0b3c413562cfb159b215a410ac085a05df2186413be0a7b525fa13e118ce066245eb0a0e91242167059e62255431a016550cc48aea158f116e06330595861b0221c2c0c3ffc159e2b3642d22161808c205ba02d4a24e90d5c8d5e4675819e00d8a06bc064fa32b922a00b8650eb22bf8f36c10050908853e432823ffc11ce04740413a90181b2c86cc46cda8f940cb08d9706cd01b380cb20dbf06ed81bd00e180711072301cb81cce0e7e03908387c120c845902300126809302c8107fd03fec0f400fbf07f523e390f7c8a3703160b2843f54327d590806494360a361919d6067803628b0010d780cae43330c3f85cb23ffc1fbeac97057302e180af0ab5f460d82b385df414f90b948b9647ff8156822dc0bbe431b02f6c349a9136030503d6d12de052a12f8027fd0bac91470d330c9f431d0910c65741729172c8fff061b02e3d21d485bc059f02bf8584885800f050b0a4177c8636026102f6c431c91500305018450c4084e246bb235dd0d788d7b44d3833ac19dc0678067b033a81a1e0d2e03540359c0d8a0d1a034d01a401abc0d86067f816a558642c4716258b105174e0ebe077d0173051683e3e0b948c9f431103118324c241d193e8525052701ee50c5813fa080085ca464fa32b9587484b204b39f3482e52175918ac0649431d03b680f7089ef5219040042e52327d15540aab03e501f801f8e218a15ed0b9648b702b7d179c05e6431d0fd607cd01fb00fb4053e43cd013d00a7cac08031b086390c14062046bb235dd19d60cee160021a681f9c91360f0503f3d1eee8f56462b012f00a5427fe177e05ca464fab00119d60d76061fa185115441729193e8d67036281759195c8c274da50c1b36d90b9643282aeb819ac0bbe45dfabef8200a1c1120561c1a08028a7e43282af6009048dbf4370a365c0d9c0d96038b038d80e0c07240413a2a9919b40b4642d221611159e248142db0b8f8200a12110a7c8a7e42e523ffc11ce04740413a365947ca0d9715ce236fc0e080e46059f02419154c8460024d014f0171e0f6b47fd03fec0f400fa607df83fa90f7c8f8e44f3828e80c580c2f057f889e4187e864946bb231dc8a44100509088fff03210ae405738856905670209d1b2c8d9706df83918120c8482424d02cf8171e1faa08028a7e43282acd91b2e0dbf038201209154c88e7066d0ad7c413c100514fc8650423088f94120c882746dfa1b8511ce056906cb81b381c6c0706087f85a48200a29f9172c865047ff8a75c1ff40ffb075d83bdc0f400fa607df84540541e2a30158baac8056a02b584657818f80c9c8c9b45e702ef949c805f405532336856be08274473a2ef83662367947ca0d9a06cf838dc1c5e65aa172ca8fe55938ac8c0c9c8c9b45e70ad245df410051cde8e7646cb81b441b2c0dc6204f048445cb219411ffe28ac43272a3400cbc05f4159b2365c1b7e0e0f038882419565e0564024c015e47efc10051b2c0716071b0209d0b0808e7168f0401461b0120911ce082746cb2365c1c4e2c1a172c8c7f13d70aab85df4100548bc2439204f0e4e439421ca91b2e06ce0368836fc0dca06d049190401429f23ffc1fdcaa96147f2196455ba8bdb157e239bd1cec8d970368836581b8c0827448321209084008e602300233c1f1c87be457f8146556f410050a7c8b9647ff8a2b118be07be43f522ff80c9c864005f783e390a322ae346dfa1b891b2e0d9f06cb01c38104e8570421002bf93e141209119e2892421002bfc518c9ef608028484429f22e590ca08fff15560aab8177c8e4e4727a1ca91b2e0d9a0368836fc1bb606f4039b01b40120c84824413a116408c004980210023980f7c8c8e07c72146419368c4f032f0130809cc0f5b44b7814a813fe8699434d233ac19dc0cea068fa8f883170a06864dc1005172c8fff0737a1ce10e74a7ae06cb836681b3e2480123c839381cfe070e02412209d177c916e0216018b84f44198a08028484429f229f9172c865047ff832bc54ba8e6f439c21ce50e748e7646cb836680d9c0d9f0368836580de40e4e06f501c180e1c0dc60413a2a99120c848242100215c085808e6066b014f00cd80460024c03e391ed684d603df22bfc27528519085881fa92ef627a005df22ffc15be85ec0271010c839803d6e54660401453f22e590ca08fff151c8241909048460023081fa954888bff03272327919ac0c7e05eb82a9951248706421601b381c362b7e14fc8b96432822ef91c9c8d9703820399c154c8c6e066b0c9b853f219410dc2a48043670335888143ffc18f627c80c9d04014242229f90934090646dfa1b851b8c8d97036701b441b2c0e360727039ac1cee0706073b0209d154ca9e2432823ffc11ce2a16139f065885cb2194119ac0cda1240219390be8169214fc8b964328222fc120c8dbf437021b851b8c8d9706cd01b380da20716071b039381cd60e7706d301ba00e0c0e7605532a79953ce093a54f5a32f80cb08cd6066d092010c9c85f402d0a2c682c242e59193ca8ac14ec0bbe87ffa9e387ff8a788127484421fbf065047ff89dd00ca08fff032c232f81936a8ac13c08c8e82f417e885cb2194151d88afe14dfa22fc120c8dbf437021b851b8c8d9706cd01b380da207200727039dc0dd00e7f038a01c901cec28e651bd0a7e43282a08853328caf1405a31ec49c825874553211800a780cda0483236fd0dc086e146e32365c1b3406ce036881bc80df40e770377037a80df80e5e039a01c9049268e76026b09dc916de26e3089c25dc947f219640b70053e427a0a0d50800890742e52327d0ca08bdb14452a3444a4808cf14562a3400cbc0c5f14b30a57d15540556075381dc40f9407e007e381f691f768bfe0327231bc52d68ceb06bb030fd0c2c0cae436321b2119dc0cf606ad81a294b44241d1a1e0d5a048d22dec59bc100518fe08e703272209d17fc291c523104014483a14f90b948c9f54a1231180c480cab03b103bfc0fd887c043fc22ff80a38290b03272209d0c80042003e4aa318519a8ceb068781a7012348a6b143d28b0149f09c24524aa4be0802853e475f05da51efc8d76435e2147019d606781485833a80d200827421028f88757810054f86290b0e9e8209d084008e6145109ef43de410050a7c8580148e01d581fac0f774413a14713e3ca4242424100139c61d3810350401461b016051c4e871546cb8367c1b2c072003928209d444a2e3e12ec27fa1b2ca4e80d990d9646cda365c0d9c0dbf070781c441c3e090642b201260db6419410cb0a8a8473d2a27d0d9c409608009d3d040d212e84d34241d193e891a452701f280fa807b9544709fa853f296944ff68aa6445f8972848341941195e280b463d8924d48bc0b6f061b0581832c216e051b428d8177d062e08550662925da31fc48bc65a6172c8640032722fa851741e95437c31780c64a2a20b003abe0a7c8cfa068f026990974109a44ab9b67829f210c83a7a909a433b2255c16f60a6b02251bf48675833b80cf00cf606750343c1a340690067f85dec49409d3d02631cd491a6877482c007ce86770355c2c54438c5cb4209d171e90b71b2d065053cda196108c20e7751760906829f214680a381ee20ca084600483236fd0dc08d9706cd01be81cee06fc027c8196118be141608028827495a88ee830b066882002172912ec04ba206104014328212091b7e86e146e32365c0d9c06d106cb01c581c6c0720073b81c901cec0827432c216e0171e8b87463f8a1c519368c5e0b090c7f02b48b478200214f914fc85ca464fa1941096204b204b30259c1d1e0ece03ca81e88100e28470793aa0f5119e048246dfa1b851b2e06ce073b81c180cb08aa6432c814d00a3404d0468f21a4119d60678034e01b140d781ce50a1d0a7e4812a1b381bcc0deb038302a990a7204d60f5407908483a14f90a3404d0468f233ac1a1e069c47b50b9645df29e451c9c8e4f439421ca90b700d9706cd01b380da20dbf072301c840dca06d004832945424142e59175c280b13c8a18b80b70281a12920c9b93d7042a80cc49a4d073f239fd0e808d9706cd01b381b8e0e6b0370093204f60241a09088a7e4328232bc4a5c8cd6033502a990e0c8e0e436701b440dc207260483212685c7c100509088a7e45cb2194143ac25a50ec702a99104ea5ca04832120908c0049a0230810a411cc08e70875217250d9c0e464723a37780e500e6a07370365c1b3406f206f7038181bd427d545d708cb519ac323a172c865045df2439d09841db1432f01398195e09ab12e722fad2e1492fc53dc2ff83f5410813e14241d0cfc06894ac127bf193f0c9f53dea74f519dea2a6455d04004483a738c103484ba04d3274080d20891a4bbd819e00894067e08a3048252388c8e8200a39bd1cec8d970368836581cd60dc60413a120911ce08e6191d05e6056f87ea85ff019390bf48e6f46cb8e5785cb219410cb0a791473ba39e9175c0d9703670399ced8c10050ca08658473ba1cf11cf48d9706cd01b381b7e073606cd84094465a848251ac8c8e83f522e5948bca77c37bd083a0acb062e05ff8c9e85f78adf8675819e01ace06c5035e108d866b091783f5414152f9213e614fca6960483236fd0dc086e146cb836680d9c0d96073b81ba01cfe0706039202a990a681e0a0200217294eac84b1025901e540f4407a53d7b0fff138903fe81ff60ebb077b83e981f7e1150057f8241d0b94865047ff89b184e440658432c897753e1a0b97048d28afd4e7a8b761fbf04004200a3ffc12749f32443d833ac19d4069207efa221c08840f5b4413a5dec182e0420031026dc810348d774228225e819dc0449034a026a84ddc29f91ffe0cc6053b014f0457e8f8e47b5a31dc099075b2172c8650461b0139109c486603b09053e52e522bf809e826dc138521fc90b001fb24e0e87ce42c00f9a938223f590b001fc20b948650537e216e00cb08cc6115fa2e5d3044172912748b8f5249a16f00cb21f0d12eea2e5c457e9f324675835380d5026eb0757815c9374415d00cc48c4f459309074775824690c2c044a15f5048445cb230d80b700937136d2761027143edd0b001f6a09088a7e4328216e0126e06584272214f026b41729193e8d67036281b28247e175a14fc865042dc02dbc0cb0853c1ecf053e47ff83fe81ff60ef707d303efc13d405ca432823ffc4d4286c146c3233ac0cf00d67035e01881187ea6a845cb8305c457e8fdf47ada3318110e065845bb093a853f219411ffe25dd48400196422003dae0c988c97462ba4bc829f21b051b0c8ceb033c0343c0d4493120b721656120e8484429f217291ffe0459045f8118009340461131c83fe81ff60ebb077b81e801f4c0fbf03df23fa91474062c032621b050d848d864675833b80cf00cea0687834581a5c069c06a701aa00d540d67036281a681aae06b1035d01a881234a65402eb245404cc48a5702950306891ac241d0a7c85ca427f2857813de8a6b063b82a390a20893e049f817c417bc5d9622a0053e464fa98f5150c0a7f052b832b9080085ca47ff816d00b128b174583a1790156c05be0f35a20693a5409ef446d84a4829f213f913de8a6b49890400429f217294c242615451d098744c54260d42aa015581f74862c0326244f42c541729193e8fff03110311c0ca407f6432621b0919dc0d570358816d02c4c14f91fd6862c0326236190cf006bc04f5176983e003df80f749836080085ca42588259c3d063cea15fe260012fb8981822a023d8125e238b829f213d04c048c5745930f7a462b22c9829f228dc147407b84812a3ddd0d9c10ea42c007bc8483a327d0a4a0a4e07cfa1ee50c5885aa0bca89ff46b7a19e469b430fd4a0213411aed0484453f212640a62090644d5a36fd1b2e1bca0ca08724073d043ac5c7c8a8d1b84121114fc865045c7a1270093405b602dc02a994a180c6e432c2130414ec74d6080288e6042b8277c53dc19411b7e86e14827a365c0d9c0cda073b9ea98200a1211172c8650448321209117e0460024d01184104e85c94875223981c8c86ce06cb836f81cd407391196a371c1bdc0e060327294e117cc251306578a7b824221c191c1c86ce036881b840e4c875e0802a5920888a88880d9c0dba0370895d5120ca4fe040d888cc467412110932049c3b070c36036c837b81c0c0731044d029ed0c32277e0908a57a43670924d093405b6048321b811b8c8d9a036881cd01cec86aa0dc20e6a039c82419499e326e08028b9643282366c0dc20e6a039c88cb5104e8906464da2eb8197e922a08008c3f515701af110349d3d033c0131889ac24692ef6044a08a10484453f2954d0d9c06e1024121298129c0aa64ed10b8f8242229f90e0c07240553212a05c7c121114fc90f5129e21b380dc2221f024121298154c87054707236680da20e3b039302ddc5c7c29f90ca08706073d1f2085cb294b919368bae18dd0484424d0171416de090652860f57824228cb5490006ce048321269249c19410cb08e775274073c8242239bd0e728e7646cb81b380da20d9606e381c800e480dc60483212090934247134df22590a7d040144832120948e224885281810a44efc12110dc086e146cd01b381bd407240272224dc5c7c100510ae23ba187e86684be58d76824222419140c0c9b4737a365c1b2c0dc70f0e04928242212091b7e8d9706e381c581c6c049242c2017045a341704168c8b1a171f0d9706cd039180e4269be08028484438221c150e0c8d9706cd01b381b2c0dc7039a01b840e72090642412326d4914082742380124908c0046118dd048246dfa365c0df40dfb26c310df12350906526184828f0e0118024945dec5474121148e440960a7c8a3a46df04824bba8a2e830d1f52925ca2c88328232bcdb2417290bdc0bdf02f8030fd1aec8d77435e235ed19d60cee033c033d819d40d0f0354034680d200cff1250a1001120e8438021d057c8bbd810010a7ca3d94e9e8147008a484d14228a10583a54887f12f705c0056785a4853f219410e0c0724073d02a9921ec2e3e120ca471090508c602310c6e8200a1211092488ee445f81b794356209e1ffe1faa172c8dbf46e32365c0da20e4e073b232a85cb236590da08d970368839bc0e548caa08e28fde080284844473a3f98200a121114fc8650521da160048b2082742380239c0924849a024c82e3d154c8cda170f0dc6522621b4417fc0e760c9d0484453f21941120c84824463022fc092484a604a702a99171e866116ef0b9646dfa37191b2e06d10727039d8177c8bff0c9d05ca4362a363919d6067806bb035a83bcc30fe09089d3446b10b9646cb21b411b2e06d1073781ca83814193a187ea2ae035e219e00d208f660800853e42e52327d0ca085d646b3a1ad11ad48ceb0677019e019f406a006bb01aa40d120d4f06c701881187e977b065721970184c04480547219640ae40451429a0196108440cdb42de0af7839c88cb517fc193a08028484473ba39e90e7c8d97036701b441b7e0d9b06e702419090488274239022fc249414f911b40a6b39230907429f2295c20368c5a0284829ac09fc845e1235048446e385b8886541188118c3dea09088d9646cda365c0d9c0dbf0372824190904846102390492915f0a1b8e9e84d282002241d14fc8fff04538115008aa0456048b03b3c0ef40ef7477d81e00100c048803ba28e9c472e851811dfa14801db4a370463ba3a9853f217294752a37042f7017c0187e8d76435e233ac0cf0069c03428361845ca0a1b076d228fc1daea2a34315064c84cda2e8917104b2864bc14f916ac0b5a05af81de11ddc8765451f08dc14546a36f0ef50325d0c4086c2489ca2f491b6a40291cee8e7a46cb81b381b7e2381424128e2846e0a385113c8c97829f228dc14740eda480c0ed7863b831d81db484740ef1053e42e521d95147c2279064ba8dbc46e0a2a342f702f7c0c701f044675835380d5006b2465f22de193f0c76031ca2bf82e528c90187e8d76435e233ac0cf006a803590359c0d8a068506c30175946aa8d6e12b6866e131c22f10a7d053e428f0c97847388278483243a9093444460b948c9f45ef88cc50c700c760657219651a641600775c3ffc0ef08b7f057da1118112c0ed6519fa1b380dc20482423a031dc76d4121114fc86504372837680e0c0724073d019610a7805c0085e82a993d14124a0a7ca3270ecb0fff05bf978e85cb21ca00e720bbe432722f3864dc256c375c866e1b2e393a0b948c9f5183a17b8198e05d646b3a35a919d6067806ab035d81b1c062046572182845e80eeb47772160016d40aba02e4a39191c8e8d9706cd038780e244a1245f00620518081729396ca2a7193f05ca464fa19680c2805d646b3a33ac0d82192212b611420b948d7646758359ce5b4327d196e065a0b13051142a00a1f82d2212091c6c8d971b7f08e70239079f8249414f9146c286e21d82e3e0a7c854002a0a19b864fa14603d4022dc115fa194516541729193ea2a34f81818300cb4064c43612361919dc0678068d01a680d7804fe061fa25ec17bc13424544172a44f219320a7c85ca42eb2359d19d60d76061fa14783e088626452a8a7e14d6246a19d48cef4675819e01aec1cef0c410d8e035b223a8bbd8114945621b7d0881090744970249c58bc33a919de8ceb033c035d81b1c8a920bac8d6a433c036390c545f3861fc48ad0dcc175943121ed41acf05ca464fa32b93e088ceb06b387f9c0bac864c48a2904382e521b151b1c8ceb033c035d80d820d6a08f486208200a29f9172c890646dfa1b810dc28d9706cd01b381b2c0e4e06d301c000e0c082745df22a9922ae20fe0d828d864675819e01ace06c5035e223b830a0c3f8200a29f9172c8650461b0209d3cce885702148303c09dc89ab42990196119ae225a171f048445cb230d80b84094f0f92826acf73c2da82c0c28dc64bc13c113bc842a1135040145cb230d8104e8bbe427c0180844960a7b44cb8a2e84cb0216d13b617ea08028b964593a2c9917ae223f049d220e815ce2b1e14fc8650465f8297c635c30fd0b948c9f430b01850195c90430bad098e0bad0484510f812491b8e8dce46cb81b441c8c073e02e4a172143a0194216d40561164d08e7170f0b96510c86508242239bd442e444a08028d9b037081209120c84702075062503130c9b824221ce51cec86ce036881c901b8c05c844a704828200a1211172c86504888a1b381b7406e10378839a80e721db202412241908e0094e023881294119c85c8441d839191c8e8d9706cd01bc81bdc0e7706f501961138e84d650f50326d0c9c8bce18dd0650463d819a4133413c608028837046722da82224121114fc86f446f52365c1b340dc7037001c1409249da00905102c120d0484424c024dc120c85c9487606e185b5816440cb0866a19370a7e464fa35d90d788ceb033c01b141b0c0cae43262325d0c5421bc452f01ea443743d6a0f740f7b463b1fe790c48c3f8483a470411f4847c445b8246908d4215e43fc03fbcbe7426ac1bdc07313dcf0d9a0d990c6e193710b71bdd07f645ad07ec8236051087dd22d683ed41729433c064c464ba315c8a24172917f40bf70bad20960ecb04004972211f13da0845c2f950d9a1cff0aba05b50aeb872305c9889d0a1e831c818e83e3429f914cc7cda19d606c5030b0cae82e52327d42fc0cae4362a363919d606780360835a83bcc325e0b948c9f46138331c0baca164192f053e464fa1a540d8a0cae4617029bc4eb4327d1ace06c53f2b04004483a229c08aa13fa0c989e6909fd0e4e46cb872c829f228e864bc44f06b3c241d193e8a4e13df215e08dd06290b150907429f2127891ec17291a1c91cb467b017b80d88325e0b948c9f4683a1a151a1c8ceb033c033d81ace06bc036207e2064bc10010a7c85ca4fcda826d0aa80556075381dc40fc0080f05cd8174012b6053e464fa838c3eb484f4107ea18a84200211d5092032b90d8a86c646c7233ac19dc0678034c81a381a5e04c94807222d8a66c14f9193e8a6f033281325192e913c1a370907429f2327d151c86a04350a1a8919d60cee033c0343c1a2c0d1b069701b140d34069006c30132513de0cae44fd24079192e8478045b0199012348897094909f70433870784d34241d0a7c8c9f432621b050d848ceb06770343c1a360692034a834b80d8a069a0264a27bc13f69e49053f829580a540cae448d21350185c501222a020e0105e064c864fa313c41381f80105c882f0192e9db5050b828681f76a0cf065721b1519d60d070433847c829f2327d0cb40629065b03ee9151c85aa0351235190cf006790342835e811ec8620422c82bf828d01f6a1b0e86790348a0378483a14f9193e8651029b018e8192e86c14361236191b0e8ceb0677019e00cf20d0f034e0355c1afc06a203488287918b68a8e480f211a408f005884497891a8fc920379047819311b0e86790348a09282002241d114e045411ed053e427a2037860b89bb82002241d14fc91501035a229c08a80455077d081e41dae8a3f076d2263840fe086711ef0d074687233ac19ec1fe743621f35829f2327d0c541fb504fd22a1811ec8d074687233ac19ec0d67036281b10fcac1001406c20644bb4a7f8d0d78842126710400501c880f0408a205948e0a1a253a048678021082198c024100140a88421021206eb44d34100140968ceb068f0407910cc1d6d040d2739c264c100119d40d1b040d2132510cc5b2a080085ca42f804958131e0c97440d2361d10cc4cc614fc8e9e451f8e9b831507eb410ce407a098c098e0ff1880bd0c540c570fda9fd8829f2256d015417210b9285c1391d04004483a14f90b948c9f5000221bc0872040204870804c192e8a1a031d0285c3fce8ceb068381a8011ec8a8e4978832d8eeec14f90b948c9f4360a1b091b0c8ceb0677019e01ace1fe7434a01a780d4405d64328814d8151c85e024e104004ffb8325d0d828d874675819e419d406913fb50400429f2327d1434063a050b87f9d19d60d070350011f1151c8866065b02069356632ba0b948c9f46b381b14fa2410011d7c176946bb21af119d60678067501a4010348866203d04004483a14f90b948c9f4fd2032b90a6c063a064ba1b050d848d864675833b80cf00d0f06b381a500d7406a202eb248d53f6c0a8e4fde2229c08aa27ea0800890748e0a21bc087204dc18351f960a7d0c9f434ca1a6919d60cee06b381b140d847e56193e8d1e4348a33ac0cf20d6703628361cfcac315cf35c17290d8a8d8e4675819e00d820d6a032627ce064bc14f93d7a84f4026824450bb4c14a860d47d0c657442dc6e3c7e2429f4327d1a3c86914675819e40d8a0d87032627d3c64bc13d02684331c0c7011e8187705ca464fa19680c501de61877053e42e52327d13dc8d2e4697a1a6119d60678033c81a801aec06c10344836381ad6064c464ba47043ec80cae431d0331c0c701f5a02eb2178009e830ee0a7c85ca464fa32d80cb406280fab87d680bac84f424750a7e43e1228fc3dd414f90a1204f4151d05aa05ab0fcf8328239dc0e847afe0c547a363aee85c126bb05ca464fa1a250d148678067b035a80d90117c0bad05ca43262325d18ae06380bad0ceb067707ca50d340a56045b09fa862b831dc2eb416e0331418e864bc7ba03db21e42193e8d76036081931192e8c4f0663819890c1430ee120e8d0f034e0741848d429f90ca08706073d07abc5534196114f42a9a22241c120a7c8c9f4f86847043dec8ceb0362832b93df60a8e4351235190cf0067906c3035e8f6dc327d1a1e868a4675833d81aec06c103640486061fc7ab864fc327d0cb80cb62597090749e5011f112349d0627970c9f433283338192e9145187f0907429f2327d1a0e06a006bb01b0408f88a8e461fa325d0942050c06639ecb8f720a7e8278213b917dc18660a6805390f488f278242229f922580492453b8447ced24325d198e30fe193e869503629e4583628cae8362a4b9461fc2f9c5df418812cc426ea120e86c14972233ac116c72d60a7c8c9f465721b150d8c8ceb067701a801a7e0538151d0ceb067d0451866d86588677068488a802bfcf50c29f90ca08dbf4370a365c0d9c0dd7073b81c1809528aa642e1014c832c435d80d820620432d064c873d05df48754241d14fc85340547878f83c56246a09382a9a09a08c9f468f21a410d228ceb033c019e40d8a06bc06c3830fd0c40864c464ba331c8d8c327d0d3806c50287218e865741a512064188209088a7e43282127014cc17b9171f10d30c41053e422c811800f248a3a3cd904014328216b03aee0827445f824193b068dbf4827a16e01b2e05c030370aa6429806588f2d9e6486572185861fc18b00c9889fe4361233b834d4100510ae042909e3053e464fa19313bb40d864310219e00cb806a2151d0907429f21500128c064c4eed01b091b0c86204677019e00c18067c033f0110022841e4115fe791219d61a660a7c8a3a03150295c4fdc7900657441410d78867803481e2c829f230b8853c14f9193e844904ab813a10d2a86964675833b819ee0cfa06bb01b1808a086204820032b90c1811023c141342193e8d0f4345233ac19ec0d760364018812080060a0657218301e3c8f37444384e48200a1209120c847020250484453f21941094c0a7a0241236fd0dc28d970367039dc0e48065845b58b8f828f053e8ef5030fd0c4090400ef2a1b0519d60d670362908d829f215100a800450467d219f919fe9b724675819e019ec069506b381b141b0c0d7b04eb242550b9486390613847a032441af13bb48678031c978782f705d682e52327d192e864c4663817b82eee05e00657243302eb417a05df4327d1aec86bc4675819e00d8a0d8608a18cae8ee28401842384518bbd84518483a4ea521620c3f448d25dec1af6843e067b033fc22841cf13b8239ea1aec91dc09d50d9a036701bb01b360827423801130254c2e5908e20516428a217e0322414f9146e063c192f10aa063710e7869d2727919dc06763a7b0484453f244450d9c06e1024122538094c05c8455321c990da2383a094c2a9a172c85714ecb017985df41005172c897f041f02ef9172c8ade42fa05718ebc8401833c8361c32643f3d0b4c1fa209088d9646cda365c0d9c0dbf072301b94120c9ca70b930bd6183f0906489a10ea8200a2d7c120c848242e42107811dc8b3e15bd0837041d84e28242219411b36935d4367017000dca0e7a087525df424945ef42004325d0d828ceb069701a7013dc143a080284844e580209d08c41c894483236fd0dc08d9706cd0371c0df406fc039a0124909f2050542db016e0140e84c018d5053e42e52327d0c440c4603e4a19c00bfc051e05350261c0c92913b39691c9e14370907429f2327d0a4a0670151d0400442f810c840d46f14decc451cdecc730109701d022ef704f9140f0dbf4370a37191b2e06ce0368839381cee0724073b1c0f82002241d19d40d0f0dba081a867d219f919fe8ceb033c033d81ace06c50348035ec2f9c086702e526f64134c9b72461fa13490bc40bde0bad0536195d070c470da1c391b2e06ce06cf839381cee0724039d1c0f829f211a414d6286e089011461a1e86894675819e01a3c0d6a0dec89a6830609ba82002206921349c2c19d5091a42002241d20a60927040d2235823d43638be7433e919fc8ceb033c81b141a8c17ce151d06764677068e890b8c3f824b0a8e82e5233a919de867a4675819e019ec0d1e06bb036380d6c09a64be7017590bc41882080085ca464fa2e98180e0604030f235d90d788d7b4675819e019ec0cea0348033fc103489a6420b04528302061e825c021f836c6269a172c86d04e5321b4417fe0bfe03950bbe830a05d68687891a82e52327d188c06240a1d048446cb2366d1b2e06ce06df81b9421d48906424d049286cb2366d26ba8d970367039bc1cf4178d21d5069c469d233ac19dc0d1e035a06f64269433a919de8ceb033c0341c0d1249021a5c069c04f70a1b824921700bbec11e450f419e840d46fcc2004121121d485c94367039191c8e8df606cb8366809f20dc7037405e1009248464127504014242229f937f8049246e3a1b910dca86e646e72365c1b3406ce06cf81b441b7e0df7038201c441c8c0e6f036f01bc00dfc0e8606cd81ca00e20073e055322798380a0827420a0701c381e1c2a02e4a169416b60b57023b014f90fd80fd607cd01d580fb4079a03ba01e251f9e87e844ad8219c14761c300dec82bfc38740f6649d4a6fac11ae11f208028b964e0e02ef91f9c8631026001588141c883722850d674deba33ac116e5d8219d6087f356106504e130196116dc3f3a172c8c7e0e1022d5c0b880476382705c84e0d864e847d25f14348c19008a8c2e5918fc05c0064da11d80c620a2f45f50bbe866da28bd17dc09da09990b9645af017250b90978d45ff02ffc5df418c45df416c008c4241a08028b964328212d012d404b602822145518be6016124c1b6b48a8016940b600b5e05ab82bfcdd8c61fc252433a82ee4206a1a1e86894675819e01a3c0cef37cb0d074343233ac0cf20cea034881349080085ca4262842480bac976310350640177d047c447d211a8be24305c2eb417290bf863b2120e8d6746b5233ac0cf00d0703449bb382002172908600866040d24ea50cf485fc05fd833d80d6c175a19ec1ada193e8d6746b5233ac0cf00d7606c7041002cf643620970206a0b948c9f46038181061f4343c0d0c17c708f9091a48e09baf83ed01e68dd5c11a823e428ec29f41a452f8a11f2120e853e479b03e680eac077403c4a1fa112b608670dc6233ac19d40d0f048d211a8372e867e433c01a14dbf4100114fc84524228a4158111c0f66440d221f81eac9b771f9d0400429f233e81a0e04524dc006e0511ae109a420a828ec47d46df829f414f908d40a3b08f9040047ff820b8082a05b4162f05e00c4109eb05b786b645534223848d430bc7afc33e919fe8ceb067b01b141af6619a15cc15e2325e91500db31b6186758d0f8225045183ee216007db416e0d37c1a41227e114a09088a7e45cb21941186c1a6e0d8722dbc126e05b802db012680b8a1b160d3f061950d9c0de606f581be40e0c0714072f839e81d0e0aa6460f8196119b69b220d9ca24191b7e8dc646cb81b441c9c0e7605df244cc32742e59186c04f6430c027680b028bbe47272393d0e528d9706cd0367c1cde06de037f038dc1c5e064e4517a16100ad805a108ed0401453f22e5913d604d60d0d01395177c84be03952209d0da21b4208028b9644b5012d8303497ec4477867bc6fbc100514fc8b964d7e225a812d604b605db0606911de193e436701be40e0c0aa64cfc830d8327213da08028a7e45cb2194135ac8e6f439c21ce5348c0d9706cd01b381b2c06d90379037b81c9c0e77037401bf00df2070603920209d177c8aa645c7a11901274841c05072317c0cb08cd7044d189b8200a1c1134861c1608028b964328269d918be06320d3f01939353086ce037481c500e480e7a05c7a19610b801aab05df239391c9e872a46cb836680da20dbf070b01b4015ac0827423206a69120c0580056d1ab2884c0d8e83e71aaf89160d1e867d04528d1f878a89728d0f8228233ac67d41005172c8bfe05f506a68104e8d9643662365c1b340dbf036f01bf80a2a8a2f42808241823b430d808c865a208028b9643282366c1b7c0dfe071701c700e5010180413a1610177c846405ff02fa80be80a2f423b216850b800658473ba365c1b9e0e2732d30b964328231f80c80065845df239e90d9c1ca221ce8c9b4367031f80c820722039202e1c5c7c2e59175c05d903188699819368c7e0c1f1a5d8200a39bd0e708d9706cd036580df80827423218d58200a2e590ca08c9e4855017a0349a08274232028391bee8dfa46cb81b381cee074029af065046cb2366d1b2e06ce073f039e8a6bc10051cde873846cb836681b2c06e833930401453f22e590ca099c64cfc865890d9c06e906f3037ac0e0c0724072f839e81d0e0aa644f58135833f81a0b4d0d02e3d3390082746cb21b311b2e0d9a073781b780dfc0c9b43272317c17d418500cb10401424221941186c0b6f049b816e00b8a0658460f844cc09ca864e425f0423c737c100509088b96461b02ef933a4872a45b7824dc0b7006d1060f81b4009ca84be104f0c7e0320060f8ce941005172c84b404b5025ac096c193e4367067ad1cde8d9706fd85fbd0c8214560ca08deb072f839e833be8c7e0320819612fde8c5f06cb837dc28241211186c0c9b428aa317c1bf68d97079b237dc0b0017ec460f81260272c1005172c996245df21b380e5486e9036881b40104e84640220893a8200a29f9172c8650461b0650032c486ce06db01ba41bcc06f8037c81c180e280724073d03a1c13560aa6427b26604177c8e4e4727a1ca91b2e0d9a036881b481bee0e6f037f01b40104e841402320665c12748442020e0283918be0658463f0193917ec66360908893702e2860f9107e8c7e066da326d13b405000a2b04014328224e9171e9939420e02618141c8c5f0319019610b8061fa080286400265065991cde873a46cb8367c1b2c0dbb06fd81c581c6c070e0413a28bd08c804764cb6065a517fc2b7e0b6c05c502c205a1861b024e908841606172c864e45f302268c4c41005172c8650461b0366c1b4e0dbe06ff038b80e380728039c8439d104e8bbe462f818c808c8064002c20193917d40bfe028aa28bd0a000476441fa1685088405c002c0a19612db6389e0f3885801e6d0dbe06ff014510a2a864108ed0650461b036d80df00724073302268171e84f2466b86198200a1211172c992544b5012d82fbc981a42cb023bcbfa41005172c98ea455702abc0ab005d802ed063acc8dc5ef8875464440fb88b6f0875217250d9c0e47439c8366831ee5f06321a873a46cf81c38c76c29f90ca098ee46cb836ec1bbe0dfb073b863dc0cb08c7e07db22b791c3686ce038301c90154c85c844f5817000998601a186c0c5f02dc0327921d486ce070d8396815bc18060e180ade1f6d0bfb0bad179a2f710401424221941309c8caf063f0618916de093702db0126831a88631064da5f9d0e708d9706cd036580df8082742600a0e8200a29f9172c8650461b061950d9c0db606f3037ac0df006f9038301c901cbe0aa642e42307c13cc05c0066b82268312e98ae4483236fd0dc08dc646cb836680da20d9606fd836980e100e760413a603064dc100514fc8b964c4da27ac09ac04e5425f0209d1b2c86cc46cb836681cde06de037f0193908ec0bea145f0c3604d5813d9099413ca08028b9645df239391c9e872a46cb836680da20dbf073781b780dfc06d0048301939104e847605fb01050145e898603c521f38c3f433b868bc1001120e853e477583abc1e6e0fb703f723f6d12b60867051d82d3809a48d1e4348a33ac0cf20cea068781a181034891a4234047c8be7062085cb21ca0302a2efa172c90ea42e4a1b381c8c8dbe06ff01ca00e72101806cb8326d0c9c8742031882ef917d411334517a170023b419413062183e087521725304686ce07232391d0c62073906cb8366821540e77073f94d785cb219410b700658473ba39e91b2e06ce06fb839bc0e500bbe43189803824222e590ca08bae03200608d16de093702dc016d8093406584c0aa1b3873d4194121d485c943670391921ce8d97062f839dc32c43c1d08c009064bf62424037041005172c8d9b06d3837f80e1207390873a209d0c9c8bea05ff01455158c0500107f0476145f0c7e0cb10cef10350401424222e590ca085b8024d02839098005e80413a32691b368c7e0367039e832c45fbd1b2e0df70723040b0bf6436ec1bf604760a29040145cb212d0096c281e179e20fe09088b9646fb839181cde05c9464f212680bd0283a0802848445cb212d012d404b603cf219040a2a8dfb46ff2365c0d9c0df7087521268503c14f9193e8cde21030ceb0d95046810350c9b451305058235091a845b88fa833c8686846b822e884d4335c5c3c30d80e240e5e2f0d06ce1c37086602180529524ac206a0b801962090885b00bd305e45186c0dbf4370a1b891b8c904f46cb81b381b3e06d1073b843a91cb60e762f370c3606e3a37391b2e06d1072301cb01cde073e02e4217250c025e3609088b5f056f21c310e1c8d9706cf8371c0dc40906424121180bbe415c857b41941193c864e465f019a832c419e01b0c325e0c202bae0ce014fa080286cc037e0209d08380837140f0c560bad05b80cb1047109250907429f2256812ae246a0c523f3e0d9c40621b7e8d971bf7104f0905040042e52327d0d2a0d6702eb242000c0c12a313ad05ca464fa301c0c0830ee0ae415fa18ac162a12ee269a18ae04bc26190d0711f510330d83053a047504a9868f04d285b5153982002241d0a7c85ca464fa5b45095405410543012b012ac16da0b96a102810de0438021c83af80804173c4ba122e5c0bc00c1626870c9f4974233ac0d82064c432d12ee8b9784ba119d6068c068f0349c1aec06c1026f030ed0c9892ec4315147582e522e5c9794172923828d0f434421a250d148ceb0677019e019ec0d07068f035d80d820d0606b501b20192e864c462785c5d0b9847de08008484453f21729193e865047ff84d55180e065a0657233180c701040431d018e40bac8afe03e123eed1d540ee607cb81f781f7e87e103f201010101e08df03ed223dd16ac045904d323edd12dc04fc0804228fc2dc20658473ba1cf91b2e06d106fb839181b9c0a0e454d8297c0b9085c109250a7e45b7014c021d490e1141d06d10e7d0d971cef040042e5212c812cc0e8f08e0a30bc219c1a2219dc1a5a080085ca4b652201c101c05ce02e895a182e52327d2d3e16ab0b5b05a610c08060602e602e781876960946bb21af119d606780342811f111f4845a2bb304004483a10e008720ebe020101014273a15a1430a84518931c1001120e85ca464fa301c2d308438021c81008080a139d093495a18200217290aa80404040782e6c0ba05302080091cd023e223e92cee845a09ce858250c2a1256040d21090084a0846095ca18e02cf49683467581a542cfe13aa193e86c10326219689e54327d0d2406c5026a21830657430ed0d78867822ab0400429f2327d2c52964c0b308533425440cae4ae8a18a0298a84150417857780d240d67026a24200137c8c3b4819069482002241d0b9492900941848d424421297048d24d8009a88469023502069135e041809a004bb00bac8c3b49728d67864fa4be42c80865c026c847390d248ceb069d81b040a5c89f70c990907429f21729193e94cd0b11233ac1a1e0692034a8359c0d94091a426a2175921000a6e0250012880c1809d74657217c0334457f92c3614cd0b11233ac2bb28c162c11053e464fa1a800d820a8e4326229bc8d8c10010b948c9f432e0582119d606be03608193113ee05e0062da4bb011741609492b0498d108c206a2b8a5296120e85ca464fa343c0d8a15d9448d232b9172e04a023f504004483a17292bcc9283048d211a0094004690235047882bd88ceb06750576510348b97020c1354864fa1b0424740c974326232d899b414f9193e94cd0951032b92ba286280aeca33ac0d40123a0547229b897b4241d0a7c8d0f034a8359c1234908005371222829f219310d8286c246c3233ac19dc0678068781b240d44126f151d040042e52327d101c080f0ad92301c0c080ca7061da35d90d788ceb033c035fc0d0a0d86023e24ab064bc10010b9485d648e68359d0d68847c4675833b8084808d7046b021180d820696036004044955c10010b94956842aa05658294a84b204b301e882a3c95262aff04004483a1729193e8409021c010e41d7c090e02eb2473423f40d6746b5223e919d60678034001b041b1c064c465722c38a53c10010a7c85ca464fa5295096204b204b301e882a3c952b4537854d12ada064c432d032b924584f2a0d8492e44677022dc0d48157208008907429f217291ffe14c04258812c812cc0e8f03a481da00f2c0798079f01e810f440f4603d305479090a15260a95a29bc14d4154d467592a4864fa1a080d8a0cae4a9b019310d8892e4467b01164116e0d0e079d211f111be8f3742cb02da80f34858005ad02ae8994c54cc53f4327d0cb4133926ab0df7437e2365c1b340dc7073b81c1420b849c60a7c8a8e4350233ac0d2a4bce120e853e464fa29fc09280a5b047d253dc683c241d0a7c950f032621b050d888ceb067b0343c0d2a0d0e048d211f114dc04a009d10907429f2327d29fc08fa4683a1a1519d60678068781a540d8a06a2048d229b809d29279151d053e464fa531429ac8a7f04fb853cd19d60695036284634274c241d193e8cfa0683834ec1aec047c429725384195c86c64364233b819ec06960345013a10940246a120e8c2e061da13a5136e0696467701a20123484a0113d06620cb1053e464fa5334195c8a6f061702a3909d291dc0d410907429f21b150d908ceb067b01a800d145136193e8629065b018a828aa22fa0800890742e52327d275814a64205010e008720ebe048701759239a11fa06b3a35a911f48ceb033c01a000d820d8e0326232b90c52062a117d149b020021729193e881a46752467919d60c070302035d861dc1001120e853e42e52327d1ffe0aa702ab03aa81dcc0f9703ef03efd0fc007e103f201f6928068c4f0a32a51b827948ceb0362832b914de147405472125014ac052c047d21a110d0c8cee033c834680d22097b134d06a14351233b80cf00d7e034293c8864fa19680c520fba45ad04eeca33c4ee47dbc23e926ae1a16120e853e464fa512d0c520cb6031505154117c08fa4683a1a1519d60678068781a88a26c241d0a7c86804340a33ac19dc0d0f03508246914dc2a3a120e8c9f4a1f032b90d8a86c84675833d81a0e06c10345011f1279a325e120e853e4537830b8285808fa4683a1a1519d60678068781a480d2a06a2035e02469151c94051877053e4a10233ac1a3c0d3b0350035d8151c8c3b44fb814b909b4269a120e8d0f034901a54123494100951230ed242c86bc4250019e013ac8690026a226bc4d34241d0a7c9405054721a890cf006850348011f10940109713ad11ce044b89d68483a14f9193e864c4360a1b091b0c86c44972233ac19dc0678067b011640d040d0f034901a540d8a068106ab81a880d780d0e023e24f7012348a6e025002a3927c20cae46170473c61dc14f9193e8cba052b82c3c45f4241d0a7c8485045b812501f748a8e45ad029a811be859607dba2ae816d44ca624e42a3a1234846902351336868381af811f488b7045b0c5b864fa18a40cb40fba431022d680d7886780342823e91f6e8459055d02da898b4241d0d788d7b433c033d80d0a0cff047d2249c22942a390cf2351a15fc139f09d381001216a206a080085ca455502aac185e0896061fa40d42be4100108144b260b948b9702e602e68173605ce096f046c0233c047c447d24de50800890742028235c11ac1360424a04dfc0c9886c143612361919d60cee033c01b140d9206a2234f05ca431401780262412a2099b0c9782002241d10348438021c8243823f4136b462b8315823ce88be4362a33ac3404327d0c9886c146c3233ac0cf006c5035e032b9182c4d5609f0145a08008405023412f686cb2366d1b2e06ce0723039e8824c19e00d780c2f187704004483a1729193e91b0023e223e908b4082f097b2128008d2046a09a021780182c12f90326247e8917448b065744cbd0c501312064ba4cd9185c0c3b435e219e00d20269a193e8cae463d21b1919dc1b020cf20691134d0400432624c310d88882f067b12f489918417021d486ce071701c6898ec371d0dca8d97036701c601c5c0585164d0c2f044b02bfc08a28afa481a0cfa82caa4abd0e30903120b906c146c3233ac0cf006c5035e11f78326217950d848cee1add0b96455d02da8217805c6472321c911b2e06ce071b039381c3605a445df22f9c2b7417290bc00c172519090748ed891a868708fa861784e9861791f3834001b0423ea193225d8126323e70c9f461704201219832ba0d2a0d67084009d686758d768360a1b1119d60cf606878343896a41001120e8816045381150122e0efa077f924d88de8472c238223ea080084180417023e92282114a0b948bc602f081931228a1882080089074204810e00872048c075f0437123f40cfa467fa33ac19ec0d670362835ec84ac325d0be486c1467586b883662366836f4365c1b340e1e038911428875216550d9c1c6a11ac4aaa18f4325e11ae31ea0c988bc7134d0ceb1a0f08ba022e0c5b868f09a6842384e9829f229bc185c0c3b46bb235e919d6067906878351823822a3a193e86924693233ac0cf20d7606c7918e829f2327d196c0a5a0326213510d828ceb0d2504924553243b46e3c16d02c442b98575c327d1a1e868a4675833d81aec06c10364030ed0c988c2e065b0cae88a2864c8234891a8657218a827f41b386cdc273c26944028553426ec2974241d0a7c8a6e053f82469092a32ee0c2a12634360a33ac0d2a04c509d505ca464fa325d0c9885f0031c013a90d2a86964675833b8247486c623630c9f4675233bd19d606780360848e91b1c46d219d633aa239a23de0b94924242f70325d0d8286c44675833d81a1e0d0e248111bd08e58470423e432b90c7019a209422a3a10348468123505ca46bb01b04187685ee192f05ca464fa48ac187685ee06138325d195c86c1467586c5864fa35d90d788ceb033c01b141b0c0cae431c0c97825009d6864fa33a919de8ceb033c035d80d820d8e061da325d198e32ba193e920646758343c0d8a11c10657211f10d0a8d0e433c033d80d7806c4061da331c64bc327d1a0e0d760360811f118768c9748e0a331c0d148cae467b06c8829f229bc185c47ce0b949190193f0c56062b88be82e5227590d2a86964675833b81aec06c1035a030ed0c9885e00bad05ca464fa17800c500cae429f229bc185c0c3b44eb235d919d61a560b948c9f4687a1a250d148ceb033c033d81aec06c106b501b208c94275909b2135223608615064fa341d0d0a8d0e4675819e019ec06c5035e01b108dac241d0a7c84ac04ab091a864fa343d0d148ceb067b035d80d8206c8061da325d0c988638032d0cae82e52341d229085ca46872463119ec05e00362064c8483a14f9193e8494024a82a3914de0cae4314110182e52327d19d48cef433d233ac0cf00cf606bb01b041b1c06b60326217590bc00628061da30b865741729193e8d074342a343919d60678067b0359c0d8a06bc0362017591876864c4617018a06574241d0a7c85ca468381b0408f8864c425603158123485d64344a19e06b542e590bd445660800885e0218881a8200a29f9172c855e055d8209d177c88570216015c117cc04f14279227ac4d5c175918ac193217ae198a13d414fa0980097f14cf0400467781a402124206a099428be09e814fa19f48cff4675833d81ace06c506bd909f82eb233ac6b3c30ed2226361a18ec175a0c52193215cc15da227e1a160cf21a460cf019fa162e91390d850ceb0d8306c14675869c86770d578328230d885b4307833141a4026941b38370c2e5917ce0be619b710250483213e40a08233a14fc865046e3a37391b2e06d10382039180e7c0aa642e4a172116dc43da09088a7e4254043d5154c8b6e0707217250da21c9a134c86204348219e035e440c42494121114fc8650437281c180e480e7a0875212490b9084a802e102a990cc21962106c138a0e0c2a9a182c32ee0a78196219b42a9a08028b964557015600fb88b6f02e4a43502bb4336832c4121114fc865042e1012a00cb08aa6473ba365c38241b383924170832c41c901cf4100a0b930b96439401ce4177c8c9b45f38c9e83670dfa852d0cbb8483a1258125c32ee080089074437810e044fc14f9193e90400840862088488712864fa32b90d8a8ceb035c8c1a867701a58274c35a90cf0363a09088a7e43282371c1bae0e77213d0a7e4298811840b6c093a45c7a42443744427053f429f90aa4100a45c7239dd1b2e391a0cbc18420b948c9f4675242b483ec1729193e8d0f4838a33ac180e0604203f0b9642f3017a464f429bc274c1a950d4c8ceb0677035d80d6806c60820108d82492196108e40a7a0953040048028907833c0cef826a213604d34100108120762211b04c409a50d9a1c8f0d9a0df90d9706cb082782e52327d210e860408402410c657414f90b948c9f430f230fd180e0cdf195d05ca464fa1810830414f90b948c9f4675233bd0cf48ceb033c033d81aec0d8e035b1065829f21729193e8d0f4344a1a2919d60678067b035d81ad406c80820032b919be1043061fa18542eb4241d1ffe0fa612350484453f212b812bc124a120e9047193f053e44ab81124228c14f912b4043e08a50c2f187f0dbf4370a365c0d9c0e770392040282e4418c05df432ac48d4241d193e8917195d053e466f83058310414f919bc0c2e187f048244832239c118c209e185e0896030f22be91aec8ceb0d510ceb1ab50cee1aef0d971b8f05d6440d21ad919ec19ea093417261b2e06ce06cb01b84104e88e70905040146cd81b84104e88e609050d971b2d0d760c3d053e428f017f84d3414f914ae0519151d040146cd81b8409048906447301188413c14f914de0c2e13af053e45350150013de27ea14fc90010ca104004483a1ee81034891a4677a19e0344c19c819ce1962

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19426 23521 == neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19426 23521 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 72, 76, 79, 90, 113, 121, 144, 168, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b36 b38 b39 b45 b56 b60 b72 b84 b103

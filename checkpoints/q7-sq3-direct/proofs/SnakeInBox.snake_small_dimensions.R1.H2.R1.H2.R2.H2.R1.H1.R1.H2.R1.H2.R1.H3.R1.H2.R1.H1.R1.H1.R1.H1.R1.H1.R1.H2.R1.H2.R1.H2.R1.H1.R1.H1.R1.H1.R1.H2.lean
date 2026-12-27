import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020368391) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 9346855575561) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 44533509398537))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 48932092846101) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (leaf 34637770743823)) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573461)) (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 135802505322675)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 136902151184567)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 119310502125765)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 51132458688525) (leaf 59928820162629)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178546321)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))))) (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539)))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 135804653084887) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 70925010329681) (leaf 70925010313297)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118569510)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148706731317236538923385004))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856721)))) (.fork (.fork (leaf 132507057856689) (leaf 141303419314385)) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))))) (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615723)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (leaf 8255266907)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4424097) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4440557) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2416a2c7c1ffe4813251ea24d81cbc0ede076f81de40ef80efb477f83bb993e43b9e1ffe4813251821ce81dcc0f6703da81f301f3e07d243ea01f2993e43e3a1ffe48132511a14041cdc077007bb81ef80f808f8603dd326bc93263dba1ffe4a1e03fe01fc41fdf280a90264851250a217c01d0e0efa07bf01fe40fd2c9f21f6f48132505a309c0e90078007c381fe81faec9f20fbd4813250121d000ef407bc07ef03f9c1f9ec9f20fb5482d4497013f81ffe48132472127c510ae072e039b039fc1d0c0745474781cf51cecc9af930349d324f7127b64f143ffe4efc3ffc902649af24f181e391e2e073103c301e3493021e2a09b3266e1cee0fff24ef326c43bf41e211ffe07dd6416a333c09b244ea042b03dbc0fb849c46f5f0b6f4647b204c185e0618030c81fb190be07e647df214f81e3ec82d46678215a30841479905a84d60298014c40a500a5702970136809fc49b864cd878da429120b50c7a0ccf24d790fc915ad134a905a8b1f87b50b6f47ff8299c0b94073903ab01dc80f6807cd03e801f441f4c87d503eb024bc905ac998426b03c3d13f6482d466782c7e41cd20b50c7a0ccf058f9217e3144235d191cc9814281028180e6a0ea6076f03d9c0f7a07c224c3024be4c2c13fa416d21480f0ac82d4667c4d7828f22db9191cc82d431e8333c92ae8b7f02e0017040be205f205f3019340e840ebe02dc81924869e48df449702c7c09fc0fc6426b014c40a500a57026d015c00f18885611e98d6ac9026482d466786e4d375423d10336849ad1d3c235d191cc82d431e8333c9282859402ca839f80eb8077807cb83f982e5a48d44497013f809ac0b67478b2361910acaf560a3c8b6e6416a333c923885c205c303a381d8e48d4449702c7c09fc04d6026d066811e3c879a46d3a1b551b5cc352442b019b40ce00ce702b6019b00d0c0d7f067b81aa81b0c06852474211a94764235a0800c82d647c92450921c84080497013fa472520b5125c04fe0398320b50c7ae19e0a3cc82d431e9235109ac05300298814a014ae052e026d013f8125e38362429120b50c7a0ccf2312a2b580ae121a208008b6e6416a18f4126e049c024e81cb41d2e0b7705bf05cb8125c04fe2416a18f4199f1e12905a8ccf029322859e6ec3a7990a4482d431e8333dc3a42db9191cc82d431e8333c91a885c0032683df8869e48141f8d482d6467224bc09fc482d431eb836846ba3239905a8ccf245ca16500b2a0fe6049782c7c16ce86c146c3219b40ce0066c036281a580daa482d4667c7ca85b72323991068614030a83e1c913807e5449790d380ada0f1e6416a333c163e19a046d3a1b551b5c866d03380339c0cd8068606c301a142950482d46679970a416a333c0a7c057004978d3f90bcc0f1e44fd8136418fc8da7436b236b90cda06720673819b01a5c06850b92025dd12ecc82d458fa2dea434a2a9c0a7c0570243c920b5125c0b1f027f01e1a419520b513f6092f2437b20b50c7a0ccf09e80215889d4d8a29026482d431e8333c8a62c4e7704f0adf90c7482d431e8333c865843f60f13092f24291216c0f12c82d431e8333c0adb0cb2905a89fb2416a333c85da48132416a333c0f73139a163f20b6191e8b270328039fc0eba0779077b03ddc0f9807ce07ef81fc00fe807f50497920b5163e04fe241e920e07db520b5199e04d6078bb0bb573ad20b50c7a0ccf241901f890adb0dc69026482d466782a9c0ae114c6125c4337219a91d641ffe481b641081ff00ec407d203f883fbe13ed0b9486724320218f90cd8863d09f685760fff218e01ff00ec407d203f8c75a82b844e982ba02c788fe68ccf029081488148e0524029290cd48eb243372402a1d3215bc3ffc9004c31e1fdf0fff23fe81ff00ec407d28ff54339218f90cda3fbc3ffc8fee07f1854942a02190059a886701e4211ae8c8e63f1a1408140c0735075303b781ece07bd03e111f91125e04fe226b87858497c337846ba32391ffe47c842ca016541cfc075c03bc01de81f2e07ee03f8a3f98125e432045b3a1b051b0c866d0338019b00d8a0696036a83c592fed0ba61ffe47b4452311ef40ff8074503b103bec0fa40fef219d42a48d2b218f4866a4759215021d301dcc0efa03c043da8497810011ffe47a94407810200e980ebe03b130ce50c7b0e5a16dc8c8e47ff918908f2a85c205c3019301d1c078002dd016f40ff8c31f4cd02369d0cda066c078f25c90d6a4100116dc8fff23afa24d8126e049c024e81cb41dbe0ef703be03bed16ee0b7e219aa18f40ed0c395456b11dbc0a3c84d902b6815b034a087756305a1a510d2a84da0336833780ed4c761469b01b34088b0da20a3c84d902b6815b0088c088e03bab182d09b4076a63b0a19b40d3406cc86d1069e036724d887ff91d3c8eb2475803e903fbe15241cba16cd1d510e5c0ee6077d42b2a18f10b6485404336213e879085b7232391ffe063d2328a17000be005f102f902f980e840e8703b003be81efc07d007ef83fbd869e0fc6428f21e318e4884d60298814a014ae04da03cc23edd0ae0040060452179810ac1b370c5906c5860b609764320a12b48c32102a8d8c0fb74200a147916deb80162e9815c00ad804d9042b1191c366e18b20d8b11b202f8443c82306216080a8a11b902a7214e814fc0a7f181482e59103e8604041b91b441e8ec6ee429683358200c87244392a1c990dc40dc6037201bd00e02071d0390038dc1bfe19d343160cac417f404de3541051e500fa1c750e3c86e206e301bf81c6c06f503810cac41ebc84de236ca30d88c32468b4527014a4139cc55a09550400463fa8b3c0c5a040a42f2a255c096b194a187e08ae215128b300b04054508dc815390a7415f26fe01ba58d77051e452f8293c1f6ec5d302b80136410ac46470c5906c5a34fc17982044864144bb225dd1c5c8e2f438c230fc8c320957025088b790dc40dc6037203d1d60be23c24683237d81bf606f903368337819de0d36212ac25d828f319c5187e461907a3a27f81ebcc68b42f3017b817ae10225670a19011c5e8c0f031683718469a8e56488f04004200a2dbd403eb82621e401c750dc40dfa02c1015142372054e429d029f814fe302905cb2207d0c0808370cc9810290f3084560caf311f82002100516de8641463fa17980c5a201f5c1310f200e3a86e206fd038d80b04054508dc8153945b6053a053f029fc459e0b96440fa1810106e05e54cc98102912ae1ae00f31462e456b1193570ce1cc28c5e45a703c301da41ffe463d0f1d0d6e435c21ae50cda0670033901a081a1e06710f6198ab83c681cc40a3cc631426b014c00a620528052b814b809b40f0f8c4b056d22f3878987ffc62c87ff918ad706c1f4a8c52073086e138678b4f07b603e4a2b7a305d134a20042dbd1ffe05c9061383a3c1dfe07d403fc83fe985d0c5a71e3f066c466fa19b40ce006820687823594a22057816cf0590026c8df440a8b0c2e7a12100608008b6e62f3a1024126e049c072f01d340ee40779027f03b9d8bea85e603b4240891c5c86e203850215859ca853e87c917c203b425fd470088856034a234b90cda0672034301a1085560eee6198b2ada2f2a13f9c1b517550f9c055d07c7a13f88bba24d04b6f45d682f303c3d8b5e04d9042b110c06fa3136a5af4934209fc45d08a6306e661b72373a178d172087f28e7703c42c4340ad804d90b9237afa2d6217988b5e43fc45b7316d93d86888f03362337d19cca4c40336819c019ce0da7036c8363e233c6c58363006404320a6c250c380c3f4875310d026c85c91b8d50f818b52c5a70e6345a5478bac43485f515662f84436e0200a2db916dec54f22ae015b08790456f100fa1c750dc40e3602c1015140a9c853a053f029fc172c881f42ec018106562083703c2315e50cd88cdf4338a33990cda067003390339c0d740da7036c81ae41b1e342048dc90d882e2410013d86040a4d84a11580c3c08d65167a1a09773c46e60802851e45b7a14a819ac10064392a37181bf60e3702a28153914fc0a7f05cb267b4103e99931958c54b82b60136629942fe8d23452a0362c18ab4341219b40d8a0daf10a290c3036306c261d3eb10d0a5401365957c235d09b045320783a1e11144c445e422307b0d0cd8866e466fa59a90cda0cde0338028580d5006c1068f0343c0db2047551e48117448f4c436218c11b1191ec4ef42cb02cb8165e059803a081d7811de07e847db214f81e2e8590028f3144c8804856c026c910c02e484514100e8505d338e8bfa029690c18d0141799b92c10058a0e9022471721c690dc40dce0385038780dcc054d60f01dcc8200a147923348590038523859403a24dd0371037180dc2071507170387c0e2841e002bf2207d0a90143042c4a7f7508440532089944ec03c4313a43c54157410acd8a20ad90fda0a7c439c61f29022a26cb0ff989b0855d0c68b0bb409b244300b920df4449a285e61b9523c08c63c3fe82b687e0826c84c0943c4218d4bbd06a882b6815b089988f2f478ba27ee20a510cc1e0e8f1f0c63a1e2109fc0b6e6232a19b10cdc8cdf4338a33990cda0cde0338019c819ce068a034801a680d5006ba035e81b040d920da706db81af01a1e06d9035c8363c88dcc47f02b91125916be44a102e2218c00c808bb60b0b08d745b7293110b980b9e217728ac846228475450b81454b354235d16dc8c8e45b3a1698169c064e49bb811d510ce090644530229c890ca4c442e6c37285b7232390b88894f031802639194c31fe16dc8c8e6198311d416cec44c02d3017110c9c8630864908d745af82cdc166c443a423aa21fe22ec2db90a8a446603c52c3490bcc24c4218605c4829f44608f61911780f14853e02a28164086a0bafe8266c22e16dc8c8e42dc10bb90c640c5e03272471d0db08515066f034781a4e0d3e06cf0f2687a22b19616dc8c8e6177218780b9c05cc062f015e9160e0b674360a1b090cda0cde06d781b700c9c8a17195f0b6e47ff817a585ba0bb6063fa15d42c2c27ec88601724495908d745b7232390cd8866e466fa3399621a066d066f019c019ce06a803608367c1b4e06c0036c8363c428a24c40320a19010b88b8731c1a818b845c61892881c8ce646738363c428a08566e4b17241b92a9184495ca14545e706dc80ce00cf70687834dc1a7edcca863ac3f61e2f43fe2130c31c831e90fd81e3e43f521960789a1faa13f8871c1e3613f70e3a09fc43ec426b10dc06f8c9ec34336219b986b6337e87b2c38e21b801e210f149022429f10f88717415140b2015360dc405902dc7438021eca24d80e980ee603bd10b9c3b4c100516dec3c14533829bc0a70077203db01f340f9c43cd219607c9856f03e3d0a9c870a61bc0e17871721c610dc406e4038e81c98200c807e87768ea7076f81ed40f78438e0f0d43b5459381d740ef207cc21c70f17a1d901f681f1d0e66873643a443bc03c59451286c146c3219b40ce006c5034b01b5410ac17f657a9040061d0a203e1cb50e04873a0eee21c7078aa1cac3708be1119a83aa8e01878743abc1dce438e0f1138741d3d040045b7224dc09380768442b0b231c024136486a442d743362337d19cc866d03380339c0d8206d906c7885161b1c16421764100111ae84060407010b0085a08e721668730837101b900e480e3e080302b7922341730657d0cb03f14b39c59a50db63180f3da3d8618ab4c590b32923e216da191c8fff0262a261d0cac17e2857e190616dc8c8e6177218780b9c0c5f081d057a8336833780ce006a8035e81b040d800d0f036cc2a986d3a5de96a2cdfc4811424bdc0543ffc09fc09fa219a90cdc868c877a219007f1a1a083b380ffc074a07d7431b87ff90cec0ff8074503b101f4a18dc1da6150418f5bfbd0a8076745c92136c3ffe191d0a807d743ffc126c0efb61500782903908d78647219050c80861c6a0143282187a3a7913f6e1d2080088d74216010b61684187063fc1dc00f80c2a00f8b42a00fed42a00ffd42a01fed42a01fdd42a00f210fff215990c5c85623fee85d042a007fb83ebc0ada42604c77b04edc45c2c7c125e056d84c11921191d08d6423521148116e1ce50b0138334a54219b119be8ce64336819c019ce0da7036c8363c428b0bc2191c8d0f4344a19c019ce42e4527730b4d1b6c647e0e34408a0c80b8350c83388d16dd092f85bf16e1456f8fa48c8dc5c916ded0a807ff50b8d199e42be1e0d0d8e85ab055d213ea27ec498a856d1c4242d785b7232390c600c5e39590fff21670745826c85c916ef41b54428a190216dc8d8e184824ee8398227ee166d0a803a5413640894867a467ba19f10cda0670033901b141b5e06d512772361c428a37f40c81063d215d824be150424d80e5c074c03b803b980ef40efa03c0024bc84fa1da61ffe42a003a281d881df607d28549053e02b734fd964d016d979f80526450b12fe87ff909f43c7422b809f8235a0a3c8cd7214a2299c0e72075603b901ed00f9a07d003ea909f4787c2dbd191ec27b42f802f9c0be80e86075f81df00f7c0f9f07ef01fe8850a8bdf0fb93d9a2140a135884c21e36183e8e3e43720385e13e41366130c4bd83ee5084917be426c4593839fc0eba077907bb81f301fbe07f421372215878bc3c5d09b3097a849e8c27074781d901dfe0f8603ea03f9c0ff204d8078fa215a12f4b16c5934e23a12fd047a080084bd0dd5049ac08149a820dd80a0903cc4147917f4050d02652597144d2e316191e859216f7a14040e6c0e6f075381d501dbe07b503de03df81f0e0c9f211fa21583c3504f113f404d9028f30479136c42302115215c43fb825af07bb22c78826e3f88823f051e44ff814000f52879e61103c0f8ce2896f1338e06e203dca1b840ada4218210e908787bb414840a44adfe15be96ea0b340b1e02db2b26858b6d8ca0ccc0cce0290814880a48264557b341b220f0a163083c40eaf03ac0147983f284f9028001f781f1c0e7603c423dbc09b20ee707db83db80fb407a0442b0ea950a4205226f270f6f07df03ed80f108e7703eca1f781f1c0ee707db83db80fb40e7604fd107a410aca88a0e488726437101b900e420718131f908ea0c3851ea0ef078882a1021bc55b43edc1edc0fb60773907101ede0f8e073b81f681cec0eaf03ef106d010ac04d904fd0debd45060897444b2110010fc25c7433681a083332607215ac0f6f073b81d601cec0eaf07c703ef80fb407de20da015b409b207d844fd02159b8cc147909ad062a1f7c418942f3098fd0e3086e4039303db80fbc0fb60757839d81f6e04d803c422c780fb4419c427c83e381dce08566cd30f8e07b781d601cee0ee720c59063882ba172420c8a291d5114b448112cad1c8319056c042b027e9bd7c1479136d05f20a3cc17b426b026d81f1c0ee707db83db80fb40e76075781f780f108856823d07da20b5a1f781f1c0f6f073b83b9c1f6e0f6e073b03abc0f1089fa042b013640ad8debe0fbc0b1e0757839d81f6e416207c703dbc1edd056e1edc415d07c701e211dce52a219bea29b59cf2cd2020021e211cee0ee7026c905350a4205220523846612cd4264520a137af96738b448112c889760a38b6f03ec41668237a086602db28f71c51c22591b6c887e0673810290d128a8a827504e22c1e1e421ffe0adf0f1d41360f210a4779e70fff0b07904c43c7462c860b6f50e0a3c8cd703b483c3c0f1a0f1f078b83a7c0a3c8786209001cc48244852e02c92dcb82c90b721735c16316f7cffe83cf414791ffe410d43b881ed81efe07c143e201f1919ae09fa1f5503dbd0f3c8bdf028001649ffd410050a3c8b6f47ff902e90cca052d052f814c47a0040d107fd01d181d8c0fa603f901fe01ff689fa1fc408fa90fba87a5439221c990dc406e4038501c841b8e07181e301037d15ac40e007eb22c980c5206445bf5a18e008b20b96440fa1500b2dc2c79c7243ffc81b607e442c92df485b7a3ffc5950858c058f03f590c520644431c0423da7ec1479191e8cd70334833581f5e0fee074b03fdc1d9e0ffe04fd019450e488fbf43710dfc00e140adf1c138bb290b042d3e809b0fff201f83c181f5e0fee074b03fed1fee0ecf07ff027e87d540fbf47a7b0130812a85210291046612cd40daf436ca36d90cda0670067381a083a8686891b768179881303c611730adc6828f213687a143cde0a3cc07e42940295c09b40f376041215c0811285e61c13816097a7c750d3a988670034a233dc0cda066c79e30fce576522c780b1ab8ca80b085e602f702f5c20448e2e4717a1c610dc40dc6037201c280e500dfb038901be40e1c0726025e9017480d02ca81f9d051e45538d9186db41d360ea6025d91ecc8f3744ab8146141244bd180ac3883521501515aa150155704e85707101361d02c10e39125aea1de02a2815310a7c325c0fdb058c02c1016400fda98be1b0e9010d0bcc311864b90b6e4d9d06d986c4417120a3cc027427c814b80a00402a2017a16481ffe402c03d2a1e900ed80f3f07a702f7cb70c3ffc0fbabeaa0f4105081f53bc4b87ff81fc97d543d1a0802846c45b7a323d1ffe3fec42cb02cb8165e059803a081d781dec07ce03f801fc90fea047904fd0faa81f6c8f4645ef816487ff807e843148e2454b1887214391211640dc40dc6037081c541c5c0714040fa15f90a800b9642a4ba5a858f062f9ff9c4bd90e14870c437101b941c5c0e474cb938e4456b0151474c607151d30a18e8a184100508d88fff1fe0a1038103c089e0228011440ec20ec643b30205813f43eaa03ac21d4517be3fcb16f703add317c1b3702c90147971c8aca8056b01d6943d0be0d026d075303a842c980c52253d5c48a1c891b8c06f5038a012a90a8016021ffe3daa1f532fc701ff4074603bf03e980ff009fa058f016340fba8fd65fcea179817bc3c604ea1a38b90e308719433801b880dc806e5036c81bd00e020721039301c0023303f8803d2a18a5f67443885b9e108e4390a1c890dc40dc60376838b80e480702038e01ca47f1c85b258c90fff1fc40fe1d15ac056d16e807e484df3c4b8200a2dbd1ffe07a543148fd6c7efa2dd016e6aefdc3f242db916de8fff1be28fd690cf48cf6467ba19f10cda0cde0338019c80cd806860347034bc1abc06b506d7819d01a6c06ad035901b400db8069606c38e2b80fc8bf54029f01711237e15320adcfd0e112c88974220021f808640867202b067a467ba19b40ce0066c035801ad40d2c1d4342a88100116dc971745db01764128c17fe158f08d742362147916de8c8e4647a3ffc0fc89b945de9010d40aba067a467b219f10cda0cde033901a180d6006ad03590361c0aa4137002da216640b38059d0327211d50cb804890328a11f5143c0cb74c95a2eb85fdc2dbd191ebf0a1f73a2f9c0be809fa058f0faa80fb887ea43d222f7c71228e464372038f815be307a0802846c45b7a323d0b9005c90617818600c3207490643a27e8163c3eaa0390a1c891f7c87ec47a721b881b8c0bdf037081bb40e2a07141f74a116408b0081f423ea1520118c162a0b0085414af90b6f5f66a2f7c17ac05ed058f01f650ee809fa07c78faa8172c87a0471721c610e328629037101b900dca06f4038081c840e4c07001ee78c879f62a27e8163c3eaa03ba23bbd0ed8ba8071233eb0058f01f650a3c8f8f073b827e87d5407a048472f1a00e42872255112b0850dc40dc602940295c0e54072950b709fa058f0b72d1f2cbeaa056fa58684df01420773a84a278bb09fa1f4fa14840a442597132286e51e9642dbd191e8fff1d280f71c7d208be702fa01fe10fb88bdf1ccd830791c7c86e473df04004200a147916de8fff1c722b2a015ac056c1b6d0f989093c093e025001df90f02076c43ba21dd917be3e690777a6ae431643d301ecd8c7bc73dea55b03720c17c08148e3e03930911909b40ed65e77228f9836c14790c52389143912b2dd1b8c0a57323b051e47ff8f9240fba8fbe07c78f6450f40b7af5e97217980a500a570c4e099710e4287224371037181c6c0724039501ca452c2285b0fb30b6f4647af7d917be3e3942e4030bc0c3007e6432221c851c8e86e2037281b840e18b7d27c6ea5867685040145b7af8a914de0538079fa15310e14870c437101b940e480e472e51051e45b7af8500f4487a15e980f8180c8a864650f42b7350c70063a063702ebc09b4079c5e82a1e4509580bfe0d7e04b9828f2f81c0fc09ffa426d03cb93a98989c16e6a997114fc072143713aaa9e83214790e428e464723a1b880dc806e50717038d80e480e3e03860647109b412f514b0879687ff83fe81f4c07a543f22f7b85b94189c25e50fff02f30f1813a869d4c04bba74d812ec8e2e43380251c128c07b04371019e419ee0d0f068f81aa81b0c06d903908f7541fac86294b870b6e4db306e8d0b88a3c911930b67828f2323d0c740c6e026f01945143c28fe484f040147ff81030081a074403a321d241cee873445ef8147971c8aca8056b015b00e78b6da0fe2a13681ccc9d4c5ed701cf90a7c2dcf0aa12efd45cb8627078c4eaaa0b183da742c90e779ed1027e87b403c4b02c907a084df0f669ecfc62f9ec0416481ffe07dd47df3d988c593d9982c907dc9e983d439e858f6290bcc0bdf04fd0750d45361d434338033dc6c8c1b941e972db68ea64f43915ac056d02b6027e87a5836da1ea2275317afc059202c887d9820022db9191c9ab90c590f4c05dfabd4302dc0251c63de2ca94256812b067d2840a42448145410fe066c43372337d2cd4866d066f019c0141e0a17033d01a081b4c06e0068781b640c9c91e30224218d416ce84300330a166417fc3d501e48016483ec411b10a3c87244727a1b881b9c06f0038e8377c0c24847d429832eb82c93d2e82002235d40fa2076420521a091a0c88bf0336833780d0c068e06d7834586c66047551db82d38087a8f66128c314e5e47051e5e5237af87ff833380a4205220c5f046612cd4161606d7a1b610db4866d066f019c80cfa0682034d01b3047848d3e034c82359794604bc1042882240bf060b216dc8fff02ec8602963206400579ab47a0b241dd2148ef3d6153e8550454711b28c4e265c85b7a2e59473a0e2e485e0c1e828f23ffc0efc8cd71e0d08d7464728af0452e05b5433022df82b821c1829081489e64414840a44b71a79dc8a3e028abcec9e5f22859e70c100111aebce2434a21a550cda0cde0343034d848d611d6796e753279ba866d034a0f350ea64100111ae8686034f011d510fe0448421901304a4e4100116dc869a1e3ca12b8095a04b80d7f210290b9804320d32044888cc258582cd40daf436c2762d0cda0cde034d034f9e51c14992c2c166a0354275310cda069e79330400446ba2db9794c040a421f012b4089084b944338251c098004754d7f234390bb20cde35c309460219255c826d0795820022db978fa84ae0256812e035fc840a42e6206d8230891e82002149978faa6451105a12b40998040a42190448820023239191e84484219013040814866e466fa33780ce00d3e036c813450c9c8bfe032e01945189cd8060800afb6425ca10f89364f1d50972843e04a3b5c5820022db90d2806a80ea6212e50a4c894704a30285835fc840a42ec9ae0839221c990dc406e4039081c6132e461b532e42b5963242dbd0bd80bde172d052108cc258581b5e86d9436d2656c12ee866d0338019c835fc869a035101a840d3218454fca84dc828f22db9191c8fff1e07a309c0c280615030b030b80f000f8703ea81fd00ff405ba03fe2f054782e07fe466b81f790b243c2507eba2c78115c08d64683233781a8c06ad06bb0271d0af88af742520166829e4147915be3c1b429f01f950ada3c1d44ffadcb8b9ca2658bc34147969faadcd42973826858f864f8cd0417980fbc8bdf03ff22c7c327c19021ffe38bb1dce83fe80e8c0ec603bf01f041f4c07f203fc03fed0fbaba5042c602c781facbbef456b032391ffe055d02b70e4603f2414e80a80054105cb2207d0bb008370a351b949de18ef9547d48724439321b880dc8070a06e381c60ee2414791ffe050802510e7000f6089ff16e7832391ffe055d1a7ea14f80fc8856d1c4e0ef483194b91237290400446ba36bd0db28db64336819c019ce067a066f81a24112c91bd044badd6023ac2dbd0bcc05ec05ef02e591c5c8e2f438c21c650dc40dc6037201b940e420e07039301c0047d404dd1dd3214791ffe050802510e7000f60964644ff818e91e1c14791ffe2a2804bb21ec112ae09ff131ca58d83368d6e828f2eb910a620528052b814b809b43b81456b0183815be07dc07c783efd1f6c0fbe07b7839dc0ee8075803caab0855036361d4b1481f650b1816321eaf040145b7aec1576263b721db2a29bc0a700faf43ca2e5392c52058c07ab2e2e82a64235d0bcc0bdf079ba75312c52050802510750d2c2c8670028a8343db9342dbd191ebb5b1da6217d01fee87994b148e9410b18959216de8c8f4617818600c340b8f07ff23cd9190c96290390a1ec90dc406f6070326339d28ae9410b180b1e02c68ed040fd00f761cb801575c8dcb73c97b4ece11e4c962903d4a18e80c8a87214371038b8a164235d191cbb1c02ae8ec790ada389c0dca219e919ec867c4336833780ce406860358036bc0d5a06b206ab0361c0aa4064e5c53011d5145c8f120fc42dca23852df04797a493d2c52070c43d721b940c740e470c8b040145b7a24f809400f06476b22f7c2c523a5043b7216302c1604f54c70864583ee03e3c0ee80fbf47db03ef81ede0e7703ac01e552c520f575d6981f6574a0858c1d77a17984c7eb7b942b68b3d83ec458c820ec2cec5610a1c850e44856d0371037180fb08e2e59f1051e5d52a39bc0ea8077103db03dfc0f8807c6466b83dbd17be0adf1d6101ee575a20f76458f06cddd27c2c980a7c3ac942fd030991c7c86e4070bb4fd85b7ad3f52fcc070a430921b880c0886e60a3cbab81c618e53c73f40f764593096f513fe36390f53051e42c602c780b1a0f7652dea27fc0f52854502b68dd9c5450baa71d3182dbd1c5c0e3652c50b970cad9afe828f22dbd191eba8c45f3817d01fee8cd703ee22f7c183e8e3e43720385c751eba901c618e53c73f407ea459312f682c612f69d2821630163c5f3a0a3c8b6f4647ae9f5185e061807ff2335c1f7c8bdf02c9019091c8e86e5038612f6823621479191eba59459702cbc0b30074103af03bd80f9c047907f72335c1f6c8bdf056f8e9410a3c858c058f01fa14b7a89ff02a28e9850dc4070a153f0401437601c440e2a0acf42c4a1088232418e0a1841479749c8cd7078303ebc1f7eb7f0056f8e09c32b21ee074110b6f5d0b2179874508bdf02f702f5c1e0c0faf05cb238b90e3086e2037201c740e4c3a3b07e7215c1d1d42a9dc41c142009441d4344bba19c02c2c8cf7068781a601a6e06aa036c8dbd809780f375157a303c0bea18460a3c8f8f073b81dd06f5e8fbf43ac098fd0e3086e403930d9190b1a2a2245278295813fe2a3a1eaf040145b7ae38d7350893e02500397c0e9c07745cfc0e30c6c3a055d02c93a0085b7214200944195b1222ae70012eeb92335fd39fd5ce90e5a4777c1dd973e80eef42cd0e57d65cc1630163c0eef456f8e7b573de86e4071f05b01cf74385c97b458a476b411b10a3c876e4b05827fc20ec0645461325b000e4285f5076b21b880dda0e0604f7213d5118e0512023ea142009442388423f019b446f406a04aa30570028f2323d0a1004a21ce001db92c1609ff083b01915184c872145fb81b881c0c07241c5b8651846baadfd56700a27023aa229c735804b9434a21a550d2c8d2e4336833780ce006720350035180d54068430c109d702770138530b4233e0802846c5cc7a103410bc085f1ccfab7b549a239de469019590f700e66915ace39216dc8508025106570488a84b942e2214484112ad1504cb8e668200a11b172bc881e044f0227c08a2047603ac2323d72de858c16f72e5c015be382602a28d3f50a8016ff43130e5d10dc40e27038e82bfd0cb4309a16de87150717041302c5415c16f848d2032b2396042b80e5a01d6e88ae4f73051e459307a3913fe075255142235d6cc62dba6e941d6a71e4323a08028b6f5c91229bc0a700539040b82e38729207c947c7ae5304a160f9642cd250c856ba59b828401289c9a41630163c250a1f2d0f8f42b8014200944393442c602c780a988f964385238591c2e86e206e301b901bae0714071f05a450c24862659630b6e51a4065643dc0195c1222a660512ee85cd1b13234bd0d30866d033801a0819be1f174b5105cd7203055d1c7a8e47915bedebe6f5eb91042c616e1864721f810ada1b94421a8e2700a1018ca491b019390a2c9916469019590f700e3f871c8856d1c7ca1f810a1004a2027506ab50c42244544bba96a16c4c86700d31051e4593096f513fe2ea2046ba2db90f58b66354510ade1c130d701bd7c22b8357218b202cd0235916ce8682433681a184a5886200327264310b4cc7be32fcb7661e0c0faf074b03efd15be382711a4065643dc03832496ba807d0e3a86e206f7837e812fc0b6e425e814200944195b1654a91150b888957028908225504809971e6f04015b91046c86d7a1b651b6c866d03380339c0d040cdf4b1d0b1f7067063a038624fb8322c323d20ec061246070331c1dac84f503b7228995bfc32392f1638241c312311c08ca388a164f064e82ce810d026e016d2080088d74c84011d50b68843d0b1e86c18647219200b38050a1c4b046f5625433d934ea059c02850612961d414790c5205000c8d1ec337290c7f42e68640856fb827846ba2d3c0b68859d023aa1101189415b564d4e2050fdce0c2701638770c010631c0e600e9e03c4a3c7859341ec35cd738671c36adf6410ace05216dc8c8e462f018c00c9c8c370b8904d9042b0e19925ae92d802b6ae788c0937f99c192606909b237fc70770b6e4bfa2df142f161895033d233d919ee866d066f019c00cd80cff034301a381a5e0d5e035a836bc0ce80d36035681ac80da006dc068381a58704808cf42e22b91812ec84b005b72257c0bba0bbf0231216a0bdb42b7c704e85e60dca24230ea1ce02478742db94858323a4690db0609b22ebe70510e7e07f303c592fec07f64c6405cb470188a26579ae0360b1ab9860e1496df234b0400446ba3239702c064e45a7816d10b3a04754220028b830e0040a4253380282ce017d8c524100111ae844d076383b3911ac84d96fa319005a8308566fb10fc642b6b801839c01d542e580856026cb616842b0136425ccb918ba041d081d7c078c47fb22c7dbfc43a381d8e37c60ffd04d95d7d08566feb0fff027f0ffb826cae638647216d9219216d62d9015360bdc060d03040305817ae6a7e16dea3ea431481c910e4c86e2037201c040e420dff038c013a5139e84de431d019110ba805ec172d0b1f1d9d2c8c0360a36190cda0670036281b556dec1a090d0886854d26219b40ce40ce70362834b81b5c21456c4f0b1f5cc704004362a36391b1e866d03380339c0cf40d0f06730225945445ffa11ae85080ea1a12880ce009774ba0233dc1a1e25ff2c2d0f8f03ac03ef81f6c373903ec214796f3c85120527814a86f4037a10c77b74a831eb756833303339bcb414796e8c0fbf466b8de390ccc0cce0290814884c8a056d57b3051e44ff814001eaeab7f0f41051e5bab229586d7a89ff0280016341eae87a045b7a15b46ece2a2842f30b0850e4887254393239390dc40dc6037201b941bec071d06fd838dc0e3006fa1b432a558172c8b9705fb06bf9183e9717460781284ce44100111ae8694434b298540cda06700b0b219b00d0c0cf70284811d5112e8896421e821982054dd290b180b1e03ecaa8890e488726437101b900e420718131f909682b686400579a2c5b3039063d06678dced428a86c54336819e80ada11bd044ba2198c3f4dc680ada63260a3c8aa7056f0dca50cca0cd71b918fbf846ba91b9147c0a16023aa21fc0890843263ab230b47973719431e8333db91c8e6423ac919c48c2929e31de92b20860043a021c8112108fa881f4244820dc22141638e71414791f7e897e1b7e0dc45149e36c242f32912828f2dc10403e871d4371037bc1bf407241511227fc0a000f575b4307a082f3098fd12ec9d4c0717a1c6112ae36c70f2b36ec1b61298fd0e3086e403932a22846ba32390a2c05150327211d50ca435ff42fa992882c6ac55828f2293c14ac09ff028003d5d0f409959458f016340fb2acf6131f8807d0e3a86e203920aab9610c1a510d2a8696469726cdc0cda0cde0338019c80cd8068606bf81af81b0c0684121e8235908d4a3b22c2d0dc60372037ec0df204bd504936c0403f21456c8b071d437101c915114147914bc0a4f052b0d9606cfc04d91b0e8d9f149d824e310a283efd0a0009ff03d023d5d32b23680500fa1c750e3c86e206e3037bc1bf40e2e039201ca81bee0e1f1b4322fe86cfe84004200a11b1181e2408026aa255c097284a102520132908740439023ea207d0912083702120102946c886522cfb04bd0251058a45952879544aba8249b1c87d88b14879582f3013640800851e45b72d9a41f7eb64503d0227f81eaea3f704bba25d96c32895e04af8369d0b88866d025316c1828f2140013fe07a047aba65655144142032b804a21222a171109728a2704eb8ace00b9a22dc08eb08d7428f21b151b1c8d8f51a4019b40ce00ce703d021a081a1e0ce604ff011a91eae845d129d047582b6285c85b723239327c2348032021905187c061d02e222ef80c5c19260c9d056d164d0b16c5972b63216559f178433b08c820021b091b0c91dc0c59033780ce02cca033f0341d62fc26bd2564d8644bb42db9173c208955eb04b98362a363d0cda0ce7067323c2856b02b7c15bc2c5359270b6e4320aaf383204100116dc8a67029a014d414dc0b87039d03ab81dcc07b507cb81f301f3c0f9f07d381f50100e040505bb016f9afdc2fdc2f78307a142c08670935ad6a8293414796b7c0fae466b8d74523308daf46db219b419ce068203448235908d484521af522b58884c235d0a3c8f8e45ef8d75c08ea848a022e81ea90b2409ff031d0b7280c8a87215a5801b880f9086e15be93029045381f291e7c8b261ae82dfa883ab5cf90330f0e828f23e3917be2ca803e42d7050a5c054502c90b72854fc19e80d501a7156a1844890ef015140b242a7e0a3c863d06678d3440f94b5794298814a014ae04da078723c9d69f80f8e456f8b2a00f90853e1ad4a179975fc13342244bafd08d88c8f43060182820448e2e4717a1c610dc40dc60372038780e500e5606ef01c986b0a3587423f028586a2e847d4329019450b5a06644316819010daca4554eb0019c81a5c25da11ae97b5474f046c4244821fc0a2a047d4e96a16801b0e855c4339010c00cf8112269fe85e6083a83e39204485ee05eb83c391c5c8e2f438c21b881b8c06e4038501ca00e240dde038701c98200c08d7423623239191e855d1a9d88e9d0cda06860350036bc08ea8489023ea16400a8a3542464f019480c9c8a2e1aa501f210ada188215e69117921502fdc469a8f3e56472303c186c25491e4f0c8f51b7a67b40ca296e64553215642a6c11f808d8851e4647a40890bdc0e2e4717a1c610dc40dc6037201ca00e240e5606ef01c380e4c047d4803016080a8a0b571a892d45d0ca4050c0cf6819450ad2851c1223a221c0c5a0f27522a86408647ad4381e7c9d535215144d83e422a98159e843c69610c8e44538142411ac86824683a1a150cda06700673836bc0d540dae0ec6064e862f064e92688f8e8be1016408fdc235d191c8fff02b60675931042bcd16dfab3e85a8a08d64235219c011fc10f1467f01a040d420d4706cb022bd0d0c8d0e434421a255994866d066f019c819ce0b4f034d01aa00d820678036001a641b6c064e42db245080c3a05e90c8330291a050d0f109120f8e5a368151415be34c7188c34c582f3073887874235d08d8851e5271893b008fab49c1a572245808ba34b007872d1b1141e050e029323cf92e4406aa461f819c12d4415b458b6225a08d48682433681a180d1c0daf0235234191a0eabcd466f019c046300d7606c3015e916ce861c321908d7464723ffc0914048c0246821fc08d4b1360341234191a0e86844342aaf350cda0cde0338019c819ce056d0222834981a5e06ce06d781a441a6c06cd0355034b81b5c04bc0603019390bf005264d3ca283c18be07aa44b30d1ac0c828976061f8253c262c1100eb0ccfd03e44235d0a3c8c8e47ff810f00914048c0246821fc08d4b1360793a1a091a0c8d0755e6a303c0a30066d066f019c00ada06ce06d7835d81b0c07c846030193916ce9a79432e016640c7c057c4229022b81e7cb2cd44bf010e032d2ac77163881b88200c071d233b08d7423aacfa50d0c8d0e4344a19b419bc0ce7033d01a080d5006c103648369c0cf006c006db011a9684085e6189b8cf941f1c8adf02932c460141ed072191c8641432021870bdcc3ffc626e341042f303e390bd28adf189901108112c856d1a0687c88320a190118be916a6264044219fa0f8e846bacfe408ea86864687219b419bc06ba036081af067f891f108e3a31782c2c15e916ce861c47b7045e0ee322d380d0490c30b0d08d746472160867a6b3e519f4a28b8122c048e02352c4d88ef4235d08ea86864d308d0e846ba289c0a28047548e381a191a1c868943368337819ce0682035d01b040d800db60235291682bd4235d0a8a24e312760ce7c08eab1320343234391e4e866d066f0303c0cf40682034a01aa01b4e068002242235908d48526423121148115c13774275025f809840f3e462f812e518fe8957061b0cea4403e90065255a3939481212f60a3c871d438f21b881b8c06fe0dc021c0809bc0a4f139f046c46472122408fab341100fa1c750e3c8e3f4371037180dca0e2e071b01c900e5406f1039481c2066e486824683aaf350cda0670034301a381b5e0cf70355036180890852642180142047920a17079f28f6516ce864e422e816640cb832c70f55046c428f22dbd191e88d6423521148115c045d079f21ea913fc334c19a4210c0090804484533219e919ee8518028d019b40ce00f274328a1a780d2c06d517db22fdc196e8957061b0315818fe8b9643169ce3828f2323d2d4285a234b7051e42442cb350a52060605ab031dc332414790a540a5f0299019a4200c87244392a1b881b8c06f0038e8381c664e866d033d01a080d500448446b2149908600452050b812210b3270e60d0c068e069301a781b5e330c46c32361d0d88867003390339c1a0e0696033e0355c08d484484293222dc08ba07aa42610130409728957197809669981a1a591a5c86700339033dc0d080448421832eb997382259089084301975a341d0ce006aa029328f24098404c111eca12e5116e045d04ab825990f5489ef4d41218f017fc239d0c2108d652888114830fe2d9e08028cf743380341c0daa08d642352944408a408ae045b8117416ce8f3e43d5216640af032cd463fa10e00c5a081f5899a255c12ce2fb61e4f051e5963a14c8200c8488592e87248200a2dbd191ea01f566d01c750e3c86e206e3038d80e480e1f03948194517ee0cb751522315814fe0b96440fa18100c7804b60bcb074d12700ecf82002235d08d8851e45b72c97139c48bce05e786c250938049d040305fc90d288695434b234b959f4866d066f019c00ce4056d034301a380d3c0d6e06d781ab419ee0d86034201b580eea853c08dc8235908d4a5111814893b008a408ae05b3a11d51dae859902bc01224476e048a022e831fd08fa844844cf01db50c5a050e021801da912fc0c0f028c0c9880c24871d438f21b881b8c19344cb7a387c14fe8a920a3c8532066b01221326886e20de108d743c1062c8366e1ab9189b8151449c624ec18f78c81408eab23243412341d579a866d0338019b00d1c0d6e06d7833dc0d5423b708dc81499647a887f079ba303d8c2c100116dc8448591aa2098082422cf4c211aad820021029142ec1c611ae851e46472235908d498ab5288822b80914045d048b019b119beace74b3522d9d1e9e8f664336819c025ae8b3604ff019e80db2064e58e9011210cb804c204c3013041e6e9aad425ca6b2d172e095705ff08d355e0a063c03082179530d81c760800851e43432343d0cda067003410337c11ac846a51e121158115c040a47a7a22f8083c0f665037027f85dfa31d21e6f08d745b72323908da0454059b8b32d11ac8b674341234191a0e85aa4330019b419bc06700324035b80da006aa08dc814996052850902e88c46820021029095abeda0a3c8b6f46078c6150cda0682046b211a908a40456022a022b8116e0f4f58d5a14a80a5a0532080321c910e4c86e2037201c040e3a072006ff81c600c2098f704e7a13a509bc84a105d7012e5172c8957031e3133846ba14790c24871d438f21b881b8c0e2e039201ca80de20e1f18c8a337d59ce8670096ba343c08ea845d07b32146012fc12861648229fcd2ec10010802add9420524b5d106e08be040fa3d9914fe2c6f09431a5d8236219b00d0c068e06b701b141b5e305f16eca62ad237212d746832341d19bc067006bb01aa862900612438ea1c790dc40dc6038881c900e523165423f011f516ae08870ad308d7423aa8edc0a4c8a0f18af08f245b3c1001191c8c8f42cc82cd80c9c865c0328a2fdc196e8c3618a6a10f40814a2cf4de9829dcd56c10010890b071020522099167c147916dc8669080321c911c9c86e2037281c740df417ed51cea2fe80bb004bd02e2249fd255c15b167542cd80c3810ea16cf198a594d08d7423aa1a191a1c8d0f4336833780ce00682035401a000d4a06a1046b211a9115c2f9404db8be5c2934235d0d0c06a00352011d5136e045d2949051e426b014c00a620528052b814b809b4092f0d2b0baf987ec2db9191c866c466fa33990cda067006738369c0db20d8f10a2819050c80861e030e241e97438100116dcb0d24204812701d2e0edf03bc01de41dee0efe040302ddc0ed0878243b52bafc10ac0ccf077725fc90d288695434b234b95918866d066f019c00ce4056d06b701ab419ee06aa06c301a100dac053c08dc823596052bdf611ae8c8e5862216500b2a075c07cb81fb81fcc0f1643fb22158495c8ccf4afb0b6e46472c1301e1c0f0743c603c780f208e9e03c303c5c199e2ebf03c52c22d084c04280f61a19b10cdc8cdf46732b39d0cda0cde03380339c088c088e034501aa00d820da7068f0349c1a1e06d906c78c230201e851511e4859a9123c8a17022e81939611e1ae0432e82ffc18fe861e0b890b6e425922edcd86c115119f4100111aeaea017b6862c83572305b0205210f860be044844338c1b5147c0a1702608c1c408ea86864687219b419bc0682069f011a9083c267a08b811e30235246991eccc1a10a2a045c0293290a02354235d08ea8686433681aa00a4c851608e3816a85b3c19e919ee866d033818ad846ba10c808ac08d64341234191a0e866d066f019c00d0c0d16067b8112110fe8cfe080088d745b72bd3d0a680536053701d541d5c07b503e603e781f4e040507d723c9d5d7e0ccf042b01f2939c4854517d8a19b419fe06860347034980d3c0daf1814811d5604a07c842b690a7822a02cdc11aca2cc15ed0c8e4647a12240a2a087f17fd219c019ee06aa06c30b6fd0890852651e482d9d09820508050b824790b32099e4268a408c1e7c864e445b8255c17fc07aa432e0bc145f9c8c1e438ea1c790dc40dc6070301c900e5204f44328a139465bc2dbd191c8c8f468381a580daa08d642352944408a408ae045b811741e7c87aa57db2255c09702fbd450b819390cb82fce0d3702d9d0b320578063fa18b4330e89ef43710381d0e08871d0394037180dc80e2f03928395c0ca292860d518c1e82362323d086004c10268a2ff85e0a0c1e438ea1c790dc40dc6037681c900de2047d4cf7865193228149908908d5742180339c0d88be4a0972899e4260025fc4c8a11220cf40682034a01aa00d820da7046b211a908a404540457022dc5efa8670034081a840d4c09b717ca014995f2e887f0224210c009842f920973137742312317d16b428980a2a118a11ae846c44ab812b00f54846242448245c16ce859902bc031fd0c5a198744f7a1b881c0e86f006e3012200ddc11f611ae8c8e4687834fc0db22511023aa2d9d0a2a087f059b015e00a4c844843272bd4463fc235d191c866c43372337d0cda0cde0338019e80d0406c106d3834f81a1e06d9046b2944408a80b67423aa2cd80af00515043f8193918fe966a4224219740982134610ac2eca45538bb645e868ccf03e303fb81fec07fe175f862f83f6cbcf51fbe07f407f723cbd5d4092b208008b6e577e01f181d9e0ff603ff03cdd5d7e07ed4d9b815143a98aefd45cb8251c0b9805ce025ca255c095804ad07b32bc8c0814af22455b0432355d0b6f4647219b119be9a634336819c00a2a087f033d01a080d5006d902932112108d48a170260822dc0c9c9acb432e02ff85e0a0c1e438ea1b881c5c14a0330f0c8f45fb88e750ca2863c0392a17951b8c38de52b62dba16dc855d1779892b11f0e05ba02de8bafc36123f5e16dc8c8e42f8817c817cc0f7e064b01e615b88aebf03f4a62c835721aba05b3a2cdc3504866d03410369c359688d644a306bb90af004b80c830400446ba11341d4e075d075f03b1c1d9c88d6575f8333c0d048eb6433681b15696cbb191d9c87594667ae719760a15b4318a2bcd0c802d0d87e72333d73c416417564100111ae84060407010b0085a0742074701d290e608ccf042b011210cf48cf74336819c00d8ab4f65d3a2e9343aa83d9c1f3c0fa70787221585ccc07c84dca215b562dc15b008822283112d040045b7212701dbc0768442b05fc95918856d17330775974483b381fec07fe03e281e411e6e8856129b8b9987e74333c5d0a8785442b2281974023a7910ac2e661738875997330b9e10ada2e71442b01e301e3c2c9a3d87078943f283f1810ac2e635230815b12464100111ae856d1731a113458ba235a0f12878c078f03a78318eb1720a7c054516eb854c8c800af356df414790b1812f44b9705cb42e58181202ba0b94c27a016e1426b014c45ca4600a163e3fba13f42dfd0c0d22c7c0f8c0fee076703fd80ffc07c504970b8c8b70c100111ae8c8e49d605cec0978173d032722d3c0b68859d0c08811d5081497bd0517052a5128c2ca44232985782002147916dc84da096c03cdd10ac0435091b06e51455a2dc70b99019e919ec8cf7433e24d940cda0cde0338019c8261a121d034f01a800d4806b0036281b481a2c0d36035681ac80da006dc034b0750d1aac05520a6284dc024f41da3029328f6528a2a56e422e017640814946a453b05c4858f81f181fdcb7c20a3c85000314896f50c8c8a57595b0401454fa15410a9046ca5bd8ade02dc30b1e1d6f0b1e0e7d051e497a25b950e148e16470ba87790dc40dc60372014a014aeb7460a3c852e5b972d0c167d0b5145b7e86705b7b110915e6ad0d8385238591c2e86e206e301b901c5c4b720a7cb7360e1496df2449054516e5054c897b21c292dbe4bba403a807e0ffcb1923f1e208140cb0b6e4647217c40be40be65a150d0f579104fe5a1b09fb57a90ade05b7a323d5b368c270617818600c320fbe56d2a19f15a24067203f62361c0b20053e02a2816d90a988599070b28acc2bf4b6751c7c86e407230b43509fc04f906430ffe8b60098f879b4100516dead87449f024fc1dec078003ba2b6355a240eef42c8014f80a8ab5ee112c843c131f03b592d8098c634df040145b7ab5c514de053803e701f541f1ead78568903e590b20054c43852b2d470bc225908782d09531f0b3290f2885a4455d046c4647ab5795a762d424597016600e8207f416a5ab43509fc2d12027c827e81fdc87e8568d02c992d8c3ed8403e871d438f21b881b8c0e06039201c085aa40e7716a02d4d8200a11b1113c089f02282d2c83c4227e95e3c22594c7c043c0797a303c5a365b021b4eabcb0dab04c20a4d2d3f0d2b2d0d968f0f1e968ea1e882c816e4834b01b555ea4100508d8889e044f8114011ec201f438ea1c790dc40dc6070301c900e04b4b2428a738a0a3c8c8f5686a13e409fc04fc04fb03b3d0ea287525213819450a340c6f09ed09fa5a1b04f95a1b18a559d511f20ad106e15199a1b880c08071d0c250c0f026a26318309419e90cf8866d03390361ccd146208c0e41b1531fc363a5a041e6211ae8897487421001112c8897421ea63a9156898f90cf48cf643368337835048d3624d7069455e58696839501ca49484323d1c5c8e2f438c21b881b8c06e40394039580e4ca162191e859120c905b642daa2d3d6714337d200e8b120f04876846679a9e82d411c785b7217040f188f5e43cc26cdc135c97d2191e8e2e438c21b880dc8071d03930409861341a091a0e866d0338036bc1b0c119833452cc3350706864344a19b419ce06c106db046602dac235d0d048d064336833780d0c0d6e06bb011d515cc8b2e0b6c997e4b330721472321b880dc80724071f24468647a1c540e4817190ca3072249e204e982daa968c341426bc25cc15b4310447060a3c9b84330f0b6e42e22311c0bb405d9164ea1671265432390c9c8b4f34f3066c466fa19b40ce006c1068781b6514f41360112e84350fb1196f485e0c1f828f2144493ec100111ae8694434b234b90cda0670033901a181b0c068411448b1ed58f888d642269114963d05b582db28a24199e0ece318b07254727237180dca0dfb037d1967838c28d98b32411b10a3c8c8f4527014a40a3405190328a11f517ee903a0964134a0ccc0cce029081488148eaf6a336619a808151115238311c1433d219f10cda06720343036bd286c11a95726235a0cf4867c4336819c80d0c0daf06c382b78453c1f6211ae8897444b25fd05860848c023aa1a191a1c866d066f01b040d8005b642da216342d54235d0cf4867c5322a19b40ce4068606c3811d5091c16d2080088d74293259a80d5086aa4336819c00d0c0d07023aa1228087a08cf4208840a846ba1479191eabc742940295c0a5c04da03caa8ab44c7c867a467ba19f10cda0670033901a180d4006c506d781a583a86a4ae06c3846601f7eabf543290285c0ca2a645428a8289808ea8f57423f0167818de05b642c6019150e4286e247cf0b6f46472323d0c9c865c028b019454c8aa551050b01e8132180c4e02daa16d10b180599032321c850e4486e206e3038b81c6c0729065ba17e54b149914ff5c225d237a08663083099709790670495d0b6e50a2860b949dc864044bb217491f441a091a0e866d033801a181b0c8a16191cab8e07dfa63bc199e197e15c8a19b419fe06860362836bc428a1ce215d5234191a0e8685466f019c019ce06be0355036181b5c05b6514f0190148be19060800846a446b2ae4c5742040a44138ae6947ee60ba080088d7422e0107808ea8976424016af82002235d080408270231260b9122e8b760800ab8911af23c24cb9267b90a2c14790c7a2b8707aba27fd511477183ae011d60a3caa234527829580a0007a055a8014200800a6494b0b059a856d4866d034101a880d502b574293211542330840a436c2257819bc04b94c7021a94137e8506080086a406d784660488a85264354a1aa919bc067006a30341c56ae845502328102912bc04b944df84f082002233d117c040a4252012e509da138611ae8c8e451f014840a280a27051301e55559a2b38023aa229c567608d64cb92341d0cda067006d7836182062193a0b180b1e158f87d9820022db90d0c8d0e4687a19b419bc0670034101a500d4406a5066f81a84545098490d7f269c5176e05da025201029117c08cf44df89e68200211b1191e847e0453811f556102af24717238bd0dc40dc603940395830cc2ab24328a36bd0ca425f30336859f455ec1f6208008c8e4647a1c750e3c86e206e301ca80e5218660328a19484be6064e4b3e81f611b5e866d034101a28119e994a32bf0b6e45b7a3239191eaad2433681b141b5e064e4329016780ca28c6e0607016b0183e866442fa81ca90dc40721032126368186c0b964657a17600dba85c44338012941a8e13920d0406940467a13b8094412e6080088d74376a1bb91bbc86e206e301b900e420e56038c0a9f408ea88a71559236bd0db2866d033801a080d4406a8066f81a84119e9860445f1ee186472323d0c9c86524c8f0ad6046baa981147c0521028a0289c144c079552d321c750e3c8e3e4371037180dc80e2e039501ca41c8c2a7d023aa229c50b607d9458f06ae4316411c70cac8235916ce868246832341d0b54866d066f019c015ae068e0350035b81b5e0d460356835d80d540ae64f6b0b6f46472323d0d0c8d0f4344a19b40ce00ce7034101a500d440cdf0350836d83e2eaa284c24819390b180b1e0d7f219480fb285d80328a2e5918dc0c4f0c850b6f4647a58a40f2aa5a6438ea1c790dc40dc602b6838b81c6c072a039481f6150b61286132301f650ca28b1e0c59022b80ca425970cac8911511acaa28428481a0952ac066d05cb264300c4a0b6742cc8cb782f3098fd1c5c8e2f4371037180e500e56151421a5132b2866d058f036bc0fb29198142d898552fb42db912ee89764f72a1295309c27e80a3c84d9147721448149c052914a7098fc542686ed4a1b21b880b22071d147007d994c80a8211c1e8708437201b941c8c0e3f084e2164451be1f6616dca9cd45cb8a7b40f2aa9f103eca16444b7aa765433d233dd4c8a866d033801a780d8a069602e2275312e2e84ae02eca4cb858f04424333218824c7d046c428f2323d146c0a37028c011f50ca285f903128a7480fb2a9d446e3037f80e040729026f032dd0b32090e0d3801e81163c25973167071e140d8c2682c88168421388cb74bdd872285b7a2e590bb029a4540d81f650b22109c4390a1c890dc40dc6037f038d80e5406f5038101ca408008b6e54d681e554eca867a467ba19b40ce0066c036281a580b88a9a84991051e428c097c41eae84de52052765467ba19c00d2ca55a534207d942c8a5bd858f062c8366e27db4c8e214880e3a997e02db216d50dc40b36059b864311c6c066d14ab23c285b7aa3790e3a871e471f21b881b8c06e4037f038d80e040e46084e216300b2207d94d9b8a5cc0f2a9d4c54b122e5c355a84a1025101e810c5009ce51de0c86828f22dbd191e8a37028c019451eae84de0e9b2a558172c8b97031286ab5094204a204e707a094ab0b9685b722dbd3a98a95605cb22e5c355a9afe44a3012e00bb26bf216dc85d8031c018100a941afe42f2a2e7893dc38b91c5e8718438ca1b881b8c06e4037281bd00e02071d039081ca00e0a071206ef01c380e00290e456b0a4a008d88c8f4ffda30990c248cc70328a2fdc0cb00aa60643218e8161e0b0e0567a303c124c14760bcc056d03ec2a44d0d289616433681a181b5e08d7423623239191e8508050b828580f40864e423aa197009128f160a3c9d360ea603d5d0a301e5651f885e602f68a41c0fb28b1e0c59284482c8898e41eae84de04bf099480f40862904e7a273908b212aa336a07d94647aa06c163c18b206132184922120cc70328a16d917ee059a0fb128dd4376a37790dc406e4038e81c604c7e143642c881f65125c09fa042b0a3785036647215ac6472504685e602f682f584c7e8e2e4717a1c610e32871a4371037180dc806e506e701ba00de80df6038081c180e42072806f7037ec1c0e0712072b01be40e1c07000373024bc10ac285703eca16440a3c89fa145a02999141e9a8e0802846c428f2323d0a581966142d8a2814c648629025ea321d18dc063a0328a13780bf8242744e72904130fc1e8109ba288043048305c08d88c8f456f099180fb08aa60328a19480c4c24100643a11f50c7404890248812401eae967d02b527b95152c069644b7819c009aa0cf71296879582840a1ad50f20896421e0a1a4181e659e16dc867a467b233dd4c8a866d066f019c00d4006c506a301a5812ec9849508b0795532fa5fc8200a323d4c8c06514313097cc0bf824100d4fa303c097c04c94b2696568c4119e68647a15b40fb0a5f34c8f051e45b722c7813f418b20d9b825dd12ec84a104ab8a0d10a582844542101e8109ba23480252865482e24442422f616d608d88c8f456b015b40fb0a6460328a8e7446e4236e423ea1379123e063a13df046c428f2323d14cc8a0f13e88a0990a1c0a1e023ea194509121d36032e1d7a83d029a0d3254303c4d349e580fb2892f13dfa215813f42815456b02c78316427db4291016d90b349d9208028c8f53e809f9d3238871d438f238f91c7e86e206e301b900dca06fe03950375c0e040729072301c200ada07d853f904a184c8c065151b903138190c863a031c0137846be89ce420c88b6828f22dbd191e852c050f097490ca28c6e0603832190c502e5a08008b1e0c5909f6d0a4405b642daa65f83338866d116a08b24205432394fa205b642daa2cd8333891e303368471d0d5043960a4262ee191e8e2e4c4e21b880b18071d061321849316427c10884816d90b340606081307d882b68807c3ec41e8113ee27a942c6022b810ac08d64683233781a8c9eb611ae85264c2488edc355a8475425202cdc8e5412880a101aad431084e493d3a9e88ffdc42711c8c86e4071f0647115ac0856058f022b83164110902db216d511ac8b36059b84698c86415d00b2210e2083b05260212ca5bd532c01c850e448e46456b01b881b8c06e4037901bd81bde06fe070301c540e540702038481c500e380729070789d700f4084dd04fb824bc10ac276344cb0303c183ea76902fa865a509440508021e0606444b42dbd191e965a0c6a8c1f929682b783ec41e554d6816290b0ca3d5d12ae063a31dd062904fd024b810ac051e539ba28f84ea6852c4dc90c8f53920235d191ca73f03caa8ab4144c0516028a898f91eae867a433681a181b5e04754327211f80ca48f9e16de8996139502e592fa807d84c7ca303c85dc147916dea6fd429609c8d4e4a272a05cb2303c183ea5c245d701164274c18144b849b80422c812d0b91c323d4e44991e4e401e560bf819e9183f08d7423623239191ea2ad131f219e919ec867c5322a19b419bc067202910285c142c068606d781af81b0e190c023aa19390b688489032e01664167c847d4328a4dcd4ba80aa70b53a17e4543411b10a3c8b6f4647a29994bbc25d2450781438143c07954b0b059a808fa86514ea6216b018dc0c0705cb29730172e04de0d7f274f8b8bc11b10a3c8c8f536a297780a1c0a1e12e921e5508fa86514513016b018dc0c0712e60f5783d0213744d68899612f30128815bc0b6f4647a1f614d8a85c503028307d196c17fa16de8b965341a2e5c34e29afe433685c5d1a5e0daf034aa12f019bc0d36036808abd17de8eee11ae846c43caa997d144c051502ec018e01eae98ee427b2255c118e18e0423ea19b408fc59fa0bcc05ed0b07a2f584c7e89fa0717238bd0e3087194371037180dc806e5037401bd01bec0701038301c840e500dee0703839581bbc06f9039301c004d0207a05341826bd325414800a4299fe4bbc04be4c6508d7464721e8109ba265f44cb012883a868977433801a510d2a8d2e468781a601a6e06aa036c819b419bc0672025e01a801a8c06841157a618008ea8a27051705919194c193a0f2aa63305130f5785b7a19190c8a862820990df646fba1b881b8c07240391109c820021420094416160b35059bc2e3c226a081504a2450916160b351ee58328a31b9223c19e90cf8866d0339036bc1aac584221d82dbe08008897444b210f80864102a0a3c8c8f428d018e80ca28626190f063a48bd046c428f2323d0c520c874637018e80ca284de121502878484e89ce45332241c08b21966043b85294255411640942047d440fa25dd2e808489041b81a510cda971e0a280a274c1f0ce644af8339c1b1e171211ae8694434b219b40ce0068606bf833dc1b0c0475444b2225d090225c742da221f82d54219c112c848c08eb04004b350585812ee897642522082828405858e9b412b04bb42cfc0c4c705a08d8851e4647a9799149c0a37051b0194508fa862602fe127d823621479191e8a66450f8144008fa98660ca3051e4647a18a44bae0a6652e922878b8c411b10a3c8a4e3009172b022c8581823621479191e8a66428702878ca3c1005118e0b164ca1a211c84cc100111ae866c03431ff0831d0c87828f265bd32ec8a4e028c180092d125ba86f301c188c7496c11f6c9e0b030927ae90dc4070a02a82150526ac3c5c3c34840147b7a96943b728e2e437101c28ee7c1a841a8e5902181e184a3b4c9e061edf066d321d06e1437321b881b9c071d039081c68a2945269452606c152208d868290814882330966a06d7a36d90cda0ce7034101a24c9bc18e827ac11b1191e8596059783d190c528ada08028b6f4537814e01e7e854c431481c3127dc191a213a2d9e0a3c8b6f4647a30bc0c3405c607a7295a90c8ca53d428681c8909548dc60deb04d24257018d4142e6a1216de8c8f461783d3934a893c50c8d0b6f4647a2f9c1ebe8c1e431d038f945ae191638de12e611ae866c466fa19b40ce006820687811a908ea88b74a850b6e4284058654a9296160257075310b9a17122c5204a20284013700a4c84e24c2c86a9822e81db92c1606454c7089ee831481919278a13a2080088d64cb0046a9299a361d0ce4067c4a5b253002b6858e114f41a190cda067a02b696c6846ba94450d048d064683a19b419bc06700347035b81b5e0d76036e01aa84a3419b8116588f2423ac235d191c85a605a70193908ea91ba422a015542bec235d11ac846a422a111086c3a29e8c591b82859301479191e8adf02a621c291c2c8e17438621b881b8c06e4037281c900e28071c071f0391c49e4852e04db019190c4c065142ff1aa18647a30990c2497f920510d8e036aa4e18376a37791bbe86e20372037380e3a07180727991c86e3a62fc87d48514320c7389179c0bcf361306ea46eb21b880dc806e13c050fff04cf2933026841005153e92514547100282c816e18200a2dbd14de05380a9d05160c05097f133f0a1705f78caf84bba25d9094c820a10ac92ce191c866c466fa19b40ce006a8035e81b041b4e06d90320a1901186e061e032728c440cbc2d9e135e24ae43380343c215e92b21b1c21453a8724614919051e4295040192fd6269a11ae8b6e46472750d394222f30e9b06fcc0ce01bbd06a781aa81afc06d902e2290900d8a86c64293219b419bc0da70ec7819050c9c9be842471d7485b729210394222f30dde817110d8a866d3693214545e701b150d8c8d8e46c7a6c240cda0cde03380339c0d0406bd036081b001a1e06d906730235908d4a42411d921e282002878946f488670224210f8099a84923a8686700687842bc48c223cb3a990bcf0db523a08653a3118200a13d509ec842412dd08d7464721939194e23d216cf0c8e46d3a1b554838a4184336819c00a2c051506bf836bc1b0c05aa1215864e830318d28ffe8c8f8293259a80d5086aa4336819c00d0c0d07326f0a17050b02cf8d42c2db9191c85b80317019393aa68daf436ca36d90cda0670067381a0819be62d20c3a907e0b3c2d9e0a3c8bf74795127c0d55051e450f031384e7c3239142e0a16032722cf91c1430f80c9c862e0b8906d5520c219c0092c47f211ae8da7436aa19b40ce006860355042bc836c14792d425c6a0802843802d10122108345f5a0dca1bea0802846c45b7a323d110e0886023ea207d087404ca4254820d8172c8ab751520159823781946191c86944697219b40ce40daf036b019050c808c5f031881939186e6dca0a3ca3be191f0bbe0b89046c4647a1bb40e4823e151b0047d8647a1c900e54065146379bab8bda06c1846ba8f546474235d0d0c068e048f047582d302d3886847b81157c245c2d5434d91a6e8cde033801b500da2753639428bce143c6726191ca3b702d486d2c29348dcc23ec1420293430d8643c1a080d280976516f09778335019a0328c279c26f432390c9c8622028a1646846ba24580918048e118c0b6782002235d191c8916023aa1200114c0b67420521980117e16aa0d04069406d388e7d11ac89774270064191859d7b833e81a08bfd42dbd191e85fa05fb97e9846ba32393a869d4c519e219c00d2886954b23234dc0cda0cde0653026390d400d46047f193f834a01a680d5004b95157a265c2934235d0d8a8d8e4336819c00d820d0f114c0b67846ba1b151b1c866d033801aa01a1e41b60ca28bf706270168865bc67b4d4fc2dbd172c9a9f4717267b50dc40c4e038089ce837201be425ec323d0de40724024a216b4328c8d54403ea3294308a17b41c5c99ed4371031380e02273e16de871d438f21b881b8c0e2e0381069c05cb42dbd191e8b964d4fa5f5438c41b151b1c8d8f4336819c019ce0682068783398c9bc11d5142c0b37120d08d746472750d3b16067003272343c0d54051638b10b6f4370a1b990dc40dce038e81c68172c85ed02fd0c2685b7a807d0bda2e5a0d8a8d8e46c7a19b40ce00ce7033e81a081a1e0ce6046ba2359326e18ab333508d7464722d7c166e0b360b5c84758517091e846ba32390c9c8b3e465f012082934235d191c8694434aa1a591a5c866d066f019c00ce40daf035f01aa81b0c06d60320a1901186e064e432f032f816ce852642410b3e846ba32390d288696469726dc90cda0670033906ee51afe06aa036b019200c829d6f032a0329c0a4c8b67424705aa90c184008b5705b58453a2d59165a11501aec953511ad06e41c8d04ac09e31fe311ad0400433d01a08112e841111ad0456046b215f1213c341a166e045415ef0400433d01a08112c841c08d5066c466fa19b40ce006c1036c816d9453416d60b6c85b5446ba32390b4c0b4e22170646457fa1c891b8c1c5211ae84810241098e82511858860791f4846ba19b119be866d0338019e81a1e08974874889685fb816882ae4235d112e88964218a083846ba3239233063ce0ce05c0211ae90b3191d05a908eb119802db24660221e16d611ae866c466fa19b40ce006c10687816d90b6a859d24fd08d74647216500b2a2d9a335416da2c2c25de0cf496c333a108d74647211d00a02050205030281c0a080ea6076f03d9c1eee07bd03df01f081f0c046e023801928192e21464553827e9134410c844bc265825f4147916dca1d950f101f1519ae21f0426d01e4944a8866c4337219b419bc0694034d034f841121afe45dba08a820022db91ffe21fb42b60882c0a4c85b202d8016c4445484021042a25180864069a469b234dd0cda0cde0338033fc1abc0d6e06bb81b481a0c06950365019d4097297170256017a1150e0c6702e7020b908d484560231215c82c2c100116dc840a4256810f8133c869e469f234fd0cda0cde0338019f40d0406ac035d0367c432e1a7146b7833b835fc853c025102ed8188c0421446b222fc115e91b90af5040045b721aa10d5286aa4336833780ce0069e069b01a58410a2089020526bf9095a822a0800a1f402052821508640d36481b88978256810f8112c96ad133d0f6e42b80877843d2858c058f05b903dd47cb80b2421dd43922766d0dc4063821ab0ccf10a2a14992c7c1b162fa01c2a0b241ffb084e25828dc0c147916dca17f10c681f1519ae1f2e07b7215c0435821bf4336233990cda0ce7034a01aa01b1e0976429321711095c0792426d218f83732402d036486e043261cff4362a19b40d5086421c5c2e5a0800851e426d01e493a868670069b834fc410a040a4256810f84cf4147916dc8fff02dc08661432e866d034f01b38432a84da03c9215b03a8689470301019c009a28d370222898790aaa195834a01a69044c251c12ee8696433801aa80a4c9f8f02c91fd08667814990d5086aa4336819c00d8a0696036a88510c17411a911ac841e0413840a82c6085cc0a3c8b1f02c682c780f8a8f6e43dd2335c42e205703e79215542d91d7f828f22db913fe050003d421e753e261ee5434a21a550cda0cde035201b140da40d460368085690b7004a506330138508ca13ca16dc85c443110257c4280271a0800851e426d01e493a869d4c433801a5119ee0d37033682259410a066c021f040a909f87b88a468b6e85b726c950ba419063e322dba08ca13c20ada09fa028f21608420e858c109b2335c163e1f161edca12d4dca233d919ee8cde0338034d80d2c822642461b944200219e919ec866d066f019b01a6c20850815051e45b726e510cf48cf7433e219b40ce00672034f01a900d8a069606ab017110a4c84b00667825d90f8a85d902ed0267c09e2079243d42136813fe83ba0a3c8b6e47b7283104186a0e70dca219e90cda069e035201b140b888bce05db817640bb407c544cf813c40b241f2e03c921ea109b4063a0322a1c851c8c86e20372038b8ff44100116dc8b9e02e6017340b9c20ca10668225d10cc040a4336219b90ce2866d066f019c80cfa0682034a01a880d740680035c861142372823619ec8cde069b1a74820026e5119ee8670034b082ac25cc1994c14482d037288b6e433d233dd0cda0670067f81b141a0e069602e2225d912be04b0326b04005053882a408149b94467ba19c00d2c0976420e81078a4fc129810cc5d0208008b6e4336219b90ce2866d066f019c80cf4067d034101a500d4406ba034001ae4112e889644bb225dd308a11b90433010740ba40ba61045a16682bd422bc88d417644cfc2db9128e097742e604c484a3010c84c3c110023ac12b4205416480fda878203ff18bb846ba19b119be866d033801a081a1e81ca080088d64235211588cfc235908d4845e022a047584a384b98219098e8370a371d0dc406e4038e81c988cec1284d38c100111aea005502e0813d089a0472075f03b1cfef4235d0a3c88e603a103a380e7a874a48cc214001b5e8e674336822b8caec235d191ca047450383b780f7a07c20f9e87c58ff30147916dca03a42dc816f01fec87e944ff814001ebc878c50170f47828f22db9402c89ff028007f89405285ba02de83f5d1e3c87a644570656411ac9eec4b1e06828b35046611b5e8db643368339c0d0406890f8b862ac3d1418493b50309a08028b6f438ea38f90dc406e40370a00d83ff059a823308daf46db219b419ce068203449df987170385c0aa08a9f453f029fc172c8549103f1fd003f6a1f140e940ece03c101ff81fec62ee0c249027184d1fc3191f1fef061321c751c7c90ba037101b903322072407231fa48cda040a882a817e817ee19ed0c25089742190219cc20c1c901c7c439a1dee0efe0b0b17fd8c2d09c683ce21ec40f5a88ae0e1691988fe40b6f85b7a1b850dcc9b794371037380e3a0721038d018490c8c9fc60c8b1fc5428081cd81d4e0edf07bf03e1c31763dda0c248c2642f118968647a7edd1c5c8718437101b900e3a0721039301849184c86464322a196082442dbd3f4086e2039207eb11c8c8e47437201b941c7c070c218506464322a41ac3f4e96520c250b6f42a827e6454fc2dbd191e86464fcb864585b7a1c280e420550454fa19190c8a8baf05e38b96831403138842c2db9094416290d38a12f00b9861620a3c8fff0fb381ff00e8a074603b103b181df607c003e081f480fe40fef07fda46612cd40b2606d7a36d90cda0ce7034101a243d861f734280064dc3d2c46141ffe193703d2a18a40c8c87214723a1b880dca0e2e03861dc48fa6a1ce00eaa0f6703da81f301f3c0fa707d724661164c0daf46db219b419ce0682034483c3910ac08d7428f2792513fe050003d527bb479f4235d191c9f0242808281c0a080735075303b781eee07bd03e101f15164c1f030f9e27cb83c2c76980c248c264b4ea17d40e4286e2071701c90233a07b8421a86e51265c131a0a3c8b6e44ff814000f50879d4f8987c5d0d048d064342219b419bc0672035201b141a8c0d2e0c2287b950b8885da05db84f182002235908d4845532bf0b6e4336219b919cc866d066f0339c0d2806a203528363c308a05c444af825d90bb413c610ac1e160a3c8b6e464727b4d0b8205f105f301d081d7c0f7e07ef816e40b780ff64593079250a00078c47a3a215832b27b663c7a235a1ffe1ee542f421b251b2e866d033919548200225d912ee895e0252040a834d234d90cda0cde033601a181a0c64de1ffe16b704bba13110bd095271a6d0400446ba7b25089a044e0763846611b5e866d034104698f53a7b040e94078203ff059a8080084263d510b260f5b239fc0ef207f40b3505c9078bc1b841c5c107448fe9dc48f56a215c0e580e8e0f05846611b5e866d034d1e088b6523b7c1f0e166a0b9207868214040a8200a11b10a3c9e7c444f0114408f408f6039601d340eca04760767a46612cd40b2606d7a36d90cda0ce7034101a243d1c85000c9b87518647a16b83b4c0612461325a750e4287224371037181c5c0724038a01c58233a16ab057fa19685a3c2db9191c9e2d45c3018500c2a0c2e074703e1c0fe805ba02de81ff9164c1e514341234191a0e866d066f019c00cd8068603520351819ee1e580ed3018492d3a87214371038b80e48119d0dca07e5828f227fc0a0007b143d3213c93068271a0a3c846a446b279250a000f1e43d3278e8f20c76980c24969d4390a391d0dc406e507171da9846ba147913fe07b142352229c08ba11d608008fff03432343d0cda0670034a01b2434e28cdf02f40209c30ce102a08d891984b0b059a81b5e8db643368339c0cf4068203448784110ae08f7023e039781d2c8b260f0b876980c249e142d3b051e4280064dc39a41c850dc40e2e0392103082002235d3c02842c02168448838ea1b880dc2781a184c85f53b27071d471f21b880dc80e2e3b8f051e4eeca77ed0ef20fee42801dad8ef681e08080088d7428f264dc08d488d647a7a27f81ecc88be022e86584205414790a000b260bfe877683bca1ddf48d7924f871721b880e3a06124613276a0326e046a446b21e850ada43c6326e1e7a3b701dcb471721c690dc40dce038501b980802859002a822a7d0a820548103f1dbd03e30770c0b2077161c2e771208bc11aa234a11a9080306e146e3a1b880dc8071d039310308593076e51c7c86e42c8f1dac0c25077907f722c982c9806124ed6238b90dc407210323218a4326e3d1a20e88e47437281c3092842fdc0bf467b620aa143c485d199185b7212b02c5204b944db82e7809e285da0b890b6f439221c990dc406e4038e81c602096309a080088d74216010b8263432390d5206d40e43852685b7236bd0db2866d033801a501b1c1d4344bb225dd0e6484ae25fb073509812750d0ce01aaa128e25de3a869d4c03380353c0d5406d937d10b6e46472329c186e6c32114c467e16dc8c8e434a234b90cda06720362836bc0dac064e4320a1901186e06300b89056c33a308d746d3a1b550cda06700343033dc0d540d86023aa14990b3c04ce36fd0c8e4327236bd0cda0d9f06d381890320c25dd128e040045b7225dd12ec89460257012b4e974337c0d2c0d8e04bba251ce7fc1001080284a104a3013a108148459041b881f820022db912ee897644a30251c12be095e0d9e85c4846ba237c08da1d1d450b814990d5286aa466f019c00cfc0d07034b025dd128c04a22ff51d11029321aa50d548cde033801b400d2c06d504bba1905094474260a101d08433681a501b3e0da704bba1905128e1892191c86c506d7864300c9c8b674e7ea1b5139d41b5616dc9b4a0b890b6e4320219050c5c1cf045bb018910da086d1466f019c019ec0d7e39cd0b6e42e22251c12ee8695434b233780ce006be067b86e5059f4389d2c12162a0c0817960ae81b6a0ded873710e5a0e97353d0400446ba2db9393c84080226811c4080808de0e5c065750cda0cef06a701b141b5e0dbf02e226f0812ee897645df0257c0bba04ae032021b550ce00cf703550149937d084c20330a2d3c0884112216dc8c8e4e54219b40d280da704bb219010c828bbe065f018700b88864e46c7219c036cc2db90d8a05c44de1025d9177c1c150c810b6e4360a6c7c6c34100116dc8c8e4df9a14d014dc07380202816f83824861c0e190715c38dc9c8605b3a1b051b0c866d0338036bc0daa064e465f0640846ba32390cc0064e46d7a1b611b6c866d066f0339c0cf40694035d0369c1a4e068904bb22bd90c80847544ef023f812cc84ce08910c8e4e2f82d9d38ca0640432f0193926ee163f1b5f0da7436aa19b40ce0190c4355134f846ba1b050d88866d067381a181aae134f08eb08d74647211b4386e1c394336834980d3c0daf0c860193916ce8d864362219c019ce0d07034b01b541aae097744bb219010a4c865d062f825fc08d48966424504d183608478c5b3c235d191c848e0517058ac5b3c3239166e05780e160193932bc36be191c9c150320232f80cba0c5f0e12070884bb4707c12ee8d2e433901a1046b465781a4c09664e0b814990d548670068388d684bf9a8285fb8cb786d72339c0d0a235a11ae8c8e4320a369d0da886d5436b236b90cda0cde0338019c819ce068606d7835d819ee06aa069701a140af48977459b82cd808ea864e4517011a90a4c848a0261044882002235d16dc9be44de1025d9377a8bbe0216010b437aa1902191c864e45178285c29342db90b8886c5433681a081b4e06414de8215e046b42db90b840b86074703b1c0b7a6c260daa867035df04004413810542be42db9191c86404320a18780c3805c44362a36390cda0670036081b6421902d9e1a5c9bb94339018700dac190616dc89764da522ef8c81c32390d288d2e4336819c81b5e06d60327218b832041479095a095e03cc214607af4181833242518086409774262a4cb434ac1bb521786e6a080088d7423aa2cdc10ce05b64224215b0083a110a1bbc8ddf4372037380e300e4f3703056d2383051e426d01e6135048a160433813191a6c8cde067b01a540d52044844bb21338293429990dc41c1a0ada16da204446761bde0dfa2f8908d745b3a2d3808ea8867089106e1437321b881b9c071d038d0408861342db90d288d2e4336819c80d8a06d60cd005c4830f0251c0c8299d712ef08d745b7232393660866d034101a500d50192442352235936948bbe02ee811500cdc8cdf466f019c00dc00d0f036c811d5122c0917029321984142e193a3652100208008b6e434101a5032489b1002352235912ee85c4420f0209c1b1e840a46738ce683f6a251c12ee86944697219b40ce4066c034301a10c55c10010cd806860c55a1a110ce40d2e04bba25d9128c04b008150b6e43de81f08260486a84355219b40ce006c5034b01b540b889b0d12ed061e0320a369d1b5c866d0673819b00d0c69f216dc8da70c9222ef832042d9d0b8899400d830b6e4d6a219b40d040da70cd0017111b1c8d8f43380339cd6b42db91ffe619208009aee4336819b00d0c069e0205262ad087c0d074268219c009800cf708910400433d01a0811ac84540d70010293156843e06872112119bc04c0069f04d0846ba19b919be8cde0338034f81a1e0475443f814542694343c19cc62ae16dc866c034301b14315685c44342a668119ce36ba08008682034a01a6808d488d6425ca1311098a841e022b028f8088a040a4268a19b919bc34fa356416aa1afe86c04336833780d04066e068718ab846ba11b4122e16bf350504562d290b6e4d38a19b40cd806860362862ad0b8886844cea1717865ba315881b4181860f412a84e7466505b7c100116dc8937024e03b780ef00ef7077f01e091ddc84ba434a21a591a5c866d0338019c81b0c0684036b023590c828454030e015e032182d9e34f6235e08a8235a11ae8686034f011d50a2a087f09a30685315706860836032391b5e0dbf0330864e866f0d16846ba32390a0813121ffe61ae0c50273e181e269e1b0c8d874338019c80d2c067c025ca5c5c0890887f12cd04cc098b066c4337219b419bc0682034019358d2d0693c61341468328c40190e4886e20385054e84fd013f83c842dbd191e8c2f030d09cf8bfa97fd871f21b901c2e153a0d0486844336819c80d8a0d2e305d040142362147916de99c74c8b81c750e3c8e3e471fa1b881b8c06e403728373c0dda06fe071301c541c5c072406eb81bc41bee0702038b01ca41c2e070805738299923368a97053f029fc172c881f4d088685c3430047d449385acc124c0b1742f20425821d04888647a22d9087404ca4cf101398b1cc6818116c046c428f2323d0b5c1a06023ea2d190a3206592e470c8f421d0168833c4194608d88c8f42cb016600fd08f46429f015691c3c8e1f438821b881b8c0dce06f7838b80e3c06fc0cf4861082d1048888038d8e85b7a323d0c0c06042fd30b6f43020303ccf2c4554cbcc12f8172c84a8099117dd0ceea37180df00df732c5051e4647a38380e3c0a6646638c1f88508d2e82b60674044bc19c869742b780c081842112c867a433e219b40ce4068606c3846542dac2cfc9b9c12f826442fe80ae0309a191e871d471f238fd0dc406e4037281c901c8c0de7038401915231c413616dc8c8e430b0ae682c8949882188475820022359335e0411089308d7446b211a9114c048a08eb0cf706c310e382002235d11ac846a4c9b81070c03416d9333816d616dc8c8e430a0185463fc2cdc166c6432090022be0cd88cdf4336819c01a1e45fe33222e5a110c04b509ab0e2e438c21b880dc8071d039304018308c401913de97b70e4b051e437f0381813de84f844ff04dd85b721f400faa17120cd88cdf4336819c01a1e65ca22f611174b6705b58236214790dda17c332df06820360864882db410050dc20def06fd0207d097a59461bde0dfa025e84d48236214790930049908fb04be099308a608eb08a6045f040a833681a0846b46564135e04a22e2f06944697219b40ce4066c034301a10c9bc147912ae04ae04af81e551eae863a028c04f5828481674086c241a08fa86514637016b033241bd81c0c096e13df066d0d8b04dc09c30da746d7219b419ce066c034301a1411ac983408d5046208d5051e4647a1c900e5410060328a181816ac051a0cc9051e428701160274c323d200c5b361b5e866d034a026bc4bb444502dac19010c82862e030e064e838109ce8803103085b7a323d17ce05f40c2106e146e3a1b990dc406e406e701c740e4c071a203f059d02ce0235d191c868606d790b1846ba225d112c8434024684758320219b10cda369e0cd88cdf4336819c00cf406c1068790e488e0a10d4c6842dbd191e85d5032c062c82db216d50b3a059c21630b1f1f7f051e44ff8639929301096426ea1c850dc41bfa0a3c89ff027aa5260212c986d1c0d0fff034a01b2409728976425285e885b7a323d0baa05f90826864282fe02e592c58194616ac19920ada1f620cf48cf64336833781a5e0d36262704352ef304352f67056d0fc3056d0f1317b80e3b0ccf029201f140ffc0ff62db90dc74b4a90068290814880a4811984b35036bd1b6c866d067381a080d1262ae0b6c86c146c3219b40ce0066c03430341c080088d7446b211a908a80456306104402fdd040042da21561155e9883455f829d8082a5c421c5c8718437101b900e4207262e5105d5172d0400446ba1b051b0e866d0339019b00d0c067c044ba225910cc04340220021f808ea8ede07b3840a8c258b6e833e25af40ce459fe0b321222080088d74362a36391b1e866d03380339c0cf40d0f06730225908ea843d081508d74343060bcb39c1b88390c1b8871b41a500d92171702f40977820f097682d603038902c17110bd086c5433686c982848229c0a4c88cf4270a13b026e4341919bc351a0a10131211ae8b6e42dc029d80a88082e421b011d50b50048a02da215505634602029ec229cb65c1294308a84b944eb84dc85b72129409c485cd12ef0400446ba32390c9c966a06d7a36d90814866d0673819e80d1217ba112d0400446ba1154114e040a422e047585b725e1c4bbc235d115e88ff047f04c6875303d9c260486a84355235590cda06700339019b01a0e067c046b2461023542c7c7e7419e919ec866d066f034bc1a6c04bc09890b1f0e9508d746472443c0b3a059c023aa1939145c045c123d0ba602e709778224a23f8457c1460146c6006163e1e4208fa84de022c09cf843f040a820022db909385fca115e235a191e865a032c057e826c8f16826c8768844b221f8b76c100116dc8937025c8768843f16da860782b78308437ed1b8c1c960ca28b964b06072685b7a1c751c7c86e20372038b81c2e0b964547854c828f23038146e0c1f4533238fd0dca1c2215bc157217ee5a5a191e85fa060fa3038944c1b881c5c46be16de8c8f45f3817d00fd48fc74927a15c01c2e948c0c2104bd134d0a3608fb070a4371038b80e481006235f05082e6f13120e3d0dc60e53043d08eb0c5f0c9d06e21bf50dc61c0f04400acb047543368686820022db9112e867a467b233dd0cda0cde0338019b00d6006c5035901b400d2c06d502a905e252f3405c445e7025d90960040a4252179885b721740b274100116dc8c8e4253010540b888bce04bb22ef818fc86244653016702ac4100110cc5db216dc97404b8b973e85b7232390c280c2e03d325ad4086a05080b8b01389238286a24b1e1724846ba14200944171608e0a1129109c17244337259a919bc048c033c0442821a05d3c2ecc887e020525ab0b76c100111ae8c8e498684874112c8475433d216a00cda05b4433601a380d6a0daf02aa0167008148564456321939107c0cbf295308d745b7221382e488444033724c34243a0cde023aa357c0d6c05a802da215509884225d2c7625de179e171217de0a17098d0400499f08d7878f25ad4b90c10010cf49716433682538b60c1104296014c143369608858f8782858f87f6858f8fae8200a1068106c13a6191e86464322a3138826c4854200413784e7c128879f41e692d1c84ac0f6304004427012e5083a225a0a2232de2e04323e181c19462e082dba0cf48cf64336833781a5e0d362e0b0b6e47ff82158112c8cf7433801a581b2c0977425ca2edc2f4412f04c3c25dd176e12e60cc40cc60b1106d923310b6f4647a5bd00ca28724439321b880dc8071d038c040d8309418180c24871d437101c340e220aa62dcd0400446ba225d112c8866021a0110080542d5856744bd10a7c47ee0e1405450a9b12f64b6f16ca83710e2e8385242688034291c22064662080088d74360a361d0cda0672033601a180cf8040a423aa10c444bc49f06c3419450c0c18460868241a238892f6471721b883854225d112c886628ed066d06d791988336040a86079450833681a08235419f123f4067206c385b5848f228b832741e3109443d1e1e3c84a20f4d046c428f2247c0924299a0b6c909d0d2d10380d3d163c0cf50b6f4647a313c0c4c406608d8851e4b5081605090c090714cd046c428f21214121e299a191e86464322a41d10c4c0662038c219450dc81c9a105c88d64a9a8674823621601288415fa16dc8c8e430a01854185c079a43d8a1e99144c04fa0284013c509c486a4433686a286c385b683430475846ba323919be8670068781b6408ea864e428481450b354235d0d0c068e0a548475833e2589d0ce40cce06ab052683362337d0cda0670035401b64b08410051c5e871a46e3037381bf606e60b28881f85fd04c882a40a9e862782fd80c8c960a183f06e8037a037d810ee5876233c38fa080284d4442309a685d30aae820c04c8838ea38f90dc406e407170391884b41a510d2a866d066f01a801a8c04dc09c50526433686a88205219b4336433dd0ce01a5a196e19461b5e92364336821980cf41476112d0724439321b880dc80721038c145585ab1441832724288360c12b0144c5866191c867a433e219b40ce40daf06ab046600c9c85140a4d0b6f44c7a1325175c255a0a1004a2025ca1a510d2c866d0338036bc0d5411980a4d0fff03c722f7c3c441b9038c418e83b74523072341b8838ac100111ae8b6e4647219b00cec0cff034301a381a4c069e035a81b140d9006d206d7836fc2b5a86c243622337819ce0d16069b01ac80da006dc06ab856f02b9e0475450b024192bae064e45a7814580c02066142932159509a485de041f827580b8884b2420522fb8aae42db917de098e42ac232bd09c00ba602bc8c47820022db9191c85a8028a852a52b7e064e450b82fbc131c8558420a82e980814883e29130b6e4300856c0330c235d16dc8c8e42ce0167426e4110f0327211d50c0206614a54a159509a48584299708d74647252692b3c158742d2816d10b38059d09b90193908ea86010330a2c18a54c235d191c859a02da216a0169e0475432724ddc17de158a43390359c0ab08aee02bb02419195e868d46738dbe834601b7825ee241a080088d7464725545242685a805a78443c08ea864e49bb82fbc2ab8040a4256852a02ad286b246b32359d0d688cde0338019c819ce06a9036881a300dbc069d29930b6e42ac22abd2a4c055e0657a10850ba20465029ea24190d5c86701a2f040044a3026390d38869d43390339c0d1806b40483210502ac4100111ae8c8e4a81a1454147c0a3f05130145826e40475431a019390b688bef0a8a01561155e855e055f054d1080408a6020801188120c88cf468b233786834100116dc8fff0205254742a4c0caf42e8817110a7a85e14356a17a919bc1b2a16dc86dd436f219c00ce406ae034e014f5174c263a16dc89970258813190b88869c42e8819c80dbc32be08008b6e46b32359d0d68867003390339c0d24068c036f01a74120c8caf44c72174809c053e611ae8c8e4a6b011d50b3a0a1602da22d3c0c9c8bef29f10827129f14e30483234591a2e868c4346a33780ce00672067381aa40da2069c06b3836f80a4c898e42ac232bd09f80ba7188f0b6e446702298114e05264354a33780d220d36036e02639195e85d2129f0b6e4647216a0295285b442ce019390c02066142692159513be0bbf0c6b059d093d22858119c241a11ae8515051f849e823ac100111ae867a044b2112908cc0866021a010980814866e466fa33780ce00d1e0687852ac23ac46611b5e866d033d010d4225416a00a2a247a0b50247a0800884f0215040a8a51051e825602898278417f00a2013260c782e5a10ac046a488a88968205212b44cf416d50b50522e191e8e2e438c241850dc406e4039081c980c8a86464637104085e7937883720e3e82db2439c2dac323928fc10cc05b7251f8233005b44360a19b40d6a06c528ef0b6e436c21b6519bc0670035b03638243c1596080088d7443f810f80814866c466fa19b40ce0067a06878515844bc100116dc867a467b233dd0cda0cde0338019b00d6006c5035901a580814855202e222198094c0aae42e60977821a047585b7a1915289e191a20e8184a2898235e15be184a189e0639172d065c0ca304754a24216740ccc16d211ae8475486a010d00b6892362331090e08b50c8f460fa17f00ca286360cc9071d471f21b880dc807240723108b8376a377d0dc40dce03908393c84e411b1191e8b2e0597858882362147909ac04da04db014c40a500a5702970506111ee047c0a0d01cf915be1250491202c7c74b4163825f03a5a2818501a0802853e0927a38591b8c06e9070f81c50156c8afe44178876856f82c7c163c0fee43f424fbc928411b1191e920849bd21404141c0736075383b7c0f6a07bc07bf03e1c1e4c892f09fa01ee50ada4fb6163e0b1e03e323dd9249e91fd212d06e51c8f08d7421a848d8233013ac09e404938261a044a490e816d10cf4867c42cd0167426e4066d033903dd908ea868e06ab02479116e09fa0293214200f3c93cf058f87c683148191908ba072143d4a1b880c744f0a16bc13c142c693c3839123718381427e89b2c381827b42db9191c844a433d233d90cda0cde034f01ac00d8a06b202a901559155e8b9f05f7817110c9c84ae05ff819802694235d16dc8c8e422084c340894921d033d233d90cda0cde034701a781abc06b506df834581a6c06ad035901b7027128b5e05a7816a026ee064e423aa241917de0caf44c72156115de05d125f908d74647216d10b3a059c09b9011d50c9c891e43008198509a485654583017809bcc49a497dc12b42a242f382e24235d191c8a16050b90d0862b8cb7828a8145886a41001191c8b5e0557a155917de0bee0327214f50b520402269d0400446ba323910fe043e092724d390cda067a0354047050852040a43372337d19bc067003600343c0b5484754330028582934100111ae8c8e433601a181afe040a423aa16a908520a160330047050a4c867c43390d56843f011002658123e4336819b00d0c0d2f0205211d50978042904a30285823828987467b2337869b41001191c8b5e05a7815840ac00abf098e01939215886d94336819c00cf40cdf090a11c1850b82fbc155e86b1435a219b419ce0d2f034e812f0263437180e5232de0ac88ac642ee0544820021b051b0e866d0339019b00cf8044a444b22198109c102a11ae8c8e4281028182934285c59f4251c2e24251829ec24bc25d012f4497712f685778caf856f91c282b812f2858f82c783f6c2dbd0aa08a9f453f11be838521c310dc406e503920391c84e415d0245012d6456b04b61249e870a470b2385d0dc40dc6037201c900e540729071f1290858f815b47e74235d08d88c8e4647a2c7c13f40f3743a503b380f8a0fae03fb01e081fec07fe056f8151410ac0a9f4385238591c2e86e206e301b900dda0724039501bd40e0407140394838f825200fce421a84705246c067a467b219f12330066d066f019c80d0c0d16069b01b400db80d56093c811d509120515023ea1499142e0508032723d3d0cb804580328a315c0b4205814274a15000a8212aa16de8c8f4943030790c08060605cb219450c540b3f196f0b6f4647a17e817ee0b964328a2d588de4251c93dc16a023ac168465bc19c0683c255c25cc21b816dc8c8e450b016740a4c8906428b0229c0c9c8bef0657a26390ba4311e128c102a142c0867098d0401423622dbd113c089f0228811d8163e0b1e0767a3add2448124f084b21c850e4486e206e301c542392854005cb218e0151e162a15be122c16df057023330400446ba21fc087c123e4336819b00d0c040a423aa10a40b3a11c142da219f10ce4361e080088d7433d01b04112e85b4421481674805410011b5e86d94336819c00cf40cdf02252225d087c48520aa08a9f42a0015185cb4100521ba0adf08d4a1c290e1886e2037281c901c8e422e0c001712080086864687a19b40ce0067a066f82259109c042908150b6e4647216d10b38064e43008145809a490250330a2ef831ac1e181d3e0adf24090c6e0cc90b1f03c822c780f1490dd084b246d9205c391e0d54149a0a8a15320cf48cf74336819c00d0c0d072229061242b4a471438ec235d191c8b36059b8478c08ea91c74343219780cda068206d3823590af031fe11ae8c8e448b816a408d4864e4851068282002235d0d828d8646c3a19b40ce00672033601a181a0e067c023522359122e04754453023f88bec14f057b41c500e2c432e11ae91b1191d06e20e230adf08d28151454fc10d409b0225e172e0a8f172d0434112f0c760603866482860caf820022db914dc2b9a0b2005504200a16408d4429fc40fc2cd8166e43420e148e17437101b900e480e3e233b055048638150440fc19b434141c291c2e86e2037201c901c7c40c2117e102a0dc8385e184c90350c2505450a9d0590029f0550864721998199c193a0cf4867c4336819c81b5e0d87088785b6823621479191e85ae02828141811dc0478024d0a66859310e282002225d112c8411020e040a833d01a0887e410290838112608008b6e44fd0136422aa11574336819b022cc8d074342219c00ce40cf7069702259112e897644bba10740824450e080088d745b72235908d49117448b833dd08ea8670045301a5812ec849c020f040a833d01a0888bc100116dc86864687a19b40ce0067a034101a5019be0896444ba235908d4897644bba1080082c049c081508d74647227e809b208d6423522259112e8480048b844b9169e04410327212f0195c0655059b01311094422be0884912b42d311248647216a908c48660025601499098412e6191c864e42d5232b8194e0b360230022bd09b804a209c50468446b227d8231427e809b243f22118341e11ae88d6423521200122e11d611ae8c8e42d402d3c08ea859e0c9d0c8e433303338148e05240327236bd1b6c866d0673819e80d040689046b243c423541b851b8e86e6437101b901b9c071d039301c688184235d112c88974245023f823ac17b417ac2e5a214015ea10fe086708eb0b4f21a90adf206106600a4d05b6487005b583732402c86ec235d112c90d7112f06e146e3a1b880dc807210393108b82468120423ac1c84322c235d191c859d02ce011d50c9c868946738db682ce064e8647a16b88384329c0cbc193a16de8a9f42a821524847c19b46bbc2a7d0aa08612461322f180bac2e5a0dc41c760bea307e0e3a8e3e437101b901c5c07240723106b859b82cd808ea85a90c9d08d7424a8125823ac32390d6a0daf02b122d3c32741668086a05b642ab240e4361419b46d7c19c836b435d919bc1b0a19bc35da0ce0361a16de9095191f06e20e49051e428e016b024a441f45b7c19190c8a8c6e031c019450c4a2e5a0a802e5a2108107a2117067019ef0b6f4647a19190c8a86260627840ec328c2dbd0e488726437101b900e420718032321915189e4132191e8e2e437101c84832441a8647c2b7c7c742dbd0c8c864546279043857f216010cb22d1e0a4c851508eb104a191f071d471f21b880dc807240723019190c8a8626209b0c8f471721c610dc406e4038e81c840e4c0c1f4323219150c4c4122191e871d471f21b880dc80e2e039203918821431b8328c18e05cb417e85cb41915208e06620ca30b6f4323219150c4a05e2172d0646481f81960328c2dbd0c8c864542ea818d85cb42cd832743378359419b433d4337867b418105cb42dbd191e85fa05fb901982cf05b68613240b430941b943864181016de8c8f45cb217e40c0c19460c0c0bf70ca30a26025604d284d7101785b7a17b817ae2e5a16de8c8f46132184917ec05fc05cb2301c328c28980958267a080088d747ff81f000fa407f120150400446ba3c381e2c402a1b9c1c6a08148475466fa19c0687c1479191e8669066b0651840fa1c691b9c1b9a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14925 19020 == neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14925 19020 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 45, 65, 72, 97, 136, 152, 168, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 68 ||| pos 76 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b68 b76 b84 b103 b107

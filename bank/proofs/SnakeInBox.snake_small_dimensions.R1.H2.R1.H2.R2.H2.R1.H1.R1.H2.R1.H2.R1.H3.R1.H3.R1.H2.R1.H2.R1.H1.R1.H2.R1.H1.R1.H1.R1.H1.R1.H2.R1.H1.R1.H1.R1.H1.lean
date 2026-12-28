import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987412517)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687883271) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128106595131529)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59928820162629)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 59929625468997) (leaf 100344237589254090412032012))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 114912724033677) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 64328209031205)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519461942)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))))) (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4342105) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4260199) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794243) (leaf 15033983072)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151b0fed4d4a610521f1510f087b6a525314c30a494c4a63c36165a9094c7ffc3a5609ab05b6852324c530c750a7a4e8a610260a0b0af58524c124a1625044c4d0a63a9217790ac887f442cb61e5b0f0d8546c3db61fdb1ee4820a2579314f104e44cf2616361d1a91e4cb0043e293dc98e76872a25b9316550a5a4d7262a9215a50ab2827242c520a5290e4c552415721cb905d4831424d9317031664853ac1166168b0ecc82ae259930813057185b8c167a14a3055c85a2c3d1608b30e598ae242bd631f095a4c204c3e660ab3045985acc29d62b890ef5897c2529308130521830dc2dc621f10a758992611661f329d24ca1243c7a0ae30a7587bac116615b30579873cc409128499bf88a824409320090bc44fe26292614a30f694de262b521de493c4c3204771308f104e44ae263cd614eb05c1878f415c52d8984098da24170639898f1e82c0c15c621898a49853ac5d1308b304f54da2610261e6b0ab5822cc2d6609eb05758b226292634898a5182b8a491309a90b5c4e22619021cf10f9882722411308130f9982acc116616b30f35853ac3bd60b831e84c2b8c11a614929a84c524c2b6617ea9c84c2644105129098ed287c0c170616b90f358d8261166168a9304c576429b13a098b818a826102617730479873cc116616b30ad9827ac2ad61eeb1af8480262a9217690eb4827226fe308130579827cc116615b30f35853ac2fd635f185c1897c615c616e314f8c528c63e31d930a49487c610021fa104b0832026de31f030a4949bc62a9235c104e485da42f12177304798d3c6116616b304f5855ac524130f18e4e87f7464e13f718b3e829f43bbd377184008568418c20c8095b8c53cc136615ca91b8c5e245d62156a96b8c3004393a155504aa85e0439ba1ca1055085ed4117a0879063c875e415b13271861e85d4a44e308b30f998320258e31c990a4c8729248e3080105598542c60e32a210640481c618e61e730459856cc13d60b6b14904aec6170633b19b4882baa476308c30b714f6c610020ab30479832042de20b8894d8c31d439e931b18e4e87ed413ba26909758c5acc11e536b18b5885a324d6317af04d1854fa556322b10f054cac679621cea9158c22cc2c953cb18e59874aa59630c130f4188282496316030ba94e2c62d6628b18a8587d626163155b118887c6c29da37318f23852724e630c011118873b46cc2149d058d8291c3c8e1d1b0e6d8546c3e361fdb0aad872a4176217810470877443e421e489118c30043a923c1105bc89f4411c20ae10bc08746c56a20b1b0aed820a24fa31d491f688c304113a1e4906238791c3c361f1b0f6d8556c105208690ee84fb4618021d491868820a43db609db0f0d8546c2cb608db062d877443c921f210ea84c3463a921e690534877443c92095b1da8c2c6c39b52b5186098586c3a361e1b058d8311c2e4e26e11b304a546393a14bd045e820ca7ca30c01044e8311c3c8e1e1b0f8d828ec2ab615690e9085f4268a30c130f6d82f6c3c36149b047d8311c114e1f150a4e8227429da23e099c8c752412d23de10f8a853b42df6149d0a4d8251a63231cb510c8c55ac2d6609ca9748c542c6d2316b30ab549a4618ea0af49d48c5ccc397d2a919520820a265231d4906098576c39f616470b938d9841052089d04b4820743e2a0b5304c949c46293a3b11991085aea56230b1b1988c73ec3e2923118ea48304c2cb6155b0f0d87c6c3db61d270f23820a41326081d044e498463eb23a118ee5856cc161532118a4e8b28439e93c118ea48304c7dc2149d044e853b47bc208290f6d82f6c3c36149b047d8229c3e2a23e18fe98264a7bc31d4906098207412d209930f8a8749c43c31e1b047d4fb8671c21d489770c2c6c2c8d36e19970875224dc3089d0a768ab86103a09929970c256c2bb6164705e8820a43cd2089c9c70c311c3c8e09470f0d87c6c29361edb0aad85bec10520bd10b3487c527ac31d4916008d2843a4e08a70f0d8526c2cb60bdb123082f426cc316470b938e9865802149c9530c7274168e1e270e6e8b18617c614bd0ff1491863cd208289c30c303417bd28618b9983004393a149d06238291c2c8e1e1b0a8d82c6c2a8e1c870f1387f8c17c614bd0e6e85a542b2a178c9f50c55243bca15a904c449a862a921e2904948294a6543080104908788411092ca199108541a69431715160082c7451431d271850c786c188d20a18b298240a7e4308130f998cc844f812721840982bcc6b823321845987df411fa21809690c727413ba17dd0ff14e4863b4a1cb89490ce504504131218b04884863cca15689f10c2004680215489b10c2004174236409d10c21d43ae92a218acc87d626443151b0523488862a360c7a9e10c20043ffe15d50f10877b43f5128218b818c08610261783042187df46f8316330a4949f0610261f330559822cc2d661e6b0ef58bb026b8308130579827cc116615b30f3585fac5d8339410a49858cc7583170304214ab063a921ce90574820a27983154919a08204a69830b69042887d4271831f690f0882342618308db0e6d8786c16361d270b238ed065802089c95a0c208c39b933418f898272246831549040985b24292535418b19857f418853941851987c0c108531418f248252412122e41863885e026c8316610640499061166172a9d20c72cc12d52a418f0d87b6a648317290a4e489063c360b1b0b0d8736c488317810484879225083172716008ee0240830c010e8d8736c2f021e090f244ee0612b615db0b2388e063fa217d10ea482274293a1e690454820a263031e1b0b0d486063cd617829f40c751414fa08d89b40c5894108a1de49d40c30043a361cdb0f24825243c123481843885e02490316790a5c4e20610261e7915808309429260bd90e6c89c063b4a1f030f5c4ac062ffa0925061c48c0610521e510bc04b4063cf20bd89a80c7524182615db041d873ec2e4e2c010f8a829942cca082904c987a442f620aed0e544b00660020c129a00c320413920ab31400c5acc3de530018a9982ccc1325) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a550f0d8586c16b60b3b0f3d8551c3a4e3d850bc08222439ba16710e4c8308c3a0a0a7b194c82c6c16f2083b0f2c872a42f0a0aed1d2ac298c13252a55860087524393a165b0bed821ec11f60a270a5387c5416f233150e6e8308c452a31950e82859c43a5217810ee88d6567a4a091a92cac5a2c13d627010a494c65618021c9d06098726417ba083d0bc08778c2ea63714914ac30043a921c9d060982bb42e521d050e4c82f742f021de31b8ac746c14c60b1b0b938264a662b0c0106098751c168e17470a8d82c6c2936175b0b9d825ec2e4e089b0444879642f0217850b388724414c63a850e544905618021d490e4e8db9473ca0819050c8d9942c9a3be596f28786c10f60c4719208c7925bcb0b5b0f3d82224130939e58e4e8cb9439b931e58600872743fd20a190b024db96168e37a5058d82de4508132e586008727418462d650f0d8586c7b0a17810b38872643a0a0c7b0b3d8546c3e3616270f4d87f8c3bba09c096b2c7524393a087b06238289c293a1fe30b9482f743a093665860087524393a1fe9040c82864121e09630ac2879ec2af61e1b058d821ec6cc217290b024de963a9215470ea382d1c3c36151b058d8596c18b6366104548b812534b1d490609820a43cd2081d0ee88264c29da1d909552c204c146637c09152c27ac3bd608b30b598782c48e20919046c4c29611660c1a9052c57d43ffa0b951fb44dc9611e20c809392ccc943a913b258a58873c41391332584148276c7a4b151b062d875426a4b14b10fc449496156a392595b887e22524b09b30a794c4962de20ab11f104f89619060bb89712c20a42aa217d09312cb7e42ab53a258ec887f42544b09910e7a4c896508215b51e12c2c6c180d2c2585bc8ca142fa124258f3085e8456920c809812c23ec15f616fb0f0d87c6c29361edb0aad8251c470123c58ea4857242aa217d10aad88c443e36278498e2c304c3db60bdb0f0d8526c11f60c47045387c54113a17251662c5fb4132534c58ea485eb4728a3c450f418236c39b60adb0b6d8c3043c360b1b0f8d8526c3a4e366105638549c448939458f4187b6c17b61e1b0a4d8311c298e0a27045382274293a22458ebe8a112788b09490f2485ec45509244584308558447d12845860987f8c2fc61e5317c2c774c132537858a94827224f0b0afb0b9287c52570b0aeb05714ce1612923b5114204f61618021d490b0d87b6c730b17810e48820a2630b0c01048d831ec2f0214c1046085812750b0aed04c94aa16141208289942c75242aa21fa5041482c943e2924858aa48204c3b8a2d010ec74821613aa1f3c9f82c5acc15152f058ea48304c10da0c6d0bcf831bc115e0b1d0fa28bb847501250585d6856b411bd29059d4082c6c14b63e0584ad8b8163aa21dd09b02c55243ed20b6904e44a81611b61e1b0f3d4881661821e489e02c204c3efa08fd05c1490162e3208d89c02c7ffc15c614eb0459858ac2e561dab0f0682fb43e992bf98476820a267f33191062148fe63d5a0b550ada4b7e63e361e469afcc73b4616125f98b9e8872273f308b314fcc782c3eb131f986008749c2e4e1e1b058d8596c3a361fd1197cc5a442f0122f9840085884104224809a7ccf1e42dce30f89c7cc527451f328a104c94c3e640120af304f9822cc2b661e6b0a7585fac15c616e304098c5e43efa29f092bcc528c29253979844e8a5e63fda082898bcc5c0c170521798ea48304c10ca0c6504148264c17b6149b0453489e63c361d269e3cc2e743b3a3bb9143c826744b7128798400855242fc21fe1060b85c0c57622cc89ddcc20042a9208130fbe896e42fc21fe11364496e610023a090bc487e244a721f31054e85c0c56920c810b1087884104222690a518f4e4417208b30b4589ce4157120b98409853ac2dc61d931bf449ce61026170b04f585364467317fd0a494f4e61706156b0b59891c24a73080104098a36440723039104c8caa429263f99198c859042a822c590b85853642e060c3905c18e904391530399f948b622407308131aec8214c2bb226090b85822cc3a9614eb0a92827e42dc535d98aa48204c41322f59045982bcc2e16168b060d8272429b217030ad2826a43b5217fd0f5c8524c167a1ed2946ccf16446b22099112c8bd661026174b0a75877942dc61da518f848d661002081304298d1641166176b0a7585b8c13f216dd0ee185c0c15622b4916648c96610420c80912cc22cc68b13c599a2c8b16611662b889a2cc552415e6168b04e485c0c2b4a24889fccc5b8c29d61ceb0575822cc396616b3057987fac119635c90ef24966629260bfd0b2a4a666102616e30a75873ac11661cb304f587fac14a61492994cc21ec18f61e1b0a8d87b6c3a4e14fb156088f226133175304c9482662a9209eb0bf5822cc2b66174b04f98e06266330813046185e4c29862a190ed8494663ffe0a730415828ac2ad60b7505c1822e42ea217f49d0ccc4a43fa12a198aa4825cc2ae608b30e5982bcc3e96381984e4856943bc9301984098314c2c4a088d0ed84dfa62ee6176b0fc4852c411621dc291f4c20047e420c8096f4c586c3a361e1b058d8311c2e4e3b4090f4cba2429253ee98b598542c11b136e984d98742c11b13ae985268c6a4290e2a4115604f3a62b660b6a9674c28343ebd34e98fff82cfa49d31fff0a7382834102d30e98afa877f47ed30ab510c88310a6ed30971041449da618a214b89db4c2c2410ca178499b4c22cc3cd523698a7587bac116615b30579873cc54d129698aa48204c138a1dc50e5c4b9a611660af31004499a66fe22a091534c80243f11326999d88310a44d30ae30f9e853ac11661faa9234c30046cc20b1b0e8d85e042d221fd10b2d8556c3c361f1b0e938791c74c13da9848d8546c2eb535a98f0d8546c2c0e150714d84c6a66cc20a4d058d82a1a5d531d1b0bc04daa611661e0a9354c22cc2ee53aa98b8185cf4397132a98ed287c0c17061e6b0eb5822cc13660af30a65880243bc93f29840985e4c124a16e30a6c853ac1166170a9194c72a43cb6) (ReplayFast.packedGroup 6 0xa190f02856143f863a5495e1c30a4443a09790be685eb43b5a09ad055688bf47b0636c3059b85d8417ed36c397018f30c65863b0305674cb0e2bea32829161c786c2fb53cc384008204c488615f504ef85b7c29de14e7044f877dc3aae09b70bd0879842a8a3d9d1f10832042ef21d690ad287ccc15661f8f045985acc3ffa174b0f35877ac554a087d1e21c7794170609251b784910e10021fff0edb85d842f421e610a738227c3bee1d570bfa832044c920c2a9ec1cf3f42bea167d0edb855142a7e32830b738ac0c5d0708010aa4830c41462290305c44ca0e18021c9d1f818206414321ff70bbb8bc3416f209911d0c4fc0e7b3a2f0385bc87b3a6e071ef704678ec0e16f23d9c9581c7bbc2a8a23038aa48a40c5e3a350385798940e116639038f058f80a520714f304d98742c7c071d990fac4b80e17ea1f5e9b01c9ff44d523ffc9d01c200410261fff0b7882a2419020c550a5a825345007148d054682e4c16d93ffd8bc487e2439e2312493fec552410260af304f58306c139220091552873c42b4a1789047985acc11961de504928524c2bda1f030ad187b4a45fb38fd1e7ec58f475a92cfd8bd08798410fa23e89c7eca5f466fa377d107ec5d842cee1d3713be4ddf62ec216b693becadf476fb1761044b4adf62cfa237c99bec5d84396d237d8bb082cdc174e3d9d05bc891143e6d297d8aa48867478fa2fbd0f648219c122e1de71ece82de45b7a16669e3ec20042a920c3105188225c2dae167d0aa28e47417112fbd94de82cdc2f6e1cb70b3b8f67416f21f3716dec59f4423a16cb1a788272a537b373d040087bdc16de3d9d0bbc82de43b1e08cf0b3e855146a3a16cb0ee5822cc2b661f3305858a88411b22f3d848c832026e7b283d05728802415e61ef3045985acc2d963a3d112e87ef4121e27211ece82de42b9d2e3d840987df411fa1f829d1ec2174151e1dbf1ece82de4105e167d1238831541569283d840085524102630dd042e8590c3c860a8f0a89876fc2cfe3d9d05bc820bc2cfa154510ae891c42d661ef30ff985eac139215a50e7885e242ee608b30f9985cac763a0c811e1085d3261bb08010aa48b974121e1d9f055f8f67416f215cf0b3e855147e42272104e488574190208f11fce4857615620c5512924b9762a923c5d04e482bcc116616cb112ec7ef442393c5d8e788817258bb08130fbe823f42cfa154511b885e0a40bb1fbd1fcec55142f1214f304d98742c2b961f590b9e872d27b3b1f15047d82bec3c361f1b1ec28556c3fa1219d8400855242bd21de90fd38725c15ee1d370f07859f42a8a17590f058742c116609b30579853cc5e3b09c91004873c42f113b1d8aa482bcc2e5609c904d485ea41699351d908e82fba4a3b0c5506404e47629e609b30ae58847613aa1cb49f0ec5e4413912e1d8639879cc116615b304f582dac6819221d9c8687a7c6fd92c1d85ca88294156a2aa5140ecba242d95301d845982bca403b09630b0e4ffb613262fed8576889326fdb1d490e4e8304c789a226d0e76822a415da08ed0b948247442da3d4d120682c6c2e4e09a704c9820cc41da0949046d85b6c3c36149b0aa38549c39ba30ed94a885f8a41db1c9d19b6873742a8e1e1b0a638289c5359336d8e4e8a5443d7a17e305138786c2e0e16871d868d75242db0c010e4e8206414322b7518f2872247e1a087a9136c3004393a0c131f5687fa410320a190bae8add43912230d058d85c9c5e1a1e1b043d8531c144e1e050fe18264c14c629ad8bf187a0c141a1d7c9f56c3004795a0a270b138786c2a36161b0fed8a4b2795b0c010e4e8304c7c9a1fc305118f5342fc621cd058d820ec2c8e17270b8e8264c2fda302d0e6e85d1c2936089b1496cc7342f01312d8400857a417d21d370abb85fdc2a8a1ffd05ac87f6412161cb30e454d0b63eb2149317448782a505b336905794c0b618021c9d055e8c7342f02161b048d8786c2a3608db0bad825ec2b0a1785060282524111131cd8b3888d32439b0c010e4e8304c3a361f5b0abd87c1c130e0b471d4085e04121a1cdd0b3882af4397a1785044487b342fda09930e938786c2fb6234d8e48872a27a9b1c9d06098298c3cc609930e6e85c9c16360b469f26ca98417c60b1b05318258c108e16471126c58742e393c4d8e4e8297412ba0c231fc682f8c14c6300d16c64fe3618020a270b138786c2a36161b063d85e042ce23c0c96c6c3004393a0c130ff18b48417ba2c8d0bc0859c43a0a087b053d8786c16361d2705538c262591b0c130b0d8746c3c360b1b0a5385c9c61313f0d8f0d8bc363cf62de504b185612761b08ed048e8cc36121a1ecc9186c7d6c2af609850ac28258c1111390d860087524393a2af5040c828646cca2b750b268722477c9320d9e128d982441b17811e06c72643a092c0d847885e22681b2aa5062149036393a0b471dda87372601b1c9d060982bb413261d270b938786c1636087b051382d1c39ba0c23114a497d6163617269cfac304c6cc2149d058d8311c54c21e1b0fe18ebd63a4e0992957ac30043d3e36e519728e7943cc630f5123a8e5d46cc130f58bd882524670a08db05bc8786c7b0a290495bac2cdc2f62094918f28b5d6444214da9abac5eb43b5a09b69cbac2c6c3a3617810b3887244395217db0fed8786c2a36085b0f6d8796c29f622b49a3ac786c3df524758ea4873b411520aed047685ca4596a3bb5058d89ad2776b0c010e4e8746c2d36157b0afd8789c54c217810bf182af43cfa15850e6a82014138126b5852d8256c2bb61cfb115ac7744584a1d50965ac30043b5a0aad0f0e8d7543c361c9b0b2d87bec144e1dd10fe88735416f2353504e08d6542f0135358e4e8304c586a0993059385c9c2a360b1b0bad825ec406a0889040285e14157a1de2961acdf543bc60805101a82c6c14b61d50901ac7d6c2af608890ec24df56393a0abd14a88269c16361f5b0abd822242f0935d58e4e8304c16b61e7b0e9385a9c1112178504c9826f410653ad5860087274182624150ed682ab417ee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x999199d822147e760af10e5b85eb44e613f3b84008320429661cb3043987a2c4ed1333b8b2588cee11661e0b169dc21f43eb1353b853a8c3cc6e661e6d1c858a62c5736320b0aa28dc6c60b60b790bbc88f6c70d6246b1a3587d3c16ee0997043e8e52a40771f330559822cc2d6617730f798812257b71f591b548d16a47b7080104098d36c10ba0c5d0b218250c186e096f0b5282664290a164b0f25822cc396617730a5985bcc5a1534db9c6d821f45a5538db9e2d859bc29ee15af0ac787ff410fa247116ad85acc16ca1ef30ef98e9aa5ab708010aa488a947dd6247114818aa94190216b30f798232c40121de50bc48789477113c5b94358767450b5345b8ac58592c3ef20884942dc21f45f15305b842b82bdc16de1eaf14cd8dc0a4f372769117c822125737269b0eb38215c15ee0b6f0f578dc0c188a299b84cc821f448e216b304c585c0c52d1269b98f58b26c16f223eb0f9b48a6e10523c9b8bf68ea1259371739118d89c6c188a371b178d8ec6c78160896978dcf02c2ced371b843e8a8aa4e3723eb0a5b4ec6e50d616a504cc8f46a463723eb0b5b4f46e10022e1b043e87d643c1608b30f998562c2c96280a970dc21f44c35361b8459852aa4c3708010fff87d643c161d0b0585822cc136615b30f998562c2c960aab0ee5832043ef208ad1950857d4172a08b491f5cd08c11b61cdb0f0d82c6c10b63d851f024c7ae3912152d1b354fbae10261f330559822cc2d66174b0f3587bcc3bd6200915528f10a49d716890e424e3ae10020c810f99852cc15661eb30459872cc2d6609b30ba58792c3de61deb0bc588024554a1f790ef2822143c4a14f11f104d9ae2a8a087d10d54e9ae2a9215650ad282724296217110a944d1ae16f2082e9235c2de42f9d386b85bc8733a50d708010aa4857a43bd20be90bf4854043ab20b790f0582ddc116616a50fd985a2c2c9614b91e9589da2435708010aa48a8ac5a563a2b0af4877a417d217e90a7b8236416f217790f0582ddc2aee312d045985a942e220af30b458592c297209c91e95c26a411092d2b840085524146216310bcb82de4132e09990b5287d64556208849d15c76745f952a2b8400855242fc21fe104b382de42cce09990b5287d64490236090f054bf2e10260b790bbc8a72c2c86094304b7820bc133216a50fac8e72e5562148494e5cfb2c2cde2f8b0be74fb2e2a9208131ca587d3c2b1e2471115287ff42d662aa50f798232c2f96156b040d82e0c188620090f818524c10ea09250529877943e1a15a5128c85c441391394b97c58263c3ffa1799040087d643c16150b045985acc3e66158b0b25827ac2ad60c810fbc8aa9417060af10f1e82a125f17080104cc85a9477171f590f05822cc3e66158b0b25832043ef20af104424a62e102626f30507857bc39ae1dbf04cf8279c137e1faf1a118311416f2177905db8273c149e16a50ffe821f4454a2471155285acc3de608cb0ab58802478852d0b900485e2415e20c809c85c75242ae20a2304768741410521c990aed82c6c54c12a0b95488236a64172c0b0e5b8f02e4de634229605c9bcc68461d37043e8ffca50171f790640877c411093ff393798d08c18ee16b70b3b82e9c112e14b705bc85de4188a1f370b9b88a9448e21ffd155285acc2ad631789379c752411b61cdb0f0d82c6c10b61edb04ad820a4115239229479c5de42e6d30f38be685eb43b5a09ad05568a5cc6aea1cb7063b859dc176e15f50bbc85cdc2cfa2c1c94b9c21f47ce531738b7882bc410dd3e738aa2899cc716614ee9339ca1cc70e61f0f0e47877dc141e17790afa8b0742aed387391598eeca50e7085f0b2f8267c113e17790afa8b0742f1d3bb38aa48facc11be1dbf04f3826fc157e15f505bc8dc4c139e0b4911814face59660c17048b8539c2ef215f5160e8299a45671d570afa8f1f2596738b305bc85de4516538b38afa8b14a516709df0b6f8537c3f1e311305674dcce3a9236610a4e82c6c188e0a470bdd8786c2a361cf90f6d87f6c630a08290b38872a25c670c010ea48af0c10521edb04ed8576c17b61e1b0a8d82c6c2936165b046d821ec11f61587062387d1c144e0c5b0bad85cec12f61f870e8d82d1c114e1f15053c8e08c2f021f811a118a48c5426149d0be6826b4155a1f5f1a89859f446a61cb7063b859dc176e0b790bbc85cdc464615b70afa8b07246a71545040782de43d9e093f0b7387bbc2d3e2e8312388a00440122e83040089a4c3f1214b11ffe854fa58a708010aa48e3f4169217490fa4823242ed2239312c9857a4141e08d90a588eb8a472708010a4a8267c73260ab492c9c2de4532539938a588e492532708011649876fc105e14b10fc489a4e2ee614f30459826cc3e661d0b18384b24e662637130a5887e2429e609b30ae58a40c44ba15ce9b89c2afc139e23e90b7889bc266270c7f0be78b1742de223e89a89cb48c66fa377d0afa883f26227087d1089c91c42d661ef310048a40c6a4a36029509cb38c18260a7518f18724c3f86155305bc8804c65c6089c9009c7274155a088919f18778c2f0a0abd0f2c4cf8e18021c9d0f318278c39ba1c990e8285b04147931e386098264c3dda0a630511826b417c53ae38fc48a4943a1532e3900e82f8a45c7162d0a9682afa59c72d231e918204c1826167d19d18227413da284518318264c2b261fc30a7682f8c187e0a3f0e4f85fdc2b6e0aef0bab82b9c1146154505bc85de42d9e084f1152891c42e062aa50a4985acc3b4a0a1b0f694c18e393a0a630bf682f8c11120c230bc282af439b933a38be6826b4155a081305bc85de4464616cf061f828fc3fbe17df0e4f85fdc2b6e0aef0bab82b9c109e1eed0aa28564c454a247115528524c2d661da50f798232c40121de50f128d80a4647169117024f48e4446175e9691ca88c2ebe16911c91c2de45c0929238e4e876b4293a089d14228d88e3cfa097d0e6e4e88e18461cdc9511c5d842b6e222385bc85a44584727250ee84d08e2f5a087104a44e08e18021c9d060987fa41032) (ReplayFast.packedGroup 6 0x166f0f57856bc3b5e0c8105bc85de43b5a1f33055987d3c2b1e21af045985acc6c8e1e6b0ef582ebc554a087d14b7c7ff462f1316f8ece8f9ba42df2bc904424f9be10020c810f99852cc15661eb30459872cc2d6609b30a45830ac3cd608730f458792c3de61f0b0ef585e2c475e31ae95d7c5a94133238ea91d7c5524102609c50ee282b246e06099913b44c6be3ef220ae90d7c30043a9217810b0d8746c2e361e1b058d87c6c1276087b0aed87eec10521cf90bbc8fdda415f262f12358bbec39b2087d1b17855942eca09a50f528b4be2a9208130fff8524c139217fd0621820e42e2217f49b17c5e6471d5262f840985a94133208850a788fcec29fa38eb0a6c490be1002085d048b830dc12de346b064085a94133214b31c0b8cf3e39661e4a91e7c3004669e2acf10e78c73c719e167694e7c2184190131cf91678b33a439f0c010e9b82de42f5a20e711f585e02559f0c011c6782e9a459f0c011c678225a599f0c011067872dc719f17ad10738843c2f0120cf9ba7856bc188a3f8e9ba7ced3c188a278e9da7c52dc621e3ee699a7c30043a921c9d060987fa414320b370bd68add410521edb04ed82f6c3c36151b0a4d8236c10f60c470bad8229c3c921e05044e852243f862cc49fc7c9e3c75ce0b79118d49e3e18021d49148785e047cce2ce70b0d8246c3a36171b0b9c85a9413321e1b0a8d82c6c3e36165b049d821ec144e0c5b0aed87eec10521cf91a878586416b21e0b04598562c2c962df70fbc85584290a357504518b79a6a1f1d490b02874a45c09290f8fc08b83a621f17ad1087cd08c4de637329707c2de4741e23eb173d4e83e1002099915fb85eb4155a357513be85edc2cfa08610e9a83204296617030e5985e8c10d61f3c95fbc75246c8e29f7147b820a25bef08010f998d16c17820c8094fbc7b6c2bb60bdb0f0d82c6c293608db06238289c168e08a71a118a48c136e15b70afa89df251ef36e50b1e8e79241ef25a71dbb4fdde3a923661197285ca443cd3b7791bb85514188a3ee691bbc30043a92371b14cb8e6dc2f2e1eaf0e7b85e0416f2161b0e8d85c6c11361f4f0f0d82c6c3e36149b049d821ec188e0a270aed85c9c3f7617471491820a439f231570ed7830a42f9a0aad0b3e88c0c10dd39b78aa48a1ac64ae3537054b857dc111e0a8f05bc85de42eee1d770b52826644df609190eac8782c2a1608b30b5982bcc13d6345b046588024554a14f10ef287894139135378600875242f02161b0e8d85c6c11361e1b058d87c6c2936093b043d8311c144e15db0b9387eec2e8e29230414873e46b8e0c2916eb8d1ac13be16a504cc859f47baf21471c0b4b75e62ae17cd043e8fb5c70d616a504cc88d5a7daf080116e385e643eb223570f058242c3a16156505b285a9411661cb304d9891ac5df6170b0e45853cc12321cd905ec859043f1123578aa487d6457b61e0b0a78822cc52af0af304e44c55e3a921c9d1bd38d9842e52160505ee85de4153132578600855243a9208130609827142b8a1ef71b8185e0413321d1b199d82c6c110a15db0b9387bc410520bef05568b7a47936366094cbc552410263e6716958b39c7dce286b0b52826643eb21e0b045987ecc15e6168b0ac58592c702e27170ae2877141592279a938bc752457b61f71128b82cdc2f5a1e4915ba8a82a4a2f0c010ea485e042c361d1b0b8d8786c16361f1b049d821ec144e15db0fdd820a439f20c29100b4e05e1026164304a185212402f15490fbc8af6c290a08a316f385eb4155a17b70af8827225bcf1d491b3082f8c2e520c230bbc8879e153216049f73c300439ee22e70a5b49b9e50d62d669d73c30042bee16b71173c5e042f5a20e69673c30045cf617ad107385e0416f217769073c75242c361d1b0f0d82c6c11b615db1b30825247acf172904144b59e102616a504cc8d69c3eb2164304a18e72a7ccf0c010ea482ef42cfa35751bd385e0456ea08290f6d82f6c3c36149b06238289c114e149d1422822726f4f161b0e8d8b7a43c360b1b051385c9c508a36609ad3c89ec100125a78600855243a9216810fc08f91c10f60c7b053d8786c2a360b1b0f6d8551c3a4e14db05238589c107608291a118a48c18521671111382e9c2cee14b7173d872dc2d6e1d37044b826dc188a16a504cc8d9ec2cfa2bdb0afa88fa44e4209f104e44889e2a8a371b1ae38c16c738e2dc704b7876bc16f217791ec287d3c39521e6d0e76823b4175e22c70fd74b71e50d63cc69ae3cb4ac2cfa1d569ce3c597c70d6089f0bbc8f61439521e6d0e76823b4393e099f1163c54b469b53cc799a3891ac68d62efb0bcc89bec2aca0b6504d287a9416f20acf0b3e8d01c3eb13347840985a94133226fb0b218250c13be14850b3e8851e73f2164a9f23cd4ec6b7626469b23c5a44760d264794238dc6c408e1757169582de42d22167d1d83876b43aad28478aa2831145ef5204797c38a1ac29ed2f8793438597c2b5e1c9f1c3582de42d4a09990b488ec1c2f5a1dad055685adc113e1d9f0b3e87bc457b526879c7d8841c2cde096f05d782de42ef216910fa78563c560e3b070be6826b4155a1faf1089821ba760f3dbb1b994ac1e3a920bbd0b3e876bc3b5a15551b9987ed439da2a910ffd4841e55f6246b1a358bbec2f3226fb0ab282d94134a1ea5169d8d01e1002154904098782c12161d0b0459872cc13661f33057985c2c13d61c8b0a798320413921cd90a4982bc42ffa09890514820e25df70b790bbc8263a4df70801043e8ee2a55f716a504cc8a16c1026164304a18ccec290938fb99bd8bdec56f6167713bd828fa5ef714b705d789dee2f5a169113984adee2d4a367a99bdc75245cf617ad1a118dccc11b61e1b0f6d820a439da0b790b674b9ee16f21f369b3dc20042e7209991bdd859f444f724710fac8af6c2d661e0b04c5822cc3e660c8104108beee2e061eb89bddcd5d46e6626f31a11856dc2d223dbb8e768c2c4584535bb8aa48204c138a15c50ee28759c10ae0af705b782b243d5e0aef1b8185a44188a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb590f058542c3a1608b30b59826cc13d6156b0b7585b8c15c6476192bc8204c3b261e3d05c152d86295a1cad046f54d8618261d270b539fa82fac35c010ff68b7a2dac33b8119e49ce82eac3155b118887c6c3eda3730bcb0c556ce7415961857685d4ad2c30c130e7d85c9c91421f14b0b0c5eec2af614f90ac25798613261e650f8a53986552208fabb30c204c15e609f30459856cc3cd614eb0bf58f42410855261b8508204ac4c31fb90edc826f419055c618aa48dfa42f1215a904e455186155209c8b230c752468a2082905328ce4498814861bfd083002e0c308130b45827acdb81406184f58524aff4317d10fe88254465f14fa184f58cda4108557a1b1e0827aacf4315490a7588da4116608b114ab52e862a160b58b9d0c30042fa2448104a885e02fb430a650aa887c54888217d0bad0c2b0c2d627020b2d0c204c15e609f30459856cc29d617eb0b7182b8c11865ea0bf50c20cc13255ea18e518524add431cb30fb953a86102621ff05ac8782c121608b30e5985a2c13d61c8b26e08524c124a273ebe50c304c11b61cdb0f0d82c6c14761d270e7d855a43e2a081d2450c2294132570a18f35853ac18861d930b715fc862e4e5f219d428d982de431d490b0d8746c3c360b1b047d8d984b64314a90f8a5ac8610261e0b0a858742c116616b304d9827ac2ad616eb042195486188616e305718234c63e159218fed872a2d2431d490609852a4294a6121966285c7282430b1b0aed5f88618021f150e9282b643f7208a105dc598862e6217b10fbb8251490416a2186008304c2d5a5c010bc082ec412927881046d8c30415da1e1b0bf68ebd288431d4904ad8576c5c4968218aa8820a290430ac33810c5b8c2ff260218e75900863966084abfe0c300439421f21043c53f0618021d490be887f4412a215511cc256f06180217d10fe887c8411821780b1e0c22cc3f1543c184a28530c2c4a1df8b6e0c524c9b831f031c905d7062b221fd0aae0c556c5bf2149ca2e0c30043c92094906048d202938309690ea48304c18d21e650f248236c39b61e1b058d8749c2c8e46c184c987db42e395ac18ab5963042d661ca315c254b0610021e6b0ab582dac116616b30ad987ccc15e609cb0f399bd02f1830bdd0e6e5630610261e6b0ab5822cc2d6609eb057588ec429255f419b0287d42de830c811b108d814396a0a210fa851d0629d634f1057556d062c8a09a3057152d0618ea16f4b9a0cb484a6831f23153058d0618021d493f2082aec2d761e1b0a8d877ec29b608070523822743fda0a69052485b042b6a4141bb40858d2fc830c012ec085b648d02578139c08786c2a8e7f81049c878e439827040b920c752465220b1b0e6d8792414d20c692620c22743e2a544184a38526c2df54441857d87c6c2ab55841863487c52d0831d450f2285abae0831c9d0fda9da0413ba1cdcbfc0c3004393a14990f609da0439b957818ea48301c140e0b1b0f8d8591c15b64380b9c0c752411b60c4721c0c292414d2089caec0c30043a920c13045d872ec3c361f1b046d8311c3e4e089d0a4e829a4103a0a4904c982b0411821553059c5da06393a15b50e5e87ed28d036f0106005ea062dd616e2ad40c237c105a14dea540c7c0c2d7172818ea48586c3a361e1b058d8236c188e15db04a48f59c29396481841e8780a89030a910fe85e20612923b511b305a20618020bad04a487924113a16c10a4482b342b696f01846082b043c71770186008752418261e83230085e0415221fd10b2d8796c3c36151b0f6d822eca20216bb0b63820a42db21c930f1c874e4176214991a148780aa2031d49060987b6c3a4e3d8504148264c3fa20bb1057688ca28c031d490b0d8746c3c360b1b0b2d8576c3fa21e9104145f006e0020812ae00c752418261d1b16f482c6c2fda15db0b938d984750a0828a400c9094100170018fac8782c2a161d0b12ff822cc2d6609b30ed2827ac2ad616eb0a4985b8c3b26317892ffc782c1166233e94ffc20042ac229ce90ffc5de42aed3eff8bbc8593a5dff0ae30a75822cc2b16164b0fbc8521245ff177905334f3fe18021d49107385e0410e2373304a48236c29b61e1b0a8d87b6c17760c7b05e3820a439f20905047682bb42c0a1c990e914c5fe100215490518858c46cff333b0442499fe2a9208130f6285c7c3c661de49e3fc20043b420a610640491fe3ec62e3305a88c0fa60ff1cf90b02481fe11b61cdb0b6d8786c1636149b0aa38749c2c8e152714914b6fe100215490f9982bcc537f3e1d06404c6fe3ffa083890dfc21f41086153d0fac4dafe3ff60c0705038786c16361f1b0aa38749c2c8e092714914e2fe29e21ea504424c2fe2cfa08b4905fc2bcc11661e0b043e823624e7f17fd0bec4ecfe2ca20a290ba84ccfe4676233f8b8585a2c29b217030e5c494fe3bd62aa49c9fcaa943bc9293f8aa482ecc18e6174b0ba8877943c5214909d1fc5e644df52a3f8b2885d42647f08fd0bc1488fe393a089b1bd38526c12fa1e7d0ba387372607f1d4914ef87c54653208fb057d8786c3e361edb0aad820a47b3a35df8ea48c7943a521fd094efc29e441ee23cf0aa2879842ec217a117af827a410ce0a970e7b87bdc2bee088f054782de42ef2177715d7875da5ebf0801154f857a43bd20be90bf487e9c392e0af70f878723c29ee1df705bc85de43b5a0b770abb886bc2d4a36470bfb87ff45f3e08b30a458ae7c2bd61cb3043987a2c3c963b9e97cfc7ecc2d16164b1dcfcea7c4ed12b9f8aa48204c3fb217d90b888249429261f030e5c87a2c13161cb30b5985bcc1296216e9d4fc53c411092a9f840085524485e341f197782f842fc21fe10f648305c12ce087d0a7382de42ef21dad0b338299c435e16a504cc852e46c8e168b0f4582b9c11661cb30ffe8782c291615eb041c82d64554a151914848e8a2683f08010aa4828c42c6216c905eb85e5c3aae0b790bbc876b4132e169710d785a9413323647044285d5c2c961e4b0ffe822cc39661e6b0af5821f4554a31789977c200462de) (ReplayFast.packedGroup 6 0x1f150f9288c443fa273a1051c8206412ba6a8934e4c7c8c17c549c98ebb87e3c88622922b0e4dfb24189d41c9a084820a2fd9344c904529db24b5920bf6bb64d10c4e742149d0b2d8a904dba15ac98600872743d06168104ae85d742e46157d0fda85b5429da24b10a4e8c884394d44c98e4e8304c3d0609933ec4859943e2a1f25118885f443fa273a12240825442b22095d0bae82fdc2daa157d0b1a876d2e6930c010e4e87a0cce121fe9040c83064143215f7044782a3c2b02095d0bae82fdc3aee160f0f568a10416361cdb0abd85fec180e1cc706138789c12f258490f47855f43c660a7d0fda85ed4c012163519c2879243b1a0acd1a508c094a3124f893ec456126182617331812946249f1209933ec485994d51215853b4453e263a9208a50fb69f684293a7b8986238291c3c36151b0f6d85aec10521e910f1c5f6263a920c1304c9859942fda1f15044e87c94188e23110f0d85f443db66820a8c4c749c114e1e1b0a4d8596c188e0bdb11c05da262c6a32250f2a9722417c617633544c304c2cca15d30ee982ee4113a30a104dd572263a921e830be185634293a0c4705238791c3c36151b0f8d87b6c2d7616c70aad8780c2fa21fd1049c855443e520828b384d502458027609298456c263d5a1dad0bdf52c26136e1ead05db54c263a920c1314208c0948c120b1b04c98746c2cca44310f8a85274113a14a9040e88c44105273a12084c7b6c394a1e1b0ebd5b8262f7a4e098b5182b8aec131f5f0f56824facc134c090a6f5182650820b1b0e8d910c4293a6dd10fb687b6c149e1e1b0b2d9b582d8137091044b5302696c21ead055f550263a4e172704538786c1636149b0b2d8746c17b64fc0b004c204c95a275b105098564c2c4a14c30b71853ac39d60aeb0f75822cc396616b30ad987ccc15e6170b0bd98722c10960acb0e9587fac11960a2b0ab5873ccd2a252f1040987ffc3b6e1ecf0b7388024ae621cd92478887c42fea35410621827f43f26163d3fb854bc61002154905fe8a6642ada1db70b7388024ae6209c93a2887624396217a10640523c62ffa08390bec87c644d420890bfb8c8024ae621de50552931c4aae2717116008749c2e4e08a70f0d82c6c2936165b0e8d82f6c3fa27bd127e0856443aed55718600872742d2a1e950a4f8567c3d5a3224b8b8c72743d066a7123689e1c41636095d05fb8583c180e1cc70abe879543d5a1fb4b538c7fdc2ebe084f0bef87ab4604a6d610f8a87c94eac14c71840085ac43ff2168d062082952f0e31c9d236882c6c3a360b472430873742cb61e5b0aad8786c2a361f1b0b0382dec2a0e0afb063a87c54db6216f5057a85db43b2a09551b588237adb63159104c887292eb6353d10f67940c458021d4904098304c3ffe1db7046b8303c3d3e16e73598822cc3e660af304f59e54440121493057587bac3ea616b30ad98264c2ad61cf32b98887c4d5a2084305c185fd43ffa0c4f04529f6848c0273a10b2d8556c3c361f1b0f6d8791c10520c293ce855cc6100223690bc499e8439623724b598c304c3ffe17730ba5831ac3cd614eb0b7182b8c3e860ac30e61824fcd5a2084305c1827f4b86209930fb6918c42fea080306128ad246fe221f11004971843bc946318afa87ff43ebe0c4f0f5682294dac217530f2d9f0c62a361ca6ae18c5a8c2a7e14ad0bf69f584113a443186238791c3c361f1b0f6d8556c9f8150318e9385c9c114e1e1b058d8526c2cb61d1b05ed8303c3d3e4fc0bde8c7fdc153e4fc0b5e8c79542eda14f4b9e8c311c293953d18615828ac116616b305759e542dba31d49060982bb416a67da1041451746294a5960bce8c552410260c130579827ac183609c90a4982e943ea614a30f698264c13da0aed0f8e51b4612b6442104c887f42d5a33989040952b46b1a25cd12168876dac5a31d19064050b4611ae7cd1a4008d3e2b9a308010aa485f843fc26b510459853ac2e062cc8ac68c5894298616e30a75873ac15d608b30e5985acc15e6158b04258232cd2a216e73ea8876dab6a3096d05295ad461026168b04f58524c3e061da50b5c5f5462a9220090ef285a942b4a08f904e4822c417f179518409827ac591169518400855241862163105fc585462dc6602105fc5f9462e5255c10fe85b94615d616b304058232cd4a166518aa38786c298d7a5184a282b8ab4a3259504095a9462a9208130fff8271411920ac90a74899fab8a3154904098571411f174518aa485aa46f1164518e798a8242b661e3d0f7582b8a90a31fff04ba82db2a0a34ae10b4f99e4280a33ae3046c5fe4690c21e5b18588546c39da09912c9059e46f62216e30a75873ac15d616eb0f75822cc396616b304d9856cc15e6168b0ac5827ac1836084b0465855ac3a161cf330c8825e478096191840085524102617993f889c24411f20979350885f843fc2086704739b0443bf275a121e08559413ce14931f4085d84134214e7050687ab4950216670a9e82cf4e021709184008552418620a310ec45fc4629ca571122f085e5c2e8a1d96ab88c23e440121df936085ec461002154904bc9f84418620a310b1882f5cea221d970ba285e642f2d751184098530c93c215f90a72876242ee61cf30459856cc13d61eeb16445f8461002179923088f014e7c2156b0be08fba28c23741136089a842b42367e104005a84610020b3d15a487e6415c60c810b75879846dd16c1184b385d143ccd741184008530cddc23e810be087984569216e706405c0463bca1ed30612827b414ce5ae1044e5bf8685c20812a7f0c2274293a1fed114d59f8629d616eb0459826cc3e661d0b2af05cf8610020c171e02879ac2ad608b30b5987ccc2a1655e18640879847d0145e1840085524186216310afc5278610261f8b0425822cc396609eb0e758b222ddc308130f058742c116609b304f585bac59115ae193129b582d5c31ea3057152b86b1c2097905ac8ba44780942e18ac582e2c116616b30a75877ac591154e184148227489c330a10f6d5e38612f20b58ac70c204c12f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1645061c8536495f14e0584fe9c812ec0b08b30b65998163cd64605aabc8210af40b08b30b59879ac3bd669f8b902c204c153a57f904c182c0c3c7a093d0e5a85b2c2b9608b304d9827ac2dd614930ec985ff417fa08e305a7878fc3bfe0c0d0bb685644a3f157f984099d7e4396a1d3d0e5f878cc1086096b0ab5872cc2d661f6b05758238cf4a250f8bafcc5b2c139608b30b59827ac2ad669f995528210a93f360f92b7c872faa3f31fd10b2d8796c3c36151b0b038541c968176f9b36c879aaadf31e33337ccad2453fd46f99b449d762f5f366d90a7556be677023b510f2452be62a9208130fff82a7413aa1d3d1d5487fc411c60a510ee182e4c142615290ef6903e2d1f31f35140e8524ae1f331f10471543e63b261dc2b07cc7514397d40f98fd482722fef30c010e4e8252411b614db0e6d8786c2a360b1b0b0d8551c15360b7b0e7d85e0439ba1f15163882702daf315450ea2825daeaf30b030a49555e6127a1cb4b2bcc2004156a1cb504a082344127a1e731e748210ac2f31d490e4e87a0c103a1e6934b082b64c4c156798f9f8264accf31c9d06098550c1686084cb53cc3004393a1e830bc08737429f20b7d3a3c825942cb20b84ba3cc29643d4215b90ede511e618021c9d042687e34187a7fb90e54873042eea0ad4bfdcc304c12a60b25059153ee616060842bbdcc7524cb7208290f6d82f6c3c36149b06238229c293a089d3f1c8304afb731d030421576e6393a71b90609536e63a920a2730dc8aa42cb730c010e8d8736c3c92094906048b902e37315430ea182f8ac3731d490f138549c1636149b0b2385b6c113a0a690f2451ae618021d490e4e8304c65220b1b0ead8736c3e7617c70f139cd043c9209490604829a4141208690bb88227415820c4705238786c2a3608bb04dd8749c2d7609930a9c85b6496727b3985f185f8c2bba1f22a59cc304c10c615d304ac821e2867344390a495f4e6b0821e48ae9ccc90412916d398ea4874a4115209490a4e8bb8439b57939a09c872fab2730c010be8912042f0217710f908292282730ac50edb5f8e63eda0b8d04c98774c17c57639ade087922ac7308690414598e63a921d293f285e8e62a9208130f9a85b2c11660af30b95827ac139214930af882e8c3e9974398bd6872faa8731e1b0b2d96f0288730bfd06215e0e63a9233850f2482ca4b782503986098556c46221f1b05a98dcc2dfb309eb0ef5822cc2d6616cb05599ef6653fe211cadecc586c3db62300a5ecc29c42b5a3384a9ecc57d417bd63d9aaec828fc187e61d92c6085ff4ebb36ad10421557663ffa79d90b9f98762f3b3081305218590c17fe1ce30f198c9a2c3b31e332c608310afdb308010aa4830e42fb20be10e6c55b662a8a1db6b36cc992453fd46d986238c60488615ad98a8d8246ad5b30c010e4e8304c5082302528c482c6c3a361cdb0bdd829ec2af615fb0bfd8301c3e0e0a8705a38731c2f8e0c270f139c7a48cb21ed936ac8724ced9208a50ff4830642d02095d0bae82fdc3e2a4f890fd293f24eb325228b6acc3004393a0c1304c9859943e2a1d250f929cf24462217d10fe89ce8412a21639051c820641432095d0bae9612417ed4659860087524393a0c1324e4879e4b3324f9904c9859943e2a23c50592820a446221edb04ed8786c2a3615870623856ec293a089d0ee985f4c17c60a2329b453e66393a0c130e4997ca42e4a1fc33bf487c543fc61fa53acc8527415da4a191530873e417ba1e04baccc791c88621f1b250c8556c6bbd59998ea48727418261e8322f48724cbe5277e93f8c8257411ee1ff70b07928643c320c250ffe82bb4293a0a470f238546c3e3616c70e538556c2a0645d10fe887d0c2c221d29061c8ce1415160b370b5985ac418961ff8bf8cc727418264431149185274113a14e70eab8277c2a5e14ef0b6f85d7c508a0b5336e88794c184a1ffd0f8a87b6c17c60aa50fd28786c297a1e190bb18596c2d9a1fd10f2485844136e0c390a458722c11661cb30579827ac3e9620091c9f5286618021d490e4e820641832168104ae85d7417ee48193ed087c5410521fa50f6d8c2849f914819860987a0c17ca0b530a4e8311c3c3609bb04e38f892efd30c010e4e87a0c3eda17c30a4e8291c3c8e44310a8d87c6c2d02095d0bcd85b1c394e155b0a8191744744945e98ea48304c13261665237487c52e3d31d49060994ca4a8d209930fa9859943e2a08252b34953a48dd37ce905238791c2a361f1b05bd8556c394a1f290fe85f3a63a92149d044e852a4103a41c8aa74c30043a921c9d060988f14164a0829118887b6c13b631c50fe88786c2a36150d05cd8561c188e15bb0a4e822743cda17d32eb494da63dda4861040c8306417715d698600872742eda1d910b408230439820c4d0fa18548c39ba76810eef8277c29de16df1fb885d7c3c661ffd14cc559a618021d490ebb87e3c8862149d044e852a42fda23110be887f4412a217810e60905046449546986008304c2b265f290607910c4293a1f6d05a99b7443ca60aed0f8a87b6c154a1fa50f0d873e41736165b0fe8858443b221f810460873042982150519c2956a4c3921e7922d4556a6177a1fb51fb8516a610265ca90612872fc3c665ea904a1859dc3b7e1e193ad057aa63c66169f3354857bc137e75b0b354c2b0c2dc61ceb0575872cc2d661c8b0ab58f014eb621e191242572a610021caf0a57858bc2d5e1d9704978799c145e1d2f045b878cc747e1ffd0bd08822419015f298ea4853b4293a0c470f238786c3e361edb0aad85f443fa215511c8454ca618021c9d060987b64a25276c9045287fa418320a1927c49fb243c0a16530f2989c441271512986098264c899216650e8687c543a4a53090f7b9cd2411ed46298a8d820641832175d0add8571c7c495229860087524393a0c13181294624c39249c939e48724ced9208a50ff4830642d02095d0bae82fdcfb421f150fd29ee249f930c130a4e8227429da1e530b6a82f8c644a1ccd0bb15cf2618021c9d06098264c2cca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f0bd1829bcfa6b52651020574d6ac6a34e90b998b004175a15ad0a8e85c5c3bbe17bf0400878f43a7a63e53afc87cd419020b950ae08c7e43c7d56358f1e874f42d4675f91a7482eb42d5a14df0ef397212c46b1c9d060987ffc2e8616ff0b9985ffc3d46156f341a85ab42d461e7eb41ac5a8c3cfe70358a8487924540a1d84a01ac52fcbfa97fd58e9287812bfab7dd535ea8d3a4175a16ad0bd692e548a8a16a30a6f5af563ffe157f0b5685eb43f7e16a3047f5f7563a920c130fff9db5410da0c6d0e87855fc2e3a1647058d8736c3c926ed50637854243f7e16a3276a5bb563d464ed5b2f2823faedab0c010e4e8204c3ffe7e55040c8286410ce170f22b29135439ee1da30a498564ca9aa57e505fb553562f4667250487513562a92081330aa85424121e1e3d059e8568c108614930f35875ac2b2608b304d982bcc2d1614cb3caa85614154a0be50fd2885e456ea17770614823dc3d7209c90b1287aa43c8a1de4bcaac79ec2af61e1b058d8236c912a0948b0aac7924540a0b84bf2ac752410260c130fff87a0cf82a43950f7f87a8c14de7b950f248236c39b61e1b058d87b6c14760bbb0f3d8271c3a4e1cfb0b1e85a8c2946087f0a498564c13260c650ec287c5429f20b2504148307462423285054194d82f72b1fff0a8485a8c10fd4b95a2a28777ae72b0c130e498bfb2c72b3a81342050e561026163d0f1e8210c3cd6096b0459872cc2b16084b22a29ba543b4617a30f518524c3bbe097f0ac999c92dd2b08f9040991514d62a1ddf0eb79245412921e490b988542412fe15a30a498564c912a0b1b10208ea0418e216af0bdf9a1043d86162505fc52256182615db0e7d85c9cba2a0992bf8ac2004ae4a3c7f0f22823442eb21f510f208b6fc3a220898b58ac204c2d4614a30a498564cc22a6515348a574563a920a090632820a416521f14b28ad6454f94a0a0d380a56456922a1e48b48ac2524922b1cdb058d9f292a22b1d452b925845618020c130ed78537c2a121e49046d8786c3cf61dfb0b438749c132617ed063282f342f0a16a1051a5f056f2ca45652572910542c7a49e5209090b12882b75e5240a82524d02b163d2db252056afca7fe4b80ad98e446226015858d8746cb7817fe58b1e85e8cfaca5b652f728537aafcb1e3d0e9e9d7e4b9097be58609873ec2c8e17270f8a88f842e3963e58400878f43a7a75f90f9a82904396975e58aed82c6ccbcb163d21625179610021561055a82d0411b149e58b1e85e8cfaca5b650ef39fb9612925ee5b13287922ddcb0c71043887c8aedcb0c010ea4820a429120bb10bad96b642f014ae58b1e90b141636095b0aed873ec170e16473eb296d9412921e490600875243ffe7f650bc082ec4ceca08290504829bafecb0c010ea487c84181208290e9485742cecb53a505d88303465215b658e4e8236c2db61e1b0a4d8551c2a4e6cc4beb2c72742c36089b0f0d8526c144e17473662515963c7a6c84bcb2c30043a921fff36529ea94163615db0e7d82e1c108e16473dd2825243c925c653132821fc2f464865053785e04a4cb0a093b925899618021d4904849bc92b8cb0c010ea48304ccd4a1ff529d285e041812090927d2820a290cb1d49060987ffc181209090f04820a414de4fa58b9482ca42e3a1f1523d2c7f4c2c397ba58b6d9669429361e7d0a9385f8aa74b1d490609825243c920c7105d8820a418d20a690f8a85c74f34b0b530f7656696393a08db0b6d8786c293615470a938737412fa17e2b752c27ac11661e6b0f1e8210acd4b1d49103f98712f54b1c9d0b0d8226c3c36149b051385d1c6c4617e2be52c283450815ca584069d702d94b1e272162879f42fc554a58600875243a4e172704538786c1636149b046d8746c17b609490f249bc962f0216093b92c2ec4105157259e3f87d62ce4b1d49060982834670a51892d7c998e4132616090bf695382fa4b15490b128da043d861f050f5282fe43d6209c8bc92c75242c361d1b0f0d82c6c11b615db04a4879243f6216090414538963f0a1515056287d14298a080104098304c3ffe1e3d059e8210c3cd6156b045985acc3e66170b0b45827ac2a160aeb3ce287a3c2e2e08ff0eff85ffc3dfe16af0eb78768c2f460b590fac8524c12fe1d190f0c8a7fc2b2616ad0640853643bbe1dc105069462415720993061785fb48db2089cbce2c204c3d4614a30b718a4a4145d51c5848485e02c38b09491b3085ca465215ec58ea48304c2bb61e3b0e7d8591c2e4e09930b3285fb462421f153490820a2c58b2ee1044e50b16393a0b470f139b31639ba17e30aee82f8aa98b1cdd0f0d8551a898b176d0f2a85274188e0a470f0d8546c2c0e150713145fd1618021e550638856d415421780aba2c7ffc17fa1ffd0eb687c4474416b458511829c417c609490a938526c2db57d458f428759415096d458b438786c11b575458bd185d32aa8b0a450442595165dc2171ca2a2c5b9c3d3e7644aca2c204c3e660ab33642822cc2d661e3d0581853ac3bd670f8a722c77ac292576458b9f9e214397e1e333ac29a114848a4a458ef585acc156629feb122c7a94139142458409951143c7a0b030a498764cc8895445b6428a7fac88b7af904715111610261d930fc985a32d08b678523c2824fae08b0813049e878f416061cb50a498572c3b2609b30b758238acf0b760504f551e16102663850e5a8572cebf209b30b7597a12c70b08010eea824f4ebf26c85128e82ad2eb0b66850621879ac2ad608b30b5982bcc139629ff20c29d214a10941859b02995e4a5815e858581878f4292608c3047155a163c9a1e0cb342c7ccc156608b30b59879acf9094a859b1085984156652c10b599f2164a7e0c42ae42ca7fc39696c858f999e8141565748584008cfe47ed21dd5128e5e2163a1a0b5124fc93814397e50858f198310c67f23f690f35825ac2ad608b30e5985acc3e661fb30eb982bcc17e6170b0b45876ac2be61c8b0fb582bac10021dd50e9e8320415c67a5104a08750416820ae50eb287d94168a) (ReplayFast.packedGroup 6 0xbf9340e87212dd3b2c610e4e53a762f02171d2b4ecc2842c35669dbd4e8598ca1997a9d8600962743e42529ca54ec31143c8a0a2ea94ec7524ee3a09490b94874a42ba2165b0aad8786c3e3617870f2388932b13b0c010bc08f6a42911709d8b95822cc2a55609d840987cd4f47216cb3afc8734c43d1771d86098236c39b61e1b058d85e1c3a4e16471ff65cc7618020c130f248236c39b616db0f0d82c6c2936161b0b8385a1c2f0e1d270b238549c2f020993057685c742c3a16632b0e82f8c2f86090cab0ec598c186a1dcca30ec727439ba566d0aa38751c168e174705768786c2a360b1b0a4d8236c188e1f870aed8226c12925ff50f245a07645621f8aa40ec727414ba6ded2b3682f0c15da4fed360682f8a9fdb756d169085d4c591a14a70e5382a9c3c36151b058d87b6c3f8e14db2aba9b5b412916ded8ea48304c3926720d05e98774c3e2a1cfb0b7d82c6c29361cdb04a3825242e52171caf76c30043a921c9d06099b4e4971a72810f8a85e04ec9a09490f2485ec42e521fb10f9087824121236610a4e82c6c188e0a470e9d82d1c2f8e0c270f0d8546c117609bb0fbd85aecceda0a5d216282f4c2ec5676d8e4e8304c39ba2a610b4c94d042ca60b390e4982b64fc9a16bd31265b5b63c9262650bb15d5b618020a270a938786c2936161b0fe385b6c2f021e490484878242ec57e6d8f3e85f8c3b7a0a270f0d8231aacdb0c0106098264c3a4e0b270b938786c2a360b1b046d8209c3a362041216287924a38a1762aa36c73042da9646d85e1825f43fc5786d8ade82ed2b0db71ad04a48736c16361cfb0f8a8203c3ffe43ad059f5beb6182616650fd28264c39f21e5304825eeb6393a0c130f41874e43c721553324058eb6137216d8a1d6dd93413ea09790b4f822fc3dde08d722a28b3a28b5b1ff505ef5e6b6102609eb060d8fe22935b14c3237c5c6b62e6217b10fd899ab469d17ead8b12830945b1248510401879d42d1966ad8400872fcf25a552d04a292cb4e95a712d0a4a82a54133e5cad856185b8c65620a8cba56c204c3ffe0a430f218250c2c261dbf0b71873ac15d61cb30b598212c3a5609ab0ab582fe4151a1c8d047282db42cea1575062152cb610261f7d047e826fc158616e3057585acc2ad6422d0ec1554b6395e14af04979c4b2f25b08010af485fa4cc420a0eb896d08b4899a7a2d2716825e4bc5b08d73716d15143ebd4e2d8f1a825e411ae4ef52be69ff32f45b1549040987b142b8a15ef0b1782b0cc2a1422d84fa998e2f85b095b0f5d873ec2ba21e3904dc87c52c85b08432afa887a43cd5582d8ea482ca43e4a0949056c8236c3c3608babfe6d8634971a1f153b26998e4129157cd8600872fc3ebe1ff505ef97334dd9a51cd058d8746c39b609490f2482ec42f621fb10bc082cbc127e090904a2854fc8df25ac1221c5473618261cfb0b938264c3ea67accb766c2c943e4a0b2f06279e9443ffa3268bd66def943e2a08ed0632824fc2f5e1645237c82ff4c3b15ccd8ac9875148df14ccd86098591c2e4e2ae10b8e51336128a0b2ebc66c304cbc1a7f0d31868794c17c550cd8ea485724181e5f4cbfa6c75f42fc55f4db40a90d32de9b1d49060985c7429521729047682bb43e2a6bf50f918264c15320c65183f50d363a920c1304a4879241652172932f282c6c2bb608470b239ef942e3a1c930b0e989942c7a7d64bf26c30043c121ca10bdc82592ec9b464d06095593612922d7504825193611b61cdb18608786c16361fd30e9397c82c49b0c010ea487274182609490f2482ec42f6217290fd885e04293a36610f048311c16361e1b0fad85f1c3c4e42c50f6d826ec3ef617e33d06822f49fea1c9304b252e363a921cfb0b7d82c6c29361cdb04a3974e2db1b0c0130c68ca449b720b1b0ead8736c991a09493cfa82a04ef721770b0c6c7524165214a93c4057a363a92628d058d9ef942e5208ed04a48536c2db6151b0a4d82f1c2a4e69c8b146c736c2f8e1e2704a49f5d417c54c8d86008727418261d1b0e6d85f1c3c4e42c50bc08252417c60a5d04a99bb92fe1b1d492d8682c6c39b61e490634829a43e2a54410b8e56c363a921cfb0b2387c5412d2171cb186c75247bc2610d058d8736ccb721e49063487c5429f616fb0a8d8526c3b0e09470f7685c72c21b0c130e7d85c9cbcc15e0d8ea48789c2a4e0b1b0a4d873ec2db67d38bd06c7274e41a0be3052e87c8ae41b1d49216296d94163609490b949ef92d81b1d4905138789c2a4e1e1b058d8526c2c361edb0bc38591c2db609490f2485ca4bfeb626511265bfd63d865b50a7fac300412921e4931329db949bea1f210bdc5afd63a9214db0e6d8546c163616bb0b23874e41152171ca6fac300439421488aafac210c3da630a50f355e7d63a920949050282f8c144e1e1b30fac586c3db645c1041457bd6180246f50ea453bd611464e25375287cfcbae946f58b048242410521edb0aed8786c163608db0e8d8d08c2f015cf58ea48792411b61e1b0f6d85c1c2d0e0829048687fb42b9948f586008752411f614fb0e7d8786c2a360b1b0b0d87b6c178e1cdb0f13825243c920be3377285e04181208290bd89f5d63f621f22aebad00d4102a1615311a915d2aaeb09493eda879228aeb1d49060987ffc8aca5a750636829b42afe6bd50b99823fc3d460c6f0b5187efc2a121e4936a285732b4eb0c010e4e87ffcf0ea0819050c85c3c2e662c010f4782c9c3d46151b0e7b825ec2b097875ae9a976d42e662c010e9385c9c114e1e1b058d8526c11b61d1b05ed825243c9262653eda98ed412fe17a30eb75ced68b8217b1041458ed63d4616a304375f6d6fa6a1d48aedac7ffc916a1eff0f51829bc18021c9d04098304c3ffe163d0b518528c10fe14930a848564c3c9208db0a6d8786c2a36161b05dd879ec2e0e16870aa38749c18f61d850bc287374132614f904e985734179a090d0b508548c14e2220ca45ac752418261fff0e99824cc13261d270b938229c3c360b1b0a4d8236c3a360bdb04a487924c4ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d53c3685f8aaf470c0106098586c3db61787313285e0439420aa126d185c742c3a17d30ee99f9b29b470a470b238546c163609fb060385b54176969a3b0c698d729347080114ff87d6411b241a38fcc98b42fd470c010e4e8304c17ca0bd304c9991b439ba6e9d0ade879f42f861e5305da951b4395142a384fa9d28c69d15ca38fe18264ad9477b5d0fcc95c92e947618d31ae872fac9471d49060990f0c17ca0b290a5482c943e4a14a50f94960b4129208db0a6d8736c2db61e1b0a8d82c6c2936085b04dd85c1c3a4e1fdb04fd8721c178e095b0b238549c13261f533891878d469d22ce930c65248e101a1fd0b891c7ffc82466921059f5048e2a1a6e231a745788e3bba1fe2b711c304cc31a171d04fa8774c2fa65fc33fe19370c12f208010aa485a7ca8461d01058087b24122e45450a735508e3dde0c0d24118203c11ae76450faf5208e17fe1dbf0ea7872bc128a63d8bfe1dece439395fc38e4e87e34109a7283061e85f8cb6ca7bc3855e82ee418020c0d0ae882b5415021d50a1e1dcd74a6ba7cc324e18d3a29b8745c304bf8537c125a0abea2e1da70c3bbe1fcd0bdf5a70e145a5a80a4e1d7b0c12921fb129615870e2f6a15b50eee85b52bd8708db0e6d8786c163617870b239ce54f7ca08ed29615ab0e126e1cd7041685b5aa587093f0e5f90b0e105a153ebe61c5934f3ba6c83392182424b6861f1505528d3a4ee860bb104a48536c2a361fdb31a18304cda8642dd05e98264aee870c13279e9e80c13260aed284156d0e39f6573d058d82ec439b60948b1a1c2834d441434384098524c2e064fa0b6a1d850c2cca4f3d05d88252411b61cdb0f0d82c6c10b6095b29415450e29860a52b0a1c304c3ffe09933d0182ec4129214db0a8d87f6c85ba1eff056f98a0c125a1ebeb921c304c3c9208db0a6d8736c3c36151b058d85c1c2d0e1fc70fed827ec390e0bc70e7d8591c3e2a0aa51a749d93413ea538323c18264cf4060aed22c151e0e18261c930fe99ef942b9a08ed048654e0e182608a305e98264c2b260aed0b8e827b4299a798322c1c2ec446997983b4c1878d4890569838e4e9ca0cb57a72bd335e97a0cfd07163d0e6e57a0e393a0a5d05b187e94b50616790b81990b410255a8384e782b3c125a0c2eb941c7ec488f152838e4892972c5070c1304c99e80c2dda234cb641c749ca94a1e1b04849920e11b61e48a241c2bb49a0650830f248536cf8627f02a841c3004121216cd274e5fc0e18021c9d046d8536c15b6764d0f0d8546c3e361ff50b0d827ec140e17810fea946f439ba16d50a5e82ed29a071fff0e8687ec42e5a09490b558536c39b615b30a8d82c6c3dd61c870b2385c74299a1cbf042687d0c124668410a715e80e18020c132e3e8792411b614db0e6d82b6c3c36151b058d87c6c2c36099b045d826ec17761e7b0fbd85a1c2f0e08c704e38749c3fb60c7b04fd8721c178e1ca704ad8591c158e178104c98564c87fa1cbf045f907f287fb08130fff87df411fa14ff3b26973f413ea1e350fea8760ca7ba156b0e8685acc3956172ca0fec7ffcedfa081f3b2682834b9f976fd8e4e87ffcb2fa5cfd056f824b43d7e1fb10b76915f439ba0c35050e82f32b9fb0c0105769d9342e3a68fd0e5487ec4a7ba14a10ae85a3f618021d490e4e87a0c3a521e91056c90df4a7ba0c350a5085a8439ba0c830bdc82594c2aa14f90f1185d4c107a1d04a1bed11e4119a457d353c8248c149a1753047a82b528afb30f10b1182932b2fb1fff0f1a87f54a7ba0bcd0e8687ec42dda09ed0b96872a4295608b304f58204c292648bd0fd2949f4141a6d38a93ec7ffc179e1f033cd65f1f63aaa1cdcae3ec30043a920c130484854242f0254a50b0d8746cf24a09930f0d82c6c2b2608db06238529c129217b10b94956f469d167bd84099b6f429c614eb0575822cc2d6609eb245e855ac29261cd304215b6f610260aa337528524aab7b171d1b30827b413ea0a0d375e5a6f610260a430b218538aa37b1c9d187882ed42bba09dd22e85baf6e57a5abd335e825e4857966bd85ff876fc125a09dead5ec5c7c2bde092d0a775caf62bfe16df0496826fa857b48bd0459879ac29d60c430421827f48ba21f433420878f429c61cbea45ec204c13d60c1b0a4982c0c3da679ad0ed1875ba9e7b0c1305e99ecf2ae7b0c01047d8890439f57b3d86008304cac7a1e49046d8736c3c360b1b0b0d85c1c2d0e095b0e7d82c1c2c8e17810f8a87f4c2b9a0bcd0486852843faa5e3d047685c72bc7b1e830ae885f441322160cab1ec30043a921fff048485e042c3679250f0d9d0f411b60c470566825242e52171d059f5d0f618020c1329ee8786c11b608fb0f2487c5412121fd30bc08246c2e3679250a8d87c6c3d0e0887198659f7618020a270a938786c2936161b0b6d89102a7bb0c010b0d85c1c2d0e17810486824243b9975dd8e4e8598ceada5edd0e6e5e7762a8e0b470ba38786c1636149b046d8576c11367ee4af6ec2f0c9fda0be2a76ec304c39b65b65058d82f4c66217add8e4e8304c17a61fd32db285f8c397a0bcca16ec2bb446997cdd8e4e87924e63a54c5046d5d3763f5e1fcd0437593763e5e1fcd0b975e37613921ea50e425a376127e1fcd0a9f5c3763b7e1fcd0b3f583762b9e1fcd04e75fd762fbe1fcd0fef5bd762bde1fcd05f75dd7616362040abaec227c133e1fcd0ecf5ed7610023c7f06408746411b1735dac3694d769aba34e8b1aed2e34bdda1f1505d89d93412914d5d86009917415020bb104a48236c29b61cdb0f0d8546c1636085b0e9387f6c12b61cfb0f8a9c974acbb1d4906098724c2cca7be50454929763aa215d0b92ec304c13260aed1ec2872a2f8bb0bc3169085d4ad8bb1c9d0f3185f8c157a0b84b22ec75241826481d32ce8724cdbda0863247a97a343e2a17b1063285994129208db0a6d8736c3c36151b058d822ec1776153b0b5d831ec2d8e7be50b6c873e411521ced3dd68879acb3b461d398e8304ccd3a20410a8482c6c108e16470b938ffb2fd3b) (ReplayFast.packedGroup 6 0x172704d38ca44f2966db305f29252cf3ba79250b0487fb4d49615690b8e8236c3eda1e1b04c985a1c8e961e510e6885e0418e24b4aa3a5c72742ac608330f5e82f3296971c9d0e6e85354fef1634b8409879ac12d608b30e59827ac3fd6149305fe9450a8a970a2d0a9f5e52e2eda171d0ff69252e2a7e0a2d0faf5452e13be0a2d0b3f5052e2dbe0a2d063f5792e3db615db0f0d82c6c11b609490538831c440820a2eb525cc50418014a4bb3c58751412f27c4b0f77978b2f8970801040985254392a0b6f042f8227c3e6a75f90b658272c2b9608b30b59826cc13d6156b0b7595482df1773b30f8a53e2e14721f14bbc5d33342e4a7f0cb3c5c204c10ba0a430b218245c186e09df0471853ac2dd608b304d987ccc3a1615cb0ea28200412f245e514ff87d64190209210e5a5462e10020813046b9c22c10ba0c5d05218590c3c86091704ef876fccd7a08e30a75873ac2dd608b30e59826cc3e661d2b0ae59642c147e0b95054687cd4156a1fc1042083202e1171d450407825e4be15408b85e085f042d095f0b84008204c3dde410b26e19b8b4292a1c95042f8227c133e1d9f0f9a96b042d9615cb0621822cc136609eb0b7585b8c15c61d932f505642e181a32912d7c8ce1461626014b085c2ff48df1410b8400830043a92680b0f0d8236c12921e490b9885824121208290aed82c6c3a36178104389102c292a0a95044f8267c125e092d2e565102edc5a1f5f0496824fad0171d490f6d828ec10520c010e4e858243fda1e492e7a8236c3c361dfb0b8385a1c3f8e090d04e6856f487e614a1051a50fce2ad2312129d9577ce3c6a08d72f79537ce3a920a0d3e528ce14b5f20b1b0e8d8736cb78278390b2d9c904552141f38b6b9ab0c9c115ef3845f830043a922ce9194882c6c3a361d5b0fad8736c2bf617fb060382d1c12921e4922b99b9cc8ce620410bc085dc418120909055087c8415f208290ada8276c3bb634510a8d87c6c17ca15bb0e5d8b5c4101e1eef0e5f8751496e71e33049f89ac42f5e1ecf0a9f820b42d4a0999177f5d5ce3f5e086f32b9c20b4b581457386008752418e265b90bc0820a415421edb0ada8786c3b1a73d0b739d19cc9ce70c010e4e85e04154261c2a339c3004150216c13b40856d42c6a16090a849899489c26880ae39c2b0cd8e7149305518538ae8e70c130f7698482c8e70c450eb7511cec3ea1d48bc39c752414121fa51a94521ce17fa0a52b839c5c7c17de15ef0f19820b4f4595fb38400857a43bd217e90fbb9e3842bf27bb3a0108242ab7670c130b3291b04e76747a5060954ece10ca0b62b1d9c2994c2f21f153ad985c72db67630d0fb69fc32eb6779a50609556ce86861eceb2d9c304c12a60b530426566ce3a9215c906149928c146616330f1985d9439ca16e504f285794854634e90e5f9a68c91c646e30b9f992ccf9661f5f0b739f8caf9670c3711a08765c13d608b30fc59accac96717b104a48236c29b61cdb3a998786c2a360b1b042d822ec17761d270a9d831ec2d8e0bc704ad873ec2c8e6a52b599c7524393a69510fa1858f439ba753304a482ec41652481cba99c236c29b61cdb0b6d8786c2a360b1b0a4d8749c394e16470a9397e4afc676f1335c98252411b614db0e6d85b6c3c36151b058d8526c10b608bb04dd82eec2e0e1d270a9d831ec13f61c870b6382f1c394e095b0e7d8591c2a4e150d2fc987d0cd4a608bf0ea48727418264dd3047687e342f8608230b8e9ef9413261cdd05f287ca4b05a66630be99ef0c2fc54dd3ada98552410266f533b299934c554a15c50ee282dbc159215ef05f79bd7413627ad3045987ccc53fe49a31d0888472f5a71f8b0b65877e46a3a16190f0c8556416c208610ec78fcec3e4a1e913e168233ac9a7080104f5877ac116616b30f0585b2c156649a30a4a87254aeba1f34b7a9c2004102615e90bf482bdc3eee68e30efc56d4e100208133ea9857a415ee1f77347187fe2faa7765304008204cf2a614950e4a82dbcaeba68f8bca9c5524102671530ae29a14ae2a708130a49827ac3bd608b30b598782c156649a2bb29c204c2c5e092f0f9799374dfb21492b529c300418261e83059287f0c18461f153df28264c39da091d37d6959743c0616d905409bd32d0a70bf90fc58212c11661cb30f998242c93455f938e4e8304cdd3a0be30e6e9998c5a424edd22e88264ad7271d490e4e85cc4176217b10b9487ec41652481d0e6e87bbc10260c133e498524c13d61deb045985acc3c161f8b055982e2c165e5a930fa18a984dd3a0b1b3df28724cd8195a93840087fe417f215e92e2882c1499c649a2be49c204c3ffe0a430f218250c395e1dbf386e82fe418960a4b0b59856cc2b560b2b0e4682a34172a0b6cb789c7524393a081306099b20cb68667e30b9882ec42f6217290fd882ca43a52481d33ee873742cc66e9d0bf197a343e8616530e5e8724ca7ba7cdd0f0d87dc42a12165b049d82aec188e0c0d0ae885a642e3a0b91059c827b4b82650132909c590c12861caf3f4e825bab82715490409857143b8a162f0ec782bbc17f21ffd0f0c8312c7e0a17d8a809c5524102614930af585fac396615b30bf9827cc81f167e386098252411b614db0e6d85b6c3c36151b058d8526c2c36085b0b4387f6c394e095b0b238549cd2421f1520f182bb413267add04849597283c70c01060985c74f7ca1fd33e2e90b74a38a7cdca371c7524182615470ea39e7743c36151b046d823ec188e1f8727d28252299c708010a4a8725416de575d0ecf982742b5d68e3abd08524a91c71ff531b18551c3a8e0b470ba38786c2a360b1b0a4d8236c11f61587062387e1c2bb6089b04a4971943c916363a6318236c29b61cdb056d85b6cf74a1e1b0a8d82c6c3e36149b0bc38749c3fb609fb0e7d8591c140e1527333187c54fd460bb125315998e3a920c130a54852945f0a171ca531c752418261729059485c74f7ca1dd33aee9ce5298c71d490e4e825243c920bb10b9487ec41652481d0e6e879f4af461e1b0f7d87fec144e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51fb8f35855ac116616b30f998542c53fe6f2abb7ddced43a9156fba37d87522cdf7082d237c51beecb721fb1041456bee3ce615b3058182dac108552fb8fd29e1cc3e2a1e491da8873ead9f75bbb058d8736c3c4e47bab27dc20047dfe1d993c7087d64b4a2091914ff877043ec140fb8af4877a416b15f7b8579822cc3cd64fb8bbbdc258c8589577b847482622cef70c1336419e494d49609930e6d87db4ca89537b85618538ac6f71cdb060393eeafaf71d4906098576c2c8e172704148ea142e39457b846d8536c3c36151b0b838721c2a1a0c4cb0bdc786c144d417b8ea4888146cc21fed0576820a2ecf715f90f6e82fe2ccf70897353d9c9ecb4f716e5255d5a9ee2b120ae505c45c9ee11e614f30b59826cc2ad615cb23025b1ee3a926f3b06095d1eeb366590aaa3dc786c3cf61784a23dc20a418121780ac3dc727498d6507b3e3e87ed2a0f70c013b40931ac16aa17b537ddc20d42f014fbba15d825243c921fb122b951eee12921fb13bdc56eee3a920c130aed8591c2e4e3661044e87db411da773ab6ddd0aecd3754dbb840987ffc2e9a1d4d0a6982fb2f37716a304ea85d32d3771d49103f8dafca97609490f2482c6c2bb616471b30822742e520a69041451aee2faa1fd50e6e85d542f014abb8af28aa9413d626a9360450aeed9760c00be5dc227439da2978b65dc73843dc21780ba5dc2c6ca9770b470f13929aa89771d4906098551c168e1e1b058d8311c2bb617271b3082274de771ced0a769dcee55c20828ab9dc20042a927edb0af282d942ed21d6934ed960ec10620a310b18878c43b4e0a970f2b85f5c146e17973c1d826842ec21d570506968ec163616473e528227416f209ed04cb9fcac2a9615b30455902aab4770c0705a385e64110a164b0aa5822cc2b6614eb045596d04ea8a09370f6a910ee98d617b4bc1dc5e6462fd583b8b7385524102667db0ae287abc3de257db2795852cc39661e4b2db555f6e2f32367eb3edc20042a9279db04e498dac15e61ef3105f822cc2d661e0b0a95831ac3cd6176b055990bac3eb145db85cc83202f3b717a10f308f882d3b7081304498305c17ae3c05141688022fdb7081337559c16c2efa08fd04498305c2c2e1fd704478297c13fe169d0f098744c2cde1ef125ad826842ec24f2b0b6f87ccc29661eb30459872cc136617730f358792c2f161d891e0285ac43c6614af0fbc857fc398a7f2b1235925ac2f9d4b5b840085e24407617730fb9823cc29e608b30e5985acc1366158b0b25858ac13d61d2b0fb5855ac3a1615cb1e028c0843eb208d90f1985d9413ea099905cc857fc48d617cf3ab583204295e1f790ae182ac416821cc50e4282a342d1a56850f36852d4293a16df240d91b62e0b7599b22cd9566c9f36516b0fcb8559ca8354f9b84d085e843cc21761279587ccc29661eb30459872cc136617730f2585e2ceb361f970ab39a9aaeb371ef12b355566e2ece0a572a0d5166e3bc215a72a0d5666e10021549310d85e843cc21761238d87bc4e93617e10ff087b2445fe0b790b33826642d4a14b90f458262c396616b30ec58252c97427f2b0f0c87de2e9371549040993cac3e6614b30f59822cc396609b30bb98792c2f161d890a5885ac4f4d615c53f9582de4119d471b84b387abc16f21779279587d3c2b1e1f330a5982acc4f8208b30e5985acc2916174b0615879ac3d161ef30f85877ac554a561b0ad28fbac3bca15831304876643971561b84098f8843c4a1de50ed28524c5a5e17fd0f9c82e0ac43760eb1b8d945ac16f21f4f14818d4944605541bbfb582684c1d6601b28b58259ad0371ced1cfa5206e1802223f280dc5384b9d5601ba2f58c5cc39e2636b25b593fae10021f3304f583204554a0ab10fc4901443ee608f30a79872cc2d6609b30e95829ac3ed6156b0e859f3ac3eb145eb840085e24407617730fb9823cc29e61cf30459872cc2d6609b30ad9827ac3a560a6b0fb5855ac3a161eeb155287d6411b24e092175da5acf9d70ab13675573ae2dc21780b675c20043a32240505a0824642a7a0b830421911142b86080304ba85a32c1d715492fb58204afed76e6b35b557dae138a15c50f5787bc42f12177304598592cb6d717a30e425adaea2d617aea5b5c22cc2ee6536b9a928fff2c6d715490f19996849c1209c90a5888da2ead708010b5887e2480a217730e8c889c2d2d71f990640525ae3c6a0a0d356c545ae3de217890a79826cc3a166f2ab735c5e843cc217613535559ae3b1214b10b589e9ae7c421f792f555a9ae2dce746aa535c727498d66ca50ff185ed43f6a15bd061e8737298d736230e4e5d1ae100215490409832043e6614b3055987acc11661cb30b59826cc2ee6174b0f2587bcc2f1679ab04e2857143dee176f050f8547c29de1eaf133f9f2943de20b1b0ec4872142d6208a30b1787314d94979abb4d587bc42f5d69ab8aa487624296216b10fbc827242f5e5eab8bcc8e2fadd5708010aa4820c4146216310f188769c152e1e57360485e5c2ee614f30459826cc2c96172b0e859bcac134217610eab82834fe56099705bc91b64113a09ed2055c5e8c16997f2b8b5282664aa896f2b8bcc87d629e5708010bd0879841901672b8e4e8304c3cc60a633595c737417860992b995c76fc185a167eb195d74ac176e1e2d055f574ae105a1d2d0bdb534ae11d237710bc4554ae182678cd0f768724c3ca6782ab495c75249b723291058d8746c3ab61cdb0613825243c9277b936e5830043a920c1336c69a0ac2c1245c10504829a42ee2089d04608291c2a360b7b2c158724c12a6782bb74e85d8ab05746b90e525a0ae3a920c13041487b6c13b61e1b0a8d8311c3f0e089d0b668774c2c3967cbaef99e72c13ea3291058d8746c39b609490f249d72c3a92783936e5c7c54e4824e60bae5c752418d265cb8414950e43db579cbb4e5872fab39749c10ea45a72e3c66518b04079292c3a925acb041487b6c2bb61e1b058d8236c3a366a4b24a55eb2e7162156aad65c3004182665b9058d878ec2c8e) (ReplayFast.packedGroup 6 0x1ff5225d9425cd72e0b1b06039ca5a84af0c130ff185f8c2f862f84a62bc7524182617ed0ff68264c105217c322e85a15e3eaa178ca42bc586c3a36089b3eb28786c1636149b051385c9c2e8e5586abcbc5db43caa178ca3cbc527459421ef4adcbd00843ee56b978e8d8b7a4163615db0b939b1ec6cc17d978eec8200c1132166b0b598582aab2f08130f35855ac116616b304f582bacd8e571978f2a9c104898961978a629e7ea832f1e6b04b5855ac3ad608b30e5985acc13660af3042582bac29967d250a715ca5e18021c9d0fda85ed412aa155537dd87372992f0af33b30822cca4c16497a15d87fd43a360b1b284b5a25e3a9215db20135c25e3cc63a22a84bc576c2c8e172722638d982be2f0a0d2f03937ca9e2f5dc73fe35dc5e13321684ab8bc2d1418fa7c4aa38bc59f483cd7b1786098591c2e4e46c0a58bd406c180173178fc48ec942f116317b4838ca42862f16e93e8bc88fcdb755d1786238591c3c360b1b0f6d9945e39b644a6a28bc20042a921f51046885444162229bea88bc77045f756117b8f3876645df57e17b6f382362bc2f4f2b230b87d629c2f08c505628559cb00e17a6a30bd179c11b17a17840083004393a16190aac831043c320c810a6c82d3c2b821dc105e0858f4490217810b428221439ba0c2f054885d54138217a30b7c87be48db20c710f06852742f7e1e6d0e465ef9e10025a7b22f3825dc398a08c5045b852dcfbcf1d1922ed5779e141a65c6b6f3c200411a26ca30f209979e153a0898a2f3c20042f121f890b1085504190171e78ffe854f42f0561e7a07d8200283cf169f040791b9abdcf09790bac93b9e3a8a6b20bb73c99243cd556e7846d99b9e17b644a6a373c25e4eecd7ae78ea4872741826161b048d8746c11361e1b0a8d82c6c293608fb0add87e1c2b8e1ea70aed852ec2e4e174704c9873742cca5fc70431820ccd64e617904145dd9e11ae7b670f779489c53fd7b67bdd39b69ca6ce52273a139149aa6cf15490409823241592091305899259c156a1cb50fca9659c11666604acb3c20043e664926a4b3c20043ffe16cb0f658272c3b9608b30e5985acc2b661d7305e5858ac2e561dab050587f2c3a5609ab0fb5855ac1616087505f68310c10861ffd049e878f42a7a1f590bac875142a8a0c450f228570c11320a010fca85504a70e0bf10eb687d348e0d7ba78519858cc3dde080104098524ca44e09eb045985b2cf24d6da78bca8c3a29b4f25f516005d69e11da7560aad3c596c12b61e1b058d87b6c39b67dc6a4d3c521c390e0a870f0d8546c1636161b0f6d8536c29f60a4705c39029a8d4f1e1b058d87c6c2c361cdb0aad9d8e4129162a79da882522854f0c010ea487f442fa21e510f90820a43a520c48a253c56b4fb8d78a7913c8596ab14f1d49060982f142f8a1f14a853c5e24ee4e1f88a053c30043a921e4904a494e94f30d772784008552411621cb113c45ec9e3eda17c305265ac9e3a9215c90f929be2aa64f0c133a0385c7439261665344387bb29a4f08010aa485bc4711165278510832028a4f08013c93c2ad4396a1f952493c77541901712784098304c13fa0bfd0a4987d4cd2c2740704c982f94123a17c30ba95e89eec0a0af2ad13c78cc858d6a278ea48304c2eda7686a913d9a1417fa081305599b2142d660b0327225d09e102616cb04e59d7e4116616b304f5855ace04f0c4305fe9d5e2c04f59b333e55009e999a0828bfe3d66ccd3955fc78bf68599418c60832bbe3c204c127a0b0312cc822d2f78f0bfd2d7d8524ad78f0a730f3985acc2b6609cb05b591812fb8f56fb04a45771eb3665df2b6e3c22cc13d62aa4bae3c2c6c3a367b46b2e3d206c6d7e74bb1dc05671e14e61e730b59856cc2a160b6b10df5071e18021f2504528db8446220b1b256355b1e180217272a0482c6c2dc214e1175452b1e3a360bd10fe885484b9d542c7b2a38210cebf2156b0e5a85acc2e7a28b0b263c5274898f6c7b044e5e31e1026153d0581878f43eb21e0b0e85822cc136609eb0b758524cee8f1d930a7155d1e2dce08d7045f9551af68f0c0104709cd1ad68f28610faa8eba2e68f0ae10bc054d1e3c320c25046c9eecc3bf15d47840087d6411b20b99179e5551edf0e7946b2a3d55e42a7a2610bca3c7bbca28d5947846287314145d49478bd785d14165d514784098310c108617fd0a9e82c0c68594e478e4e82cb42a5a162d05ff876fc2cfe777b25438258ca48f6e9d055e9091e14466160be23dbe1c188608430bfe9d11e2a9208130581854f43eb21e0b0a85822cc2d6609eb04658524c3d8a09c50ef25be1e10021e6b0ab5822cc2d661f330a8587d6411b24b878fcc8bcf2e70f153d042154e1e10020b410f20875d2fb0f170304219b61e3b327acaa6c3da41c105175878bf19561eb30e1fe2b2c3c5f8ca30e1fe2bcc3c7ec488f559878e4e8304c18c6166335955461e393a0c13041185f0c39ba086304c953a1e13fa0b38bb43c5c743fda17ed04148264cd24217c3125852a1e393a0b470f1385f8c3fc6166315a05721e2ad616b30a859268ae90f1d490f9282c943e527ce9131287f42d10f1f250f8a5221e141a149eb843c7524182614a50a548e3e2fe0f097928fd8210ade0f17af0fd287b3aee0f1ee510048a0b4108547078f0682a32f60f1cb1064056c1e151a1f893750874aae60f152d049f54c1e182608ed0a4e8311c148e1e1b0a8d8749c394e09930a5285f0cf8ba2a60b483dfc8418254907857987bcc116616b30f0582accb00d5e07b31c8ce12dc0f1d490aed876ec10520a650aa887ee2f40f5ef52e7a5681e144e15270f0d8526c2c361edb0b6d9fb92f80f097f047f825dc980f6c8316005d01efaf60a6534b05901e2f760a7b0e7c87812b00f4f2b37955a01e2e4a48078e4e8304cf3ba6c832f7a8264c3c921fc3046d8536c2db61e1b0a8d8526c17760c7b0a93873e43fc66e9d3c6087812fbf70c130f6d82f6c3c36149b05138229cb9460be2bcfdddbec129159fb8427875e42d9d49fb8b858722cfdb1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc070aff87ccc15e608f30a859c65c3a8a09bf21b798ebc18ed436f9004874b4bc2d5d6f8ea48304cf0de086d0b3685274188e0a470b238786c2a360b1b0b0d8541c39b60c0734ab823fc3c661d45233782de43b9d466f860091d042ef21e4f33978b3f43f6e1e4904a49fd142d7e4b2f041687efc121217810b489263af0df6b9735079283c89760b1b26358756c39b60c0738cb9dabc7e42474121d7878cc3a8a53af359793cac2ef2672f052754ebe3b6e63afb2d783002875f0c01375785de4169e672f167e825dccb5f1e4904a489cc4132216910bc085dc4154244730ada8786c3eea73d0b757c5514b09e0976bb57d9abc16f20c2eb357c78cc16f22efb04e787514ca5e54af0ae7972bc3e6e20092c57572be18021e4913988242465f154afb2b9820b4188617fd237c562bed65e1d2d0a7587bac9dce08b30ad987cccbe5f1cf32f0b5bcbe40e22721240797d5cbe81672f91528aa94fb0d7b2f8be8852842f016b2f8e9692cbe2dc608c3237c54cbe11661f331bb850cbe39da149cbe97c752413b615070414873b43a5216f4b297c204c15e609f30459856cc18d61e6b0a7585fac10860c433ebb82a7410061d930f1e8538acc5f41972acb518be10260843062185ff4cf7a6dbd056988624a6f5422fbbe78f1fc801e1f330559822cc2d660c6b0f35853ac3bd62aa5043e8310cfaee1cbf040987514153a45653ba38200aef9f43cf25e7829f4c79e088f0b0f827fcad9d4bcf8f4787c7c2ffe56ceb1e7c78cc9b9d43cf863b825dc3c660a7d26e7c7514ddae614f1b02823443ea26a8f0f35855ac116616b30f998542c10023e81288a93b3e3c820c21064055b3ec19e7a4f041f878fc187e1e33053e87514c29e36053b6b99a3cb3f60baf0fa293c5c58021d270b938229c3c360b1b0a4d8236c17b65574b067c72741826177d057e87bf43d261dff0fe7878cc14fa1d45376b9853c6c0a1f513b6b82e44cd1e154f0f37875e43e8a1fa50fdc826ec2b761dbb0f0d8546c163608db04ed955d2c29f0af30f79827cc116616b30ad98782c3cd60ab30bf59e13af49f504f057987bcc13e608b30b59856cc3c161e6b055985facb09e087d04099e13c889f1f7d191f5e13e554a5ab6ac27c751411fe7f8f058d9a83aa09f360504ce9be3c397d7f8f8fc298e54c8e56f8f8ea48304c3c660a7d0ea29735cddae08d10fa8858441722668f38c7821b418da166d063782c743e8a0a470b238546c1636150710209263e2aaa1cf4b8c7da83cd72e4a0f058d8736c3a760c0705a39ca3cad1f1f450bd759a3ede56150b0b59855acd51f08433c638310ae51f1e4906279f23c3af21ecebe47d3c5c102a161516008749c164e1f2704538786c2a361f1b0a4d82aec2b761cbb05ed9865c8e1e155516b8825542db216990f1c51c3e393a768138208737417ba0b38b987d043c12ee0b5f047f87c5c2a6e1e8f0eff87c7c2ffe1e3f0ffa9ae5c85764a0f240782ef44e42360536bb5043ec01e500f1b029203c2a921f511a6087e44139238c10bde88fa2d41f172734075283eb4ae6b9716008749c2e4e1e1b058d87fec168e7296ba07c56d43ff60c070f0d82c6c3a4e680f96009425a901f3c7f043e8fc82a01f17bd10385803e2f7a2720a007c57fc3c662e3d0f35822cc3e663c7eabfbc752418261733355b9dddc2d8a0bc50be282d9c3ece165704fb87dbc11de161f0f0f8747c163e16ef055b87fd42dd20ac5246b87c54e5ee3c7f0f9982acc116616b30f35877ac554a087d14908310c299e7d77227b5cbdec36e0ae50b729e3dc3ce615b305b5821f440e275770a67913de3af20b8ebc7bc23443ea274770a67875e4171e5b572eeb822cc10fa1e6b27bbdf5dc188577778e4e98ddc11ba14dd058b878dc2c7e1e770ffa85ba48a6d6377a2d687cfcbaed7d77ac3b8204abaef1e9f2abb5b5de40e274770fa85d5de9f724876aabbdb1dc122a16e90e5b8525c2d6e0b37063b859dc174e17a7156087b6c2bb60bdb0f0d82c6c29360a2705a39a55cd94a08a72635826843fc661b7339583114296d6c77a05b8303cd0ed74778aa48d3043f22087d139099d5ab0ef4fb9119c5a1de3dce47b6a43bc204c18e62e1d045985ff480c17fb78e4e82d1c3c4e6ca526358798c74461fe2a3dbde75c393a5097225d82c6c98d61e272d2b94d5c134264970e5b831dc2cee0ba730db87e14188a1e45365287f8c296e7097045b586de916e15e51b0282bcc3de608b30b598782c3cd60ab3043e96adee70e5724b55bc75241826086d063687f9c13ae1d0f0bcf82dfc3efe083f0fdb87fd4158a1d1d06239435c2c8d48b7a85b9c2de2dd21db6a85bd02dc2dce5336a05bc30043a921d8105c0824c42a621dc9041b878dc3eae14970ffa82b1440fe1648a99bc7b9c3d3e1c9d06099b8dc29ba16930b1f879dc3fea45378562976e4144e1e270f0d82c6c2c361647215d9f8de293a1ced26dc5b8def86e09f70f0f85bbc156e1ff505629235cb14e52373b6b82e3aa46f1d790a679bb5cd1ad7c378edb82b148b5a0c010e4e9f75c3fd20819060c8523c3fee76d7376b9a35c3aee08d10fa885ddc2c220b910ebc96f5c3b720be50b329175ab7af09bb0add8786c2a360c4704ed82c9cc98d7dd78f9f9f45abbaf1deb0bf585acc2b660ab304f99935a8baf6cd732305e75e2b6e59d785629f45ad3af09eb0ef5822cc2d660c0b0f0582acc10fa7e16b76bc31ccdb8e59c6bb6bd735c554a09eb0ef585fac116616b30ad9831cc156609f304689935c3ea15cd7843e9f11ad9af1ced38438527476221e38b26bc20042a921d1104888a6fad1af5f570fa85235e11f61cfb286bc786c1636161b215d9a55abeaf15491a6087e4410fa350333abc8fa4718209c8bdabc82fc13915b57846887d443a22091116df54d5e2bee1f6f062f8797c393e16b7324b9695aeaaf097705d68777acaaf1d490aed8591cf976149cb4abc301ca97549578bb687954293a1fb51e128591afcaf1d491b5f952ec163615db0b23822748caf17ed0ff69361ab4af) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cb304d987ccc3f66170b0b458562c2c96172b04258742d0701fb8184008204c3ffe09a364c08746419021df1042c82f542d0a22690fa682b4c3d4a0becc1c0c2d44f94a0b1b0e6dbc404a5fe1f45046bbf20429b208010bd789ac595021ecf236c8227413dac9810e8c832043be20bd50fa6726062f3278e0c4c0c5314bb8e2c010e938229c3c36149b046d82f6cc32dfe81858a87f94142a1e15046bbb20439b60b1b35078d9843cda968185bc85de43d9e0c4f05ef87ff417061f0335688230c124a2998e540c20042a9209a30b5282664f80216851240826a417820c50fe40c7864b67e78e10bcc823e3d90309490f2485cc43ee28f015f8082cbc15866e090a75873ac11661cb30ac58592c10961d2b04d5829ad410208f904d1b04045df616a53b8b682062ff20bf9058c82894fd59bf01843885ec488e61e1b0f7d87fec9ce58f018600829d4d41e44bb2deb82c6c3ab61f5b0bfd8301d46020b2f1d409865c8b823cff0eed82a843e421f1b25b999a7c2b69a3018400830043ffe0af905619b82429d61ceb0459872cc3e66084b0e95826ac8ce617710bc0830a42b820aa10640856d43a321d950ffc85a342c4a0b6cf880d4bfcbe2db101858a82854c75d91018f99b840611661e0b379570406184a1e190ffc7f8063ffe16e76b00a38049b86082d0506821fb1c034b2f207f8e18469d1d6018fff82cfc1002154921ff826843dd2c2010518878c4d58641f30b6b853accae616a304598210c2e56093d0ba670806a7fe4b2f35909325c29d60aeb0b7587bac81fe08b30b59826cc2b661f330ab58572c39e608432abca800413c20b570e738527c17ee175f0e778737c3dbe15df35cb9ed1b40036fff2fff85e9c292e77feafffc8024bc2d6fff8a6f9cffc136d77ff8f5b82cdc156e0a770f3b87edc2b6e4bffb5cb92c5ae7ff200929b554ffe9b8609e12e9550ffe3dce14d7367f91d047e426b2f2597907cc9b86082d2e958243c173e0a7f0fdf879fc2fde16e905a899bfc162a68bf28cf87f7acdff7ca5058d8746c39b60c07297f9ad7c957d52ff8a8a8b004670a1e492a1c8749ad9ff1e9f0607936fc3dd250feb27fc7524182615db0b238ab0410da0c6d0e8e543fe13de14bf23bf503fe102614eb05759bdfe116616b304f5855acceff7027042151dfeb6fe1f3f22bf56dfe3a920c130436831b43f7e1dcf058e952bc188e1e470f278786c3e36161b3cb0515fe50820b1b0e8d8301ca8fe4dc32597853ac15d616eb045985acc13661f330ab58572c1886727f1600949fcc2166c7eb93fd50243d9d527f8f67989feb83e4431243090cbca0716c7f8baf85d5cf7b21fdeaa3fc78d4df7e687f16009577c17bd687f8e9395b1c3c3615cf0b678596ca95e5ca504c75befeaf7e2c012b6387b3aaf7f73bf062182ff411ae46f90e96996fcba5573bf8ab5995cc2d6616d705759acbccb7e17b6a6dfc2de45df654af0ae7596fe9e2e1f450a6287b3c8862149d0f369eafc12d665733ab9872cc3e5e1feb0561998bcab2e14e524395eafe18860bfd337d854fa957f173923a08fc84965e082d399f87f7cd58668bf278b87d14298a086f0f97962fe3d46537ab45fcfbfc3ffa0c430f35825ac2ad608b30e5985acc3fd61db30a85993ec118609252da856cfe15860c250f0c877e2e67f0c010ea4968fc3c2a7d3fb641904fc121216090bc09a88410521edb04ed8786c2a3608db0bad82fec8ce60948a09fc304c3c922205046d8736c2fda1e1b058d8264c3db6417aad1fd3c5c50821f450a6282c6c168e5c3f2a1f82f7ab87f0c010e4e87ed48d7617b4aa1fd60fc1886394105fe956cab07f1c9d0f35825ac2ad608b30e5985acc3f56150b3f4182004393a0add0eee9f61c2e0615b50ecc87b5416b21f3d062087a8c29460a2f2ad98e8a412da634aaaefc29d411ae5a9f04f78752418261eef28cf9bb7c2c366b970f0d821b4e7a16edfbdaf99d7c81be5cdf228f9fc7cbe2e0a4f0fa2853143f5e172f1d60826643c324a5eae6fc75241826086d0b3685afc293a1e5506238291c3c36151b0aa38541ce0826bd0a06fc75241826679f3f8f97c5c139e0c152e0f59d7e3f6e7f1f05db5ed7e3a1a1db735afc72749f3e47412597820b4e4be6a0f2507912ecbe2e0b1b0fa2853143e0e098704869697c145e1f2f04cc9067c75821cdd0f3582554116617030ada87eac3d461ed50f9e5697ea6f61ea30bd75297e5d2278e0b92fc30043a921c9d0609821b414da1fbf0a4e8311c3c8e1e1b0f8d85a1c2a8e155b394b9248c833e16910e6e85e0412aa1fd50ada53e7e3a920c1335cf99e7e10da1dcf0a4e8989490c16b9fa28f97c5c182a1f450a629707c3e9e174f04c782b0c3c32462f0612879ac12d655970459872cc2ffa49faa8cfc28543c2a73eea0cfc3004393a76810e5e852f42aaa51c50ee659a7e39762d70a34fc7d6417327b5cad4fdca7ce13e09ef35cb5ca7e3a920c130436859b43fde149d2b8f8311c148e16bf0f0d8546c3caa15470a839c10429e9709fb38f85b14fe3e571f0ef75fc7e2eda149d06238786c2a8e7196ab8fc74b4e83d671f8609912ece32e711f0af79147c149e651f04e782de4be5248612b639707c1326748718585947e59fa672ea28fc75242b22177924919071cf83d711f8e969d87aa23f174b0465822cc2d661f3304798542cbc2d761f85a8855241026741f04e2877141592501f0f0a83054b83e57ef04675f07e8fde30b0ae0fd2184ff22663918585d07ed65e4ee7264b853ac3dd608b30ad987ccc39e6436ea80fc5524102609c50ee282b24afde08cf3bf7c2de4d5b157efadf785e84fb0d47ef8ae4998e468515befbec3879843b323f3ab9f7c5a7c10261f3f3e778290c2c860917061b85dfcd72e6a0f2507912ec16364c6b0ead8736c180e0bff38cb878cc3a8a14e30edf853ac2dd61eeb0459826cc2b661f3305798742c39e6436f31d7859daf9df16e7046b8204cbade1f7d047e875fc2f066b9735079283c89761e6b0ab582c6c98d608b30b598756c39b6) (ReplayFast.packedGroup 6 0xe6118400ad044292a1c95054a8267c113e1d9f7e08875a440120af30b79822cc396616cb0f9582eac296a1e8926dd7f0462ec215490a5a85b2c2b9608b304d982bcc29e67316da08e50450821d4118afa91b9b282317610faf7904610020c810fc0bfe830823abe16bf07e04611661cb30bb985bcce7fde811cea08300350232471148185acc3de620090bc487e249a4ea011928187ccb802315e51552827ac3bd617eb045985acc2b66177305598f6c413e69e40ebf0f9f858e82093ef3f0c7d7c127ef8210eb485da47c4299c1101db78842a7dabe18400828043f02dce10faf6cf86162a2c013c5382f43c7c3aba10bb488c0b87c30c010ea4872746d7e223f2ddd8a6942f0208a90ee8852842b6a17b540f0877742a8e34750b6a6178615e608f30a8597ffbb3c315e51552827ac3bd608b30b5985dcc3c160ab32f0b647868db209510a4e9d69c2fa181e18ed6910ebfdc34c6b394b6fb8735c26bd0ef70c5db4293a0c470b238786c1636161b0aa38301c962e7196f370c31a41051a6e18abe826d38dc30c010e4e87a0c164e46292b6366b862a0eeae199108527355c30ab111b4acb8315c329031a818a9a365c316e304619ab444cd1e2e18f569425cd72e0b1b258b8301cfe3ddce18f1ab3384554aafa104f573386100215490409be984162a0a150f0a82de42ef298e16dd08213da2c216cecc70c752418260a7574b087d8df2c295610bb6826b4293a0a470b238791c2a360b1b0f8d831ec3b361e270aad976e596c2e3610fe28533c171e2903048c882fc40121f890b98872c43c5e0a23048272d8618021d49040883044130215e10ee878d863e7e14d70607874fc189e1ecf048c8a40c417e20090fc485cc439626b47051182cbb2ac308010aa48204c149ed16104e77e5873242e92148608bbeb32c309910ee87a5870cc208010aa48204c169e0c2f68b0c2464520622a5046c882fc3c16090b1004822cc396640510bc485a2c39161f310b208ac041392149304d4876644e0186619a7c87b3bf4c3ffa10b99854cc1666bba104f7830043a920c130f4fb718410220c110fe48785c162e0bd13c538264bb8c31f3f0e9fbb18618021d4906098535c297e0c0f0e5f8264dea82ea410e938229c127eee410a9f8786c2936176d0bc0852b42cb60bdb1a5087fb41052099105e8854843fa1ffa18f9f87b9d4f4220090579abe8611661e0b0b65bde86100208d90fac82d042e7a14b4d3d0c535c3a7e09ef4dd0aee8617bedba18afa9079b37430a750f4fa8e83574308010aa48a40c2f121f890e78855043e627b56d1d0c2004180215490ea4852fc181e96a10f67b06843ec69921049f85db4135a6b970a4ea06842f020c470f23854843c361f1b0f6d8556c52060bd10fc4826442a821f310414882fca8c1c1a19e3c872fb03431d490a4e891a4188e1e470f0d87c6c3db6155b7b50c5f443fa21e511c8465a862e72eca1393f91b448db20b1b0e8d989fc90c2165b0f0d87b6da542093f04d6bfc83a5430ab1062ab64843f12a3410a79854fc136615cb4e50c27542969eca1c650824fdea82da20c650c30043a921d0d0bb6bfc84135a6b972deb852742f020c470f2382c842a421e1b0f8d87b6c1176155b05e88564413220ad90414829943b71ff21ee90830043a921cbf0f67824fddc82176d0bc0825443a42172141909382415c6153f0451852b4d41e149d058d8311c3c8e09870f0d87c6c179a1edb0aad87fb472120bd0c190c200446d215412d0877486397e1ecf049fbb904c4fe14ad0a9f9382429d61eeb11b4822cc2b661f330579873cd3c81d921faa0872fb32439ec17490c5da440120af30f79822cc2d6617730b65854ac3d560ab30f15b7083fc431ced063a8a893bc4308010640be0842de21d69100482bcc2de61ef30459872cc2d6616cb0f9582eadfa823db0ed10c200568421769100482bcc3de608b30b5985dcc3c1616cb0a9587aac15661e2b5f60b708610261fff05588315417123a030f068a00b684308017c108280415621f890bb9822cc9fd5f8218400af705df8217730fb9853cc11661cb304d987ccc14161d0b0ae58320411b21f5924d182484113208550a5a7bf06100215490fc485e242d6214b11ffea67049fd60c811f10822cc3d6615a904b98302c3c161d4b0ba5854ac13661de5046c824ac2a4a08990f0685b0c10aa3018dee0c5525a3821f890bc4852c533824feb1f10822cc2b521e0b0ba5879ac3bca08d90eec82494e88e0b82cce0c20042a921621047887d641392301d0f0574706100217730a79822cc13661f330e85afb061902dec18fcc87d633d830801050082ac418aa215d0fc485dcc3ee608f30a79822cc396616b304d987ecc2e16168b0b15827ac39161d2b04d587dac2ad615cb0a5abf30429b2093d12fc7f3062a9208130fff827543c1aa4c1049e82a34291a0c5105c18764c16920b6cd260c552410261e0d054e824f42e7a0a8d0a4682e0c3b2648510ae1824a43e323880c860c2ac412324050d060c7ccc156608b30b5985dcc3de673fecfa0c20042a920b8334ed879ac2ad608b30b5987ccc15e608f349a071d06100215490af28aa9413d61deb0bf5822cc2d6615b30bb982acc13e693418fc4af9042f11a3418ea48304c155a4fe0fea0c57549b76170d0a5a675062bc2178118c08566b9a83516b248388023ea8308010aa4ac5042dc614eb0f7588da4116615b30558852c43e660af30e79832041392200916066c5061002154904619ab44569226691bf88e9257c830ab10a5889e233c834d270bc47b906d72eae41c72093825b4818e418a7587bac46d208b30ad987ccc15e61cf3100485e249a4eda41849f852b42a7dea41a704853ac3dd623690459856cc3e660af30e799349c4091c2418409b11042dc634890a618524cf2a21deb0bf5822cc2d6615b30bb982acc13e650a6d220d26b42dc5c4418a7587baccf4208b30ad9875a43e661cf32b987210740821d1b35cb82c6c6cc21e6d4b409f2934083fe8144c082cbcdc1214eb0e7585bac1166))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x743935cb66dc63a920c470f238786c3e361edb0aada6584105193718b7387b9c29ae8370e1b8c2b142c91837184bc874fc3ddea970eeb8c300413221ced0a4e8791d71221f1b0fa08556c2f02152105e8695c617c60c592123615c6393a17ed063187b342fc61cbd21626a5c700e20c330b0a85454162a17330a9982ccd4ce209a104f78303d3ce21e9f7738679c63e7ee670f738c75243a4e08a718fc8786c2936165b05edbda83cce314bf1600699c611ae1e9f4538827bc297e0c130f9f872fc181ee87104c9629c675220c1304f7b91c43e7e1db70a5fa2f441326d5117520bb1842eda1d270b98854fc2d221e1b0a5685f6c39523d60f238e11c4181e7b46e238c7ec43951847186098746c163617270a5f959e3d0e31d2704538c7e4e4fe1e1b0a4d8d3e42cb608db05ed90a9c3b6d8071f758826853d62c3b1062b827dc11de176104308a7fc156e1f330a5982acc11661cb30b598782c3cd608730f45877ac554a2b490f8f82b15f3a20b790bbc8533d0f220b8ee1d8c7a7c3e7e08d70607852fcd72e6a0f058d8736c2ec2156104308a7fc29660ab30e5985acc10d61deb15528ad24397ef2b10edb88fa4158a1d353a3d82854b95e27310a9f85a44408217030bd787665ff219eb1e9c8bc143dd63fc31046bb22c4391209ef3a1c87a7c181e1cbf0f9f852fc158a6b973507a12c4f68e0b1b79588756c39b6d2b0f958c7b3c16f2527ee958c72fc158a47bb04a4824fce8f60a150bbc972bc4e620c4f0a9f85a441322d0b1102085dc42f5e0af91373692c6f68e7ee4e258d76e42ffd84b185138789c3c360b1b0b0d8591cf68e7e36e458c27bc3d3eff3169c8876dba1630c55048c82364161615b30ee5a7283fe63e7310af28aa9413d61deb045985acc2ee61e0b05599785c3b6d973191528a3cbce63ad310f0a82de4181e1db75688872fc3e7e14bf0f678a40c6a068ae1100485cc5f0421789049fa80442eda6b4705119dc9c165d9d3196908b2c454c1ad31860087524181e1f3f0edb852fd5a226b97651885e042b82e4110f99852cc1566203b0459872cc2d661e0b0e6585b2c16e61ef30fac823644012f821049f85db50342149d0a908311c3c8e1e1b0f8d87b6c2ab60bd104c88564410520c4f055485e642a32080904ea8b72394630c010b48b08c43e82a2310bb6ae2442939a231ed10824fb84631fd11afca0683f8631f630f198ad258ba209ef461887a7de8618c31e9c8a3543e8630c0f73e882de42ef208d745e885db4293a0c4705238786c2a36161b0a838721c2d8e95d10edb8200418021c9d56888d3e5aa220c810fe785cc42b8217810b488235475d21ef50bee8b2c3afa31571046a82933cfa3abd17de8852742edacbd0fde8c311c3c8e1e1b0f8d8556df921abd1d9e8b2f4611ae8bd18edbbd504127db3d18bb685274188e0a470f0d8546c2c361c87046b830052ba21f3f0edbba905c822153f0ae0b32442f0195d18f3b999e42e62d510e2e8c722413def1d0fce8d629dd3a208fb18c09ed1bd3a358a7047d873ec8d4e0afaf8e8c7cfd65a215ad0bb685274188e0a470b238786c2a360b1b0b0d87b6c2a0e1c870b638736d0da20c0f3da39129c3c2a14bf40d061b4618021c9d0b4a826542b2a1e5d0a7a873d42f1a159116586cb4789a2ad516168854fc11aeed50e168d955c16361d1b046b87a7d92a216e3049f82b0c181e7b470a5f82cbd034214c50e7699f2b89a30a150f0a82de42ef2eb510b569955c16361d1b0e6d874ec14f608d764a885b8c3e861e9f77a882b0c2c1e0bbf3da3972bbdea30c010e4eb5d443fd20a190f02823dbaea31c9d06099ed1cb95e09490ba185974155e0871054c87813d6a308010aa4acd4414621e315bc86cd4792a20ae30b71b0d442d460abee1a8c204c9c1208c30ae78593c454a2578f6a8f25449c11ad51c6a885b9d77418d51853ab5544e8721db6eaa8cad24b44efe51040085525b2a20a310f18a3e43b2a3c9512704876dc2d5a153ee4a8c20042dd6a15104d9832043a1615cb7bd0685462dd609b30e85b7b03fca308010aa48204c3ffe1d010b00824043e921cc905d3856b42d5a09e70ef3995cc9c1214eb0e7582bac2dd608b30e5985acc13661d730ac585cac10961d2b04d5829ac101608cb0e858572c29d208d90fac82a7413aa16a30a9e85e64296a0b832e2882fc4f3761f4d058685c34700aa081050985b4cfb2e1de4f828c5b9d20a217ad0edb64147d722bf910f19824dc948a2aa4ffc8c5e8c3e79bf91e3c8820042a920a310f18824dd1f2308970b56ade462dae4e090a75822cc2e5679bae3c8d9be4397d87918b8187664170621c904ec9e383d7231cb70b8f85ab43c660bef372893823a7231c890f77a8e43c7231ef1044268e46101efd90e1c8c2de49d420b76fec8c5cfc2dce08136d4882174148616430f21830dc13be819105ff826b4155a1dbf0b3f85d841002a0c168c8832042de215d50ba685cadf0221f2ae8c8c2ac418aa0a8d2d838b9a42a5581918400855243c6669bd14a4853ac3dd623690459856cc3e660af30e79880242f124d270b3f852b57c821dbeed48e94458e221f5ef548c30043a920c130b0d87b6c14761d27764885e04105209930e8488483f92317d10fe885a441322ec91860096f643a91cc918600875242d221f410ba0bdc4571221f1d0ff685fb531220828dc48c311c6b520a46cc48c304d01221e1b0b038749c18ea09930e7a852943a0e1ca90f8d830eb01230c130bed8241dfc421ca90f03852943e361f2704c97dc463db61ddb0f0d87c6c120e1e0714d871c47a6221fa104b08235c2d3e0801064082acc2d661deb15528ad24397dd311846b85a7d5a22fd110e5fbd5056a21fd118f19b1d05802217bf0a56825fb5a230801050087e05b9c1f511f1f0aa0436a231e3357207544646d20ae30f1e899a34a2308010aa48204c3ec609ad0556b984418620a310f1885d2429921d570e6b85b5c76fa6a7b333d85dcc3ee615f50459872cc2e561dab0e95936ec126a148d109482e4c1519) (ReplayFast.packedGroup 6 0xff290fc485e2411621cb14ce0832047c421f3304d4856a41166293eff94c5dcc29e608b304d987ccc3a166ca2e794c204c8a2e7bc7170e6dca63cd60b6b0459856cc3ce65b56e394c3004393a16950f4a856d4293d9b298f0c8236480a220bf0f05872c41166d1c10f999429bc65399c1064068ca616a2ed090607bf4a611ae08bf0f4fa44a33a531d4904f0856d4644a1ffb04038301c140e1e150bbc8786c2a360b1b0f8d87b6c3a4e179b04ad8591c6cc20adb044e825242e5229a4c894f7d243f0a1e15060a87d7c141a9ec90b9f87bbd7451ee2986008304c8db291e10a4e822742f021f6d05aa88fe4132676810bf6858d374538bc904bcb28a413c21db6d514c542cde55ca29be529462416361d1b0ead8736d3792793915a4b10243b6e14c505978752418268fc90a9fa40a43d9e46d90a4e822742fda1fed04c98564c15da1f6d24f09bf841052093f0f6d8786c2cb659397e408313b20530801060085ce4133278e10e8c8786419020c4f0ae09dc04c6821780c7e4db82429d608b30b2585cac3b56fb80d3e4e962462f1c7c985fe85894dfe9fbc98562872fb779314b70462825db3793568f0edb7af261802c2315584a068317931c8904bcb1724f94a0b1b0e8d8301c168ef5c90e5f9414456924f2b70e48200570121d195f607d726118a4c6b2c3d970fc2a7e573b049f7172613424b170e8d9f58416365bbb68e4854fd9a82b1c90462872fb6393573b0fd7747265692c1c970e4d251d88125806e0e4f1104dc12153eff64c5274113a1f6d166267b263c66176504f2857942e7ea2c90b8f82b14118a1cb70f57a6b2413424b1728b59f58417dd9ac9be5282c6c3a360c0705a3931acb0f65c3f0af79fb6c17dda2c99552827ac2bd61deb05f5822cc396616b304d985dcc3c16152b0f458792c15661e2b0445b6785d19209a104f087d64f7ce08d8f464df29416361d1b0b4d82d1c8272cb890fa2853143ade16af37959e85c2f320b58efa4e4c2412f2a0497ba487d7c141a481afba4fc524146616330bb2857943dde08130b9f8524c13d615eb0ef5822cc396616b30bb98782c3d160ab361a487b3c16f2b848e1a4c7d7c10020a0d2ef38dafca9767d170bbc82c6c3f36095b0aed8591c2e4e6a0f1b308227587c21f810640ba524a22e3e02f4a4c20042f8216210bc4a5cc3e29308135c2482de42ef2be49044985b7c780af40951846f927789209f50f7787b3c3ebe36bf3f2b952ed46120b1b350782f7c2a7e0c4f0ffea76257b12f51105c193cac3e061f3305598fbac116616b30ab2856943e72148b0f79877ac5a5dbc498aa48204da89209c50ee282b2429de08cf2bf7a8c23a8931ecf0faf82834fcaea3090a9f8b3f5ea21b849aef387d7bb0931d493c929a92c11b61e1b0f6d828ec10520a650aa887fb56011a0498faf82835fb1209a104f092c5c3a367d61058d96eedf71208130fbe823f4112615ff04df831dc3c669f40fdc4c7bbd9712f3890edb9f345ea22097ee5c4c78cdb3c20976f9c4c76dc3d9e153f049f82de4ae7632910fd29bc83fb131eef6ac46f6261856ad890515676263cd6156b56c4c22cc2d661f330a85ad6269e563e02eac4f96252b131e330e5f7962733121cbed2c4c204c3ffa0bfd0a6c8524c3b324dc0ccc4c5cfc5692b889040083004393aec8954449dfbc3e6e16cf2795912ecd72e4a0f6f709a83c139e0b1b557085a6c180e0c810ae085e042aaa16913b408737417baa15104e085cc565c1ea898e4e822742b9a1ecd06238291c2e120b090e5e85ad43c36151b1ec2873742c0e150718d87b22639125dc76a4482f7b19135bbb058d8746cc6f5d489b5cbb7b84d41e0b1b0ead8736c180eb100dc44efc25d11277ef0f677a2279112a889be68876db91131c892ee385de4189e1ffd16c48230c2986093f0597b4c24b775bf098b71853ac15d616eb0f75822cc2d6609b30ad982bcc2ad61d0b0e7997ffdd6120b790bbc87b3c52de0c4ef584d7c5c3b6dab098e7687dd42d2230b13d97856d3a6130a71315364c262a8a1d45418468c26141a7d170edb60c26397efd099674876dcfa2e1f5ece84dc2742a99ed098f1a822fd9811cd0986069a83b1a132731350785a44eeb9d5098b6c824e32a132c010b998749c2e4e08a705ff8786c1636149b05a28251411b61d1b05ed859dc395ec2f130cb78426393a09633bbd82f8c2fc61cbd362e8773429f20a230486738262d4a8608c704c2d9440121c8519e785bcb2c13096352b89ddeb4c130c0d0ac8b08c30c1309991eeb7e8263a4a778b0f8a9b6ccbc1a630d04328799590126807046d954ac3c361fc6d104c752412b615db0e7d9b81c10521551053293e2c2ba1cc098b9fa90231813a809046c7d0263cd6156b045985acc3e6685e0d204fffc469d1c4098e85826cc2dd66ae0dc04c742cddc209b30a619ea0350137de70fac720263a921e492cd9b9b83601316090ab4740261026150b0b59855ac8ec1c0098e5488b0c3a4dfff18f74b3fc413ea0c0d0b7391b9c17bdcff1f5f885b9da8220bdedbf8c7524391217ad2cd996be4670a2841349582c6c18d21d1b32e57afc618021d49053aa4dc43f0ad1f10ec082e04126215310e9887724179208370f1b8304c3a8a15450622854dc292e1f970b9985eb42c9208db0e6d85b6c3c360b1b0a4d879ec3a4e36610a939b17429da3a552db2747c613de1f3f0e4e8304dade208dd0a6e82a4c162eb6f10b99a3bc42a8a1e76c778c5eb509625db8db78c75142ffdd6f1ee7882c542e6615330599aebc43a8a0b5edd78c30043a920c135e788264c2e4e0b1b0e8db8bc410220c1159f078bc7f9e26d796178ded1c3a8a1e8efe78c303ddce1bcf18ea2823fbb9e31d490609b23c410da0c6d0ff38743c2f3e1f1d06238786c2c36f8f10aa287edbf1e37b470f2287514188a08ff0bd68bc1391e356d90e44879143a8a0c450f7387a7c393aa77157b8825742eba08f70f478d31439edaf71ba1c9a83ce8f60b1b050a89cc42d2220410bd769dc611c20ae10607830042f02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd0ada87f542f02169123cb8270429da1ced118882dc43ba26407139287fb5d512089d0eb18a3e37eb31eef291377d662a2a4c06cfacc545458021d270b938229c3c360b1b0a4d95b9b2eb357257bb4823634eb31d2d049f71d668586093ec3acc746c9b4eaae8ddace8ca4186608150a8a82c54580217330a998749c2e4e08a70f0d82c6c2936165b046d87fec298e1d1b05edaba6413ea9f990abc82fd43beab65963948235c397e173f060787514117ea9590f77a4da352b31eef32288ad25fcb2e1592aba9865d90b1e15984db823a469f2c2414db47f9677f321c893641955d4894e61975474b10248d3e0b2edb2cc268569d20c0f04008552514b20c31051885b2417ae0c37049bb33a599320896c52cff16417fe15ff0b8fad864391208e936bcbd02590d1fc59fa2c8751550b209df34de90aec2cee08e945347d166780a16df0f35855ac857608b30b59831dc3a8a1f3304798542c11d25e16d42cfc1643ebdc8598ed7ae3a42a5df0598aa48204c85761d455fcc87b14138a1cb70474af9a37f331db70474b9da33f33af997684ad3a35f3308d704bc8752567321ef7044782a3c3d1eed0905fbb1b842eeed3190fe885f443a8ae31919c2879243a525638d9ccf96641342dd997eccbb424962eed990eef7f667da124b1704ef77667da124b170b6f7b667da124b173da3853bc136e1d4515a4991455331e599845f8ea44a5fe1eef0edb82d15d332f4091e027a666168a9e98d4ccf866440120af304598782c29d6f4e90fac7866714d25e17057185b8c3c1608b304f5b40233d331eef3e689c9fb5d330813564c8290c2c8617130f89830dc151e095f0f4e8584c17fe08e30a75822cc3e660af36e4cbb4252a1209df258bbd464141a54090b3b820bc401216794534772662af236051e3fbc3a3593308d7464c7326611d2ce68c64cc204dfe321f7d047e8224c111e0a5f0aff8760c3cd6156b045985acc3e660af304798542c16a2ed090b6f92c5dea320c7705a2825e4bffdff1984bca94643ddecf1976849221d69d1cf19d18c87a3dda120bf70506b1b842eee3f21139091d05a6321d45277399144bffe4b2f522082cdc2c1e4bd9047b74c6613c21d45718cdf344166da319f68c92c5d98121ddf3da3826dcdaf28b68f68ced4643912ed094a0cbd466141af100da8cc76dc397e0b4545b479466117a0c82d28cef8643dee176f0b8fb2464396e08e905a2aada522d1c919d08c82524d90661972253adba42e627072d08cc2684857614ef0ea2a7ba37c339c1953f4a58643d3ec2197d0ca7fa4c79eb61984bb90aec3bbd96198f4fb08650c321e355a0c618672832fa19b5e3bf5a4f44e36055cf4afba4116609cb3afc827ac2d66156b06219c114397dc219847485514c79e6f2f7a04aa1a3383309a17574ac0643ac2c8194a0cad066e61ec36921176506617ee09b70eef9b20caaea61972253876bc2a5e08df0422bf80390333621254296514397db0198600872742d2a1e95054f82d7d1fd2149f1b109651495099fe985fb95fdcc79e1e8ee7f4faba54fd18fe98ffa9d03befd308010f9987ecc15e68c69064069fa6a44e8be90af28aa9413d617eb0459856cc18e609f3228b62fa610269d691b02b4fa615e609f32fbd822cc2b661e6b0bf590ce37bd317990442852142f4617f0d6f4c752411b614db0e6d8786c2a360b1b0f6d8761c39f6fa0904147e7a615ca99e8dcf4c31cc2d96bee8ccf4daf1d7dd216cb0f658772cebf208b30e59856cc14160b0b054e854f4fe29fee9849e8210b7dd30ab557b4872d33dd3fd6964a8b05a415c5cee98bb695bec89c2149cdb74c5914128a1eaf1d40858bb4dd31f33055999a14116616b30f35877acfaedeae9a9138f1fb55d31d490b0d9ca045bd21e1b05349920b25d30b6130a78d814858e6ed73b6b9a75c5549dce98a62a32241292bf010f24733a63cae42bb0eab7d3a6167a0ae2da74c3004393a1e830b4a87a543cba0b5d53708527b71d3c409234f763a61412086504c27a3a7c20209ead474dd5cc3f5ec84104377c3a629d61ceb0575822cc396616b30f9982bcc14d60a730ab59145cb6ae9768d7b4c200411a282690fa87dda6100208d1276787d432ed30803062179da7e812d9e16434ae2a4569264511a7ca6da69a5681a90fc46ada62e96532f7cb462da656926b2132289325cbffd936995a48f1fbc6d35a57225d931ab86d345ad0faf60da681160800feb4dd8143e65bd6985fb87fd43fed9d6984099489d8ad208b30639879ac8a2e0c4304f997dec17fa3508e2b4c2bcc13d6cf28fcb4c5d2c119614cb045985acc13661f330479859cc2f12de690fc4645a62a92081304e2899fb82d31e3d059e9eb2c1085be69a88f87793bcd30801046887d442c823258e734c2d14c8a21d88fb34c73ec2c8e3661044e8752418266317194887f4cb641ba69858d8789c3fc617e3061187f0c7a998a698a7585bac3dd608b304d9856cc3e661d0b2f97609a612826526fe34f840415e5bc698f19903fc965d9c698fd285e143e2a21e10f3d631a62a9209c90f088a8fba8d315490fc485e24296208f104e482bcc116614eb0571878f46fe1a869dc54a1ea390d31df55c54a1ea452068ae10bc4a7ea448e216b30539a80441002a2a9719467ea6100215490aa0859043e6208d9105f827242a1609a90b59829cc2ea187a98400855241026f9a90bb987dcc11e614f30459872cc2d6609b30f9987ecc14d60a7304658742c11b21f5942d4828043c822405048c85d442a7a165105c182ea4100608530ef2616a6d2d60800fcd4c20043f12178940d487ccc156608b30b598302c3c161ef3046cb5aa42a82bdc132f3606a610025e170f058542c116616b30579829cdad52a2a90558b8ca3ad5308010aa487e242f12dca9045987cccbffe090b0a85872cc2d6615730539a8aa413921db104d4859042ea1a2a984008552414521f31192c85d43b95308010aa4831cc12e61e0b2fff823643eb214b30aa08588439661db1043982d24767db8a98400855253652) (ReplayFast.packedGroup 6 0x155d0e5e87734179a090d0bf685f0c3d1a38f8f942f8a1417c61fed31628789bc50b1d4905f18289c3c4e1e1b058d87b6c3a4e16470414a8d04293a08ed0adf6d216f24a6a4aea42ca7fcae8d94858e96af1a3c90b0b1b0e63855f3890beae10e4361216b3ae0b510fafb4415da1198858600875242c361edb223d622164a0a4b08f842c72743d06e518e842c2894116209892dcb82fe3810b08d76382602162a7a093d0fac822d43c16090b0a8582e5411661cb30b59827ac1596156b3be38310b8e0bbef90f77bec16117e1f5f0b9fb2c13360b17336faca7d649b85cb05d2fcba4143ec6e3050edb74c16db0eb2b8c982e44053209e305ca8283034d72e6a0f058d8736d9a0a81a14f7c85db49b85cd05850a87854b95e094967749370b2a0b53d973029809c298a0bdf29138a7fc165e9905ae439aa3bd20b960504fabb814142a1e150edbb441755d21cbf367d94f64d41e0b1b049f8736c3f9a5caf0a9f7b8163b6efbc96702edfc4c04d8e058e929e81ca5f60c63240365817740ae6059781a98167e4229ff0bbc99cbc189dba05c9028fc8453fe1db736c3acae4397e0bdf05629d1eba40ba2050bdb64816397ec2050edb688163f9a0bb6e102c2b14c04e59b33a3dadfc470c252270f678a7fdf5f20c4f63fcb6125700a88050b938229c1636149b33736e01639b6ade9058d82cbd44125c873edc6201618021e4904a4829c418e20b2f2e438210c3a06a209058d8746c894e65b90bc087b6c13b61e1b0a8d8311c2b761f872dd99ff038ff30c010609a27e4127e0b1b0fe68746c3ab61cdb0f838261c3c4e153f0f2482524121a6c832f7a989950ae21771059787b6c13260ac104609721c3c3608a5062182aec9d0da5f98a8a85ccdd3f27c0704bb859353eb245c2f4fcc24b4127e9f590edb627e63a9215db0a5d876ec39f60b870b238771cc7660828ff7cc76442ba1bef9845fa50456df19ef9860994625f7a281a1044e853b45989b6f9f37c87d7c165a1cbef37cc7d8c2e661eef6d7c61be63f4a9608fd7cc7ff4df0e0c42ed7ce3de413ea173f0faf858b42a6a92f929ec9ae5de56192f9cec4ad3e46a062008e17cc3005c2120b090b8485e042d22c2310ff282854c2c20af9123f6d3e63b321f590f058542c116616b30b8185c2c2d161fab0475827ac11960b830f9ea83e43f461da526e0898243bc9a0f98409826642d4a1de567bc8524ce0c21f03130482e0b9ef30925199f63de63ebe152d53bc88024ee0ee179057969de62e7eb37943bcc23643eb208010a9e85cf43f326c853afc822d416820c80d9bcc782c1216150b0e8582c2c11661cb30b59826cc2b660b4b04f582b2c1196156b0a798772c188608431490b05e410020813054e824f4160674473be3822d410a61d410ef28fa842f49d1798f999b215c2f308b30a9e8a7e382f308010aa48204c920ee8e93f839bcac1216150b0e8582c2c396616b304d9856cc2be60acb0465855ac29e61dcb062182a74127a74473be3822d410a61f930ea0825047d423784e13cf382412dd82798400855256f720b1b0bdd829ec3c4e4a877bdca81e412de1cf90e5782e65bf720c810a5982acc396616b30f2587bcc4012b0790b44822c4f1b9b07984c482fe429e20a251e60681e6393a0a230e92bfee654c20bdd320377ee62c321d190e578288cffa9cfb985cc82bc4fa89f7b98fd29391b6f7315db0b9382a9c134e4c572fe39d01b0f731e3578dc8ea44141aabb8cddcc749456227fb6d5dced6e43c2a1cbf2cebb0ee3677358072795828bdc77308d96c5c87d6387737ca5058d8746c180e0b472635961ec3b6e093f2e1f830b42a7db5b98e5f9675cfcae6957058d96eec3b6ef9b98a9f830b4127dd9b9fb3482c6cd2ae1cbed4dcc5b5c185a1cd6c4dcc2c6cd2adf1b98fb1825e52371d1b9e9f48204b2373173f045f8235dc5721515058a8b0043a4e17270f0d82c6c11b61d1b7d5c827d43ddeee717a8c9c9fc17bedc390edb7eae735720a0d773882f7b35730a0d0f77bd464e4fe1db74ec4acae61886394105fe90d0bc573f5390506bb2e385731d490fb68248c2e3a1d050ff68dda3d97398b90f16874b43dde093f0a9f96eedc5c27d61058d82f7c39b617fb0603b08e3b17341a30400662e71e725bbb717082c6c3a361cdb0bfd8301c17be1eef5fac876dd2472da394644b73a43c2a0c150597b58e520518f39e76ca1ce43a367d61058d98cacf94a1e1543ac61ce617be83390ffd8301c140e1e1b058d87c6c3db67ca5056d878543dde093f0edb9fb9487fd83398f77824fc3b6e40ff21ffbbb64298a9bc92c5f82cbbea7309f540ec829d5ffb21d0d2ddd82c6c3a361cdb0bfd8301c3ddec239511cb68e52472153f0edbb73a519120b2f0f0a83055ac7290290f99852cc3d6608b30e59826cc29d61e4b0bc5a68e3ac731e0b0a85822cc2d66170b0b45827ac2ad6a7c8ed1cefb643d9d9a39c91c826642d4a09a33c708538c290a1ef90fbc648e63b6e9bc94644688e63c5a153ee11cc59357db21ecf5c1cb70e73b12e4395ac4852cc15661cb30b5987a2c3e161deb53e4790e63c1608b30b8585a2c13d6a7c8dc1cc7ffc3b6e172d776cb73a429560aab0f0a8305537920b2f0459826cc3e661d0b48147ff663a921eef4bec87fec180e1e1b058d87b6c2c8e089d232bb1d632fb3a7d93eb0b1d634fb3a75963ac824fc3b6eeed90f0a83054298a9bc905979462533b208b30f99827ac1836add904858742c396609b30ff582aac2dd6e9d8d6ecc204c182690290f67910c4113a09ed0bf68264c2b26149305518269416061ed2ccecc53acb17de9d9840987ffd8eb2164d0b96876ddddb214c54de482cbd8f925c72c0ece7b65c5c20bdedf6cc2de4ad8eee28cf6cf3b6417bdeed986009f4fc3a91ced9860087274d41e4a0f35cb912ec1636169b0ead8301c3e0e098775e482434142a1e1505bcb5224c656b4d90e6e9da04297a1cbd0aaa877342f021d090f90a6dc4293a14ed0e7687dd446221dd0da6cc3004393a0c130aee827743bba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3978ff72c29f43a8adee5f8dcaed633dcb17332ceb7bb963dd27d61258b73b96d2ae0b1b327f7db96fac29e85258b82c6c180e0b472635970fb0dcb5bbb058d8746c180e0b47258b961eb55cb87b95dac72b9618fade84c572ee9a5e9c9f2e5841095deb65cb080176728552325cbb72927bb9d5dc3ea25dd704687f3962fc61fe33ac39461c45c5ece584e485244135216412bbd7d396c9fe6a0eda72c27bc3a7e2ac163827939615e609f30459856cc3cd617eb0bde93ddb31cb92e97eb4be7a351cb1cbd0ee672396d90679dd2d039d61b61cb1d0d0b73a439613dec0e4f072c29c41446564ce072c7cfdd64a9f595dd2859f5c6cae7650fc2bdd94101ee724fbb2c7e7417ae15ff4b92aed63cecb602745b2822fdce4a08010af4877a417d20af70b478751587218b658fce82f5c2bfebb590f19b5c93c6cb1f6305629b3ecab4e5d1756b287e7417aeed65bb7caf6935acb08015632857a43bd20be9057b8723c3c020b61060685fdc83ce0b355d32bc5943c8a0c450fbbb169429edf165e1c89879cb36649a70f058242c2a16aaa50459872cc2d66094905e5827ac2f661fcb04d5855ac2e620a71155287ddcbf660c43051295d1374cb1fff0b269b20d690a1f2d046d8536c39b614ab0e558786c2a360b1b045985acc3db61ca704f5855ac554acba4d632eed64117e08d70aa48727410261fff0f418a7fc2ac21f330559822cc2d6609730fc5852ac2ed61deb0f9685935e14ac0850b1987394554a15c50464856c50f4a162f05389ad141446094922bd82b6d3b4a1ddd0f8d852f4158e1d7cc3d2dd9ec13866852ddd2c203dde4a1f630562b7694d9f5cba584218310c3a0609fd262b85c74cef6b0250fb68318cb3965360ded2d113c1025dda58b3eb56933b4b08db0b6d8786c293615470e938549ccb0dd5a5ddac85cfc117e1eef54d27169614e26b4505318ea041292e025058d9ec5b534b89a5046ba1a93134b1fff0b269b20d690a1f2d0a6d8736c29561cab0a8d82c6c116616b30e53827ac2ad62aa527bb8a484188638610f678313c5df67126c352e22942dca2aa504f5822cc3c168778d552c752411b614db0e6d85b6c3c36151b058d8526c3db617070aa38749c2d4e179b0a93820a42a1a59cb36d9b129418e2988576489f285fdf1c4a58e4e8304ddd8a65b30e6e9a25c13260863048e8c3b3114bc7057852c7914188a5e4b328b82c6c2f5e0b2f05389ad1412920a6370129ec5bde4be72505eb857fc3c660c7d5dacb5c963a8ac704cb92c78cd8e09e7258409859f5df0abb590f89830dc17fe1d454fc27ac97524ac3251600a2c96eb8e1726f992c204c1486081304a1872bca68e1d4ee192e549418267b470b0d8746cfac21e1b058d87b442fb615db0b93ade14132595258bf69ed1c12361d1b3eb08546c16360ad10b1d8c4856049a925cf1287c3c391e1e0f709285ccc158a8624f092c5a3c3c660c7d0516b6e842feeb0c5446267897ec4a15150562ba0952c4ab9c4fb12e9895904ac6254b12c2ffd408a97c4d312fa0958c4b17334312e2314f68e0ae104708586c12361d1b0b8d8226c3c36151b058d87c6c293608db0f7d8521c188e14c70513858ec2e7615bb04bd8571c104e1ea70aed852ec2e4e5bbb0fdd8221c2e8e0ad104e885435b389e8258affb01152f89c825f81285ccd8e89f025c462b9f13604b1d490aed8591def09e02586098236c29b61cdb0f0d8546c163617070e938721cb776150d04c9824742f86084ccbe2c31f576b1e7c5bda382b8411c2161b048d8746c2e36089b0f0d8546c16361f1b0a4d8236c3df6148706238531c144e163b0b9d856ec12f615c7041387a9c2bb614bb0b9396eec3f7608870ba382b4413a2150d6ce2ae7162cfaef84ece2c7524393a0c13476282125dd8a1cdd056a9ba75518a7b270fc69461cb13a0993048e85f8c18d22950f762c727410465e23062663b163a921c9d0f41b0dc43f620829696285c74d12e425704b4985e4103a17c30b6c85a0cdd3a178d0eeeb0b13a58b1f6d048e9843417ca1568e162c75243d060ae10470875f415aa17e30ff185d8c144614f95462b0dc43f620b8d041485c74293a08656c74879a413a21fb90f2c6a3163a9208496dc26231614ea176d51a26c3161002f74563a2857a43bd20af70b7b87c3c391e1e0f0b47a7d6418fa0a2d04d097b9bee8b165f0ecf8757c18fa0a2d0ea29f12b8e8bfb4504f7a7d63f68b09a149a285b1418ae161f0e8f85fbc3e3e0c7d051698f3dffe193459fb8b811576b1a345d0a282ef57a8a167d79226f51618021d4946a2820441422167d7f22635163e7e0c010e4ea65142d2a1e95047785e7d728a167d0a4f6e5163fea320d04da665162cfad14558a28737cd56e0a7d047f6c517dc8a1f5ee8a2c2fdd7ad209e124ab685162dce1d3f0f73a7913fc8b1ce70f2a87fd464219e4584f7b1913dc8b1ff50a4e8311c2c8e1e1b058d8586c2a8e0c07215d9c65b8c8b0c010e4eb3115f88af245412285a543d2a149f04f0a3fa3e48b1c9d06098550c168615df2bcb87fd5890982458607b5113f88b1c9d0609873f42dfa1edf0ffaafb83988b1e350f9f8203c2d3ed844ea22c30359a12ff85058da068439b61e15677482523b08b14bf0f4f8303d76b2b0455022b0115df09b045856283035ff0a6cfaf022d152c397da045a8a582ffb808b414b0aff60116d0ae2a60ffc2c3034f68e569d0a4e67e163c66fb04f7c2c2d45da12b18504d0aee13ef0b2bf90b8e6de163a920c130e4987db4f62e1fed04148529588e1bb85b07cbae13b70b0a0915fc87e33d70b1eef0f9f8235d2b121cbf0516824b4181e1db73da38746c1636cd850a62b3424a7b20b2f4982a6f239b0b0c13049f854fcb77609f504e882b4470c2d18569828313c3d9e5ec50e4982294d2c235013783a4c14165db1858607a4613a30ba6e96a4264616c1f21f3f4ac4b0213830b09eb7474822cc72061f4eef42c2cb598119e858aed8591c2e4ea340e742c727418261e830f838261c398e1e270bf1857743afa) (ReplayFast.packedGroup 6 0x8ff250782ef555c9b475853ea11d3a8eb1d494db8820a4fa5e14d11ee4611d63a7e169f040787bbc18021c9d63da85a543d2a08e70f2b8555c11de0a5f04af8797416ba97b50f5b82d1412f29bb50acf85db43dd21e833507b9215728997b58e4485ba43a8abdb4e3dac751413de0c0f41da8535da7699bb58e9699144569208012795aab85c76a0c80e9dac5b9c3dd2dee4f1daf51a42ed299c11d2460ed629ae1ee925ff6f6d63b6e1e9f66da87fdc13c2dee4e6dadae5c181e42bb6f726d6d7cb6a0bad0b568537bcb6b09b70e5685edb8b6b0bad0edb616d6101e169f0b73bb42417eae4e553748235c6c0a362149726c6d63ec608d743aa82c6c2bb6083b0a5d87aec2ef61cfb05c38591c3d8e1dc70b9382a9c134edbd505138589c2a4e1e1b0a8d8526c2c360b5b05dd879ec3bf617070b438551c2a760c7b0e4385b6df96a167d0faf60ad62cfa14eefe5ac5b9c13de09790a6b87d7c3dde169f5dac85cfc393a08130609be8d41486164304a1a92c42cee17610a96855143b7e9e356e9a8724c18c617ed0b8eac09411da0aa90f32820cd1e6a1cdd0600baa4415021f814b9a63cd68e9608830584b09e4105d97358e4e87a0c14ba08235baa828d41506098d05e682de43ee20b090f8a825bc39f22c71470485414395ef595684287d6417323e20ee9ac7524393a0c1304c99ec5c3eda1fed262b820a413fa1d535c9a820f41406c2b979926e4d63d0615030bbc87a443e2a1ca90f38825c42d321caf0f1c85b643f4a096f44cabd654188676e7574a678d61826aa350bb69a89c2e3af3250bf69315dafa209930ea98300c1532c2b8fd1afc8d4134217613f72876dbd46b73070edb6a8d61826176d0be198483e46b0c0d0609aa0d413260c630bf685c741002a4b12b6cb45e5892a1f595a1a823b5d5221f8134b56d0d63a921c9d3a39824342b923b0d0ae6add54186a1ebd0f84831941065a83586098724d496256d90ea4a00d41052c035501af12550ef1c035bda39b033006b0c130ff685c74f62e0b530aa9bdf54f68e16090f247df57892a1f59046c87a642c32fbd5418a8258c76d1fbd58bbc94c9daa11dbd58b738535c3dde1f5f04f7859f412f2173f045f85a7d76b20c0d7eea70f563fc66e9d77aa7f756393a0c131c309489c53fee4d50bf182f8c2bbaef55055e822f553aa1db70a96824fc2f8609930bf68a5443ccab024d4eac304c39128ad50bd78542503aa09930fe1afb543c8a0b2ec0eac5fb418ca2950df6ac7524182616530f298254c3f86171d059787fb4b90e0829656a85b643d9eb2b953028aa94b36622a50f68874e4189dcad585bca71a315ab0c130622ba3a4554ab4e56982b4615cc0a7b47057087b443d9e0c4f0b0d9eb9c114a1e1b0b2987f0c127616997cf2793561826166306318258c132617af0622ba3a4554a9b155a72b4c15a30ae6050e44ac394f68e1ecf062794c9c90ae08a5048e9f175deab1c9d0f4187374cca21d7cfbaafa3a53629b75586008318c2fda1ecd0ae682a84146987558e8d8736c2f760a7b0abd87c1c150e098705a38789c12f2087d71aa64d562cfa09def1aac5b9dccaa09a15caa873bc113e09df0b6f853bc16aebb590fff830352612175f63829489c554a4f2b04f58d86c1159b9558b4fbb594117e154904098a7fc2ec208610a59872cc16e61e4b7b2aa39542d8a09c50ae282b24396ef1e50f57831157bd18e55a9138e183ecab0c010ea4824c412921496f32ac30043a921c9d4e2a824c42a620b31052b8255c3fae163705abb0dc4292e15455e2a82b5c950eeec50e6e8598d51c9bc558a96b1d04858d9c55f50aab153d8ab161f4c8a6b156181a09ef4c8a85a7d76b256d906008727410260c134e4a8290c2c8609430f898277c2cee152d0edf92a1d752a1cf904b7b3824105e346b79cabcc941446a9e5153082f8c17ba0c6332038541413260be50ab88749c164e1f270bc08786c2a361f1b047d856ec2b8e1cbb78429f883e72ba0790e57a2655eb2a08d90facaba543e6608b30bb987e2c3cd6084306218740c13fa8278facac20043c16090b0e85822cc396609b30f9982bcc2c96084b0a798802560f2cfb93d83626562eca15e5674aaba543c16090b0e85822cc396609b305798592c109614f37d4a6ba5718120800e74ac7ccc29660ab30459872cc2d6617730fc58792c3de6fa959275ac1e3752b0c0106099391c12c6e1090b8482f9418ca0be30bc085f0c1446217904c9bcc9411da1e910f38b0023392b08010600a6255c21217090bc087e043dded1790640b7b05892b1e0b045982bcc13d62aa5658a66256100215490409a0c542f5ee8e94d8a87b14138a15c50489853bc396e152d0af792a1d40f2162f578ae4404de561e0b0485822cc3966164b042587dad0f4a1cb10b448320417320884cd8acaa95f8d26f2b658ac542c2d66156b06218210c17be1db705fe88024e88d83158f77b45e52a2a158f05d795d1c554a09eb04598782c3cd671e70fac65457d1d22aa5428a9751c189d85158a8585acc2ad64f770627664562f3a16df063baf69576b215450a96879ac2ad609bf045985acc950e1f330a85823643eb2f6150b37a1854ba8e094efb0ac3005c2121709437c85e042f9e1f811238618561002166f503c82e64c5a214aef50ac20043912d8150bce8587c2dbebda55872bc7943cd6156b0b37822cc2d660c450f998542c11b21f592ea38266417322efb04a79ed1c2f9e0c812cd9a38143a3214aeec0ac5a7c18027b470f2482524d4961f710a84824242e62090d0bc0a15c410e208c1254e8303413debb5963829899533ca0a330b1985d9439ca1edb0eed8786c3e36165b055d823ec3976b9e549f285de4114a46810f8a98eb42ba193e58aa48204dfbca15c52bed87abbfbcb08130a49827ac17d6c1857474822cc1366173905178563c175e148b0445878643ffa7ed8fcf2c5de41671b9e584098290ca42599e586099b20c1325a9e58e4e87f0c2e4affb8f8f2c5425c211b1e58ea48749c114e1e1b0a4d8311c17b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9d0b4a87a543d02aff50f5b73f36393a0c130bb685274188e0a470f0d8546c3db616070e9385a9c3fb615070b638729c18ea9d31687a853d42dea09930faa85b4454c21cdd6a3a9461c103a30eccee6c2314398a1f97043eacee5d1d2150b155285acc2ad6d44cd2e6c21f4a44dc5cd8aa48204d759a1ec504e2857143ace1767042b8295c15ee0b6f048f8244c29de1ee96b6687e14158a08c50e62872dc3d5e162f415a85d85da12152d418675b37d21a82b547fabb4242bde162d6686872db759b080f0b73a53343f0a169f6e6687b9c2a8a1ee96966e6fd5459a0b57498468b362cfacc090a6b9a3759a1a1db6ee66c745c2c6e09df0f74a6fd42cfe8ff50aa2b03343b7d94cd8409aad3410ba0a430b218250c3a2e0c370b1b8277c3dd280cd4dfa859fd26aa8ff57684876fc2c5ac0cde686859db019b1549056282314398a167704b7872bd26aa17617acabb4255d2a1f330559822cc2d6617730fc587bcc4012b07940a6b3a53569b169f04ce87d7c2cfa08d75ea68e183269bcd0d4dfa9fd73469b1c895cc6a0d36118af75505d76f53614ea46e729138a7fd7d1a1ee70a6bbd5363dd2854d624a876dd731a08c5379585ebb0a9b0ac56686b613537ea0b79306e7a536c2f6161ad4a6c7b9c3ffeb14d0b9982cfb629b34e904f7a4536141ac14cf0a6efa35f5f22efae0a6c7ba49035814d845898913fc9b08c50e62acee3bc9b1c9d0f1390b14a48e17e2e726dbb5cd1aeca4cfb26c2b14862db64dc48687d8c117ee64d840785a7c12f2864d8f7787a7d749b0c0f5526769363d0614c705139fd33549bc44d5c24729373fea1d61376b823443ea276d7043e820042a92614f68bca5d643c16090b0e85822cc396609b30bd9853cdd5e9d44d84218310c17fa7446d226c5b958e81c44d8f1aac235ff1a16e76c26e8135609a9bf53eb0a4134f68e0bbd64726c1362cfa68dd5dac64137ecd275c75bf868137d46a9f0ce026c303515c9804d9171b4813ff1b1d0d6686ad635571a0c1705eb831dc2cfabb590b16831fc2ec29bf53eb0bd9a4163617bb0abd87c1c130e1e27762a6ae362dce1db70bb08235c2cfabb597ac6a6fd5ecd20b1b0bdd855ec3e0e09870f1392a1d491a9ef90aa2a6253eb1b958d5dac6d6361342e58ceac6c76dd2b1b162d0a9f796362dce998d0b3eaed643b6eb98d8b16ac6d42a7d998dfb3482c6c3a361d5b0bdd855ec3e0e0a8704c382d1c3c4e9f0d7446bba343b6dbe8de9828aa944a0609eaf746c59f5951a4a877246830042edadd710a4eb324563ca0a470bc08546c3a4215070e53a34343dc6ce84e546c7524393a0c130a86b92342edadd710a4ea0114188e17c304118786c39ba1edb0e9385a9c1052dbf504c9820743cca2950f246c235d3119a48d8e4e8258ceef6e1090584bf435c509988d8aa2a80d3d11b0bd7063b858b42cfaec55063f6c23613ea15f57b3482c6c3a361d5b05a38789c2dceef0d4f86c59f576b1ef0d8b9abdc3439127b4767027dc37d46a1d0d538682f7c2eda81a0d386c76dc2c5a153f060094f65bae2176d58f28527599220a470bc08546c3a4215070e53a3434a30ece84c186ebc541001fd0d855e85f0c1446616110bc83194a60dcd0d8e44aefd31a1b0c0106098a985e50a6b47169087d5418c61ef504c9823050fea17253e2e7a437636a0beed486c232c2d66aa28c486f5834181e1cbf7f06b0433221b08010b80b5fd429cdc10d8b4fb5fd43ebdfe0d8f1aa3834910ef669058d8301c398eb4e8c706c2834962e33c97b3475836181e080f5a06b3035841a0b6f042f8597c3abe089f0f19831f412f2b20d301385adb641b0b2d4d7ab6bd42beaa6090e4f70836397e1e336bfa8539c12f21d451fb8adfd3581bc0855dac73036112a149f6bfa82d7b681b1e354c06b4035b01af80d5c0697c5c174df80daf8b825db701b1e337f7276036be2e16b6cc06c7225101a0b5f0506b66e3101b1e330b73b8035a01b0c01500687273c01b169f7ffa680362d2a1e9524438c893ffeb6d79053eb7b93bfeb0a754bba67fd610fae0f4f7fad1c5c393daff58a4f9221d3a518ff58b3e87f354651b7f5e042a8ca3afeb1e3555fa65fd613e6d1b90ad985fac554987f58ea4874a43ae1bbf58ad6ac393b7eb17cd7e7266fd62c9ab1b4f5faf8e4429edabf58fb1878cc18fa080f0ace87ffdb3ea177d060b8585c17ae1fd704478587c14be1d7f04ff853fd6beac9f5063b6d7d62dd20b51768485f34e57ac0457d7ab0c9412f2d724ecfaf27d43ffe0b3f0e9fa27d393eb0b516572627d63ebe70b704f7825e43b6e1ee70a6bb3bd383eb0bd106098596c2ab61e1b0f8d8749c3c8efec8e77ac52fc2dce1e9f637a8303c3e7ebb597d7abbe138deb17cd437ac2d45ffe1faf59600a2c953609daf5c2da85e3b35eb0b2d2b8b7abd765ca0b490514bcb95efd1f2f584b185425d9e9d2f58e4e8258c2a12ecf53da38792591ca08db2db282af4a8f5ecf58e4e8586c12367d650f0d8546c14ba08db0513825ed87aa164906029b17371ebc8f53f838c2fc2f2a1f954042723d6a3f6fee8c47ac204c29566f7f0e55743d62f867c5d61ea783d63beacfe8d07affdd581eb1e2d453493823feeb20090f1682bcc116614eb27046bdd62d660ab3279563dd618021d850ac2872843cb19775e5baaedd536ea1733653a824559dc9bb7585b387dbd86e99b75d53a8757c2e2ec374e5bac5bdc2a1ed375553a85a3ba6eb1733653abd394122a89b8e1baec5d413de8d750fc2875155aea173364ba6b5d6daf216e93757635d7b8eaa575048ab29d554ea08ff6cba695d792eaaa75047f825dc2dd2d975a50782ef576b2958943dc725d6d56e6957058dbd39362eb154504f7ab9d322eb14f304c482bc429e20c8104e487464144a1de50b82857e35cebdc754d3a82454c9fe0b1b0e8d8301c168e1e2725359ca5c177a1cbf0f19a11d334ebca750e5faa9d63c66b474e53ac75241826e369043685274188e16470f0d82c6c2c3615470603bfb83b8eb0c330b8a85ccd68ea) (ReplayFast.packedGroup 6 0x168f0ed6a12b3a0bbe31d0be6b5273c0bb1e150bf2a68b380bb08010fff827d42dcef79d0f8082a5c18ae15d70506b7673ef3b0c0f04f78d3a43dd20a0d06068203db73ad49d77fa8227bb73b17cd0b4f872fc2e661e9f51ce852fc59d2960504e8904e56c99a39d8a5f8b3a42ec2a34d6982bd533bb3b080104408795c146e0937430e85ccc2f9ac5cceacec5a7dafea1e9f5cce8275c16febe9d40ce6e67629aee99ceccec2eb413c2ca6cf4cec7d7de33aa0f50f9fb8673e33b34e90f9fafa756b6aaa9cf0cecd3a58b6aeaed718e606763efef29d0e6f6fa763ffe0b45634e85f9c2a1e179f0abf875fc3efe1cdf7f9687ab5be5a16bee34ec2674101e34e9053e85b9dda3a17cd554ec52fdc639ca9d8e56bbb9594d9f29d8bf387b5c3fde1fff04eba9bb42afdc29d8e4e872fc2e661dad5a4e8237589621e7765368289c630242bada4ec7a7d07d9d49dec4e878d429ae1fff7c4ea1bd42badf89d9a74852fd9c39d89d8b73b4273313b1ee948a6bbb950dca08c50ef395cec13cdd09d846b8303d463a14d70f4f87cfc397e0c130fffb1c74152616ff0b99876b594daed1d0f3b82b148576e94d625871c77d63a83ed768eaec763ffe8b1d0562821dbd63b1fff0abfa0fb411fd8b1d8e5f87ffd32dab96d0ed6821dbc63b1e9f7f9668c763ffe0adf0a4f87b7c39be0b570aefa9873da3bba1d6cf0a147469d214bf670e878d58a3aee1d0f4fafcb38a3b1f1f488e614763ffe1f63788e823bc183e0b1f670ebb4243b5ada6cf88ec7ffdc23a16ff488ec7ba50239e11de08eaf87469d1c11d8f748d3a3023b1cbf0a5faf87776b21dad670e678763b5a1cbef70ef7cb541ea4c08e70ee1bd4293e1edf0e6f82fdc29ce0979530eefcb58c3b17cd7d0e61877da121d56fd0ef28743ebdba1dcffa823a43ac2154573b4b3933943b0b5176846287613de1cbf689685ccce84e88f5660e887c43dd29c1d432685515c2999c1d8fc28231571ea17aee60ec204c3dd2cfed14ffae0743f0a1cc55de4822ddd1d25c8733bf6e0763ffe864d4bf687f945cf60c45595c852dc3cd608b30fd5ba8d43a1a1f2d696696eec1636de4d045185c0c3b322084e7f6c2b1561ca864d0ff2b1fb52fdb29ff5f46bebe5b859c7ed8622879142f5e68dd697a82cbb37db1e9f046bbc3b481fe14d740f685ccc3e7e1ee77ef687dfc39be83ed8ed6bfcb3fbdb1c9d0609b07b5b4da9f2d63368550c3a860b430aef8268535da2009258b8586c2a8a1e1b0a438289cbb7215e30462873143d6a156f0557b6cb42e6216b1062682efb83db17cd74b6607b71dda1ce70f6f8577c39be1ddf7f96a23b513e98eed8e5fa8bb595da86ed05bf87dfd4ddb1fb705d6bfcb30ddbbaed0be6bc5b375dbda6d0f9fa6bb73e5aeaede536827843cedcaed8ea487f243c2e0b170bd382eb413c28a6cd176c30043a92200905a29acbd11daa8ed0408830442f921fc90f0b82c5c2bce0a0d453687ba41342b3e1607aafa35f5f20be7177db07d351db14bf0f9fbfcb311db17cd44b67c3b618661e330b7285794554a09eb04598782c3cd6b76d0a9b87c5c3bbe856d0be69d55db25a5b08dbb6c7525bada0bc9041b878dc16ae1dad6536826843dd209e10a4bbe2b57d1ae8e9046c87d65c77215970fcbbb0b4c22e0b970fd2a6ee43d2ddd6dc6b68739d0ada17cd6cf08d5d31adb1d490ed6a15b43f921e17058bb29b49c2ea94cc2b6f69b5f4dab92cdcb6c78d43f5a996dd4a6b29b3d2dbf16d1004855157cd9896d85a2a79b3e2dba16d60b6825dceaae0bad5496685b68dce3574e0b6f5fd5110a1d4525976f9b69e56f4096a26679b7290a0ae325b085a8ccc118e6d8e9fb19b5afea09ef0e5f852fc2e66b64ce336ffcb594da15defd36c2dfc3efeff2ced36c7ffc183e1e1f058fb22b394db14bf4536e02b43dde08130fffbaeb410ba0c5d05218590c3c860943048b8745c186e16370e8f82bfc3dd2b80d05ff85ccdec9a16770aa2bdb950dca167f3995876fd76b20bbd47d687854118a1cc51420825bc395e0b1b0f7885ac4180e8e090bda876243daa1773132085d331f5b36bf34ab85ed43f6a0b1b0f6a876542c8e3661044e879b413da9d0904467aeb62e7e1fff4a56830cc3c6617650e7285b9413ca2aa504f5857ac3bd608b30e5985acc3c16148b0a558792c1566c5ad05b387d9c2caec8ad060f716b6100234e953568535d835a1de90bf48319c2d1ef64d0e9b87ba4cb8ef6e50462bafd43c1dc1ad8f7485a7c2dce1cbf040085525cd5a0a310b188769d6c9a08c50bcb85e641109e6ad8f73b58b34d5b1d150f0a8203de55a08310ad38255d615a087d5ac482de42b2df2ad8b4f821f43dcedff50bbcab2b57e5aa329049b9675cfcae9cadc372aa6e4112dacad84008552417c21fe105738c6fc14cd94ad84bc87b9c2dce34e94256c535db159f8add2e693cad3b99d8ade4568203c2d3e08d75796722b618ae16f70fb7bfcb3615b1d490fff877243baef655103f854db015b0a0d1a747fcb63a7ebf2d84f7a7cb3be5b0a7d4dda67cb7725a2ce95796ff4b43ebe15454b9687ba410faaae4cb96c7ba5c65a1733043eaed65ddca86e57cdc76cb61002154954869bcad2202090b0e85872cc1366084b48ba78cb6397e0a7d507abbb942a7dfd2d8f7487d7dda5afee572967b4b6962e1d1b3eb082c6c2e4e2c012dddb14b5ca5b1cbf4f72876db8a5b0a7d5dac82784c655b92d8f19b44b3b25b2aa55226abdd43bd5a92dc4968fdc59811892d85fa8fdc416c298e4e896c30cc2eca16e51552827ac2bd61deb0459872cc2d661e0b0a558792c15661cbf5b16c7cfdac5b14bf043eab0b49e56b5892c03b8ee411b2fc2d0fac668b63a92176d4f7c85274188e1e1b0f6db75c59922ec910414ba0443fda3e50fe16d651dd85adc2d977d87ba5cc99ec2da5c382003585b08015c1687ba453fe49a33795823643eb23e032ca3b9934970e2efadc16c20043ffe1ee95dac822b5005a0ac55de4ba3a42f320b590620832042f468368c016ff4241802))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc450f2287f94142a1779736e85b459dbacd09225d89cc4163608b70a5b85eec2af61f0704c38789d9f9a804d0486b84250ae209633bbd82c24fbf60a5d340d820a39dbbc6dd3da39f584a7b2e7c5712e9fd73cdbbcadd7d6eb1b7776ba15f50adb7eb76d9f68485712e874bc175ed2f53fae72b779a126b97225d82c6c39b617bb0abd87c1c130e1e2767e6bb374b95e8d093a6e7b376393a08b70a5ba0135809a777b04b182af585f1e4dd8f1a875142a8ac29cc26ec27d42dced55d0fc28203c69d21ee90506830351abad7f57c4e85f343d3eff5d058fb89742dddff5d8e5f85ccc393a0c1343ae82745cc9a1d430b2e87575b49a1e1b0aa28586cf68e1e76c3aee6d742a8abb5d8f3bb89742b6d9b5d8e44b2d742c7e934ce5aec7274182652274736b3fb43fca0b790ea185d0c2cba1d5d6d26831143c36156f059d879ed1ee98d5d8bafa5fd4a44e9beceaaec7ffd7cbad7f56ace82c3c141a1df6fcaef6574101ec15cecaec20043ffe1d0105b38239c102e0a17572eb5fd57d3a910d6cce82e9b82bb08d76ace87cfd7cbbc05d046b8303c13deae5d9a7487ba43d3e14bf0b7385a7d90ba080f670eb1875a0ba1cbf0b99ab17544bae25d6382b46141342084f0bbcaa934158a834cf12ed489d1439a25db5cbaf17439127b474b026f177d8baea35702eb5633d8bbe6055d266b177581a53d966849ae5c89760b1b3da38789dd46a1db70b16854fdc0baba4d0ff2828542ef2cfcce42ec78d5a0ba) (ReplayFast.packedGroup 3 0x8170aeb82c3c3f3e157f056f87bfd763aee3d0be6b1c73dc7bfe4d4cb66b8f63dd261e7591e82d9c11ce17e7050b8545c2e2e24e90a73b6675953a1dad05d38779d94da86e504f3830b53139b23d8e4ea08f43eba17d70f6fa35b43bfd823df61eb70f53c3aa31cee1ee15b42abee31cf61ec315c3cae1ed7051b824dc3aae1dad0506b6675953a9cad7e94610f611ae14d70f9f874fd09baf95d0fc28203c69d21ee90b73b9375463ad7f57c4e85f343d3e1d490609af774178a17c50fe282c7c3e3e17330aa2831143c8a0ab704d7878bd97ba7b477072877bc3f9a17ef04b19c0d397bb161b0f0d8311c293af2f50bf787f343bde90e50bb6857d42dddbddd8e5f85ccc297e1d490e4eb11342a8a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc330f1985d942dca2aa504f5857ac3bd608b30e5985acc3c1614ab0f2582acc29aec93d0407bb4242f9a34e90e5f85b9c11ae09ef0e9fad8b3927b1fff571e873fc2dfe) (ReplayFast.packedGroup 0 0x7bbc12f20c0f045f85cfc10fa169f0f7382d45087a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 103, 113, 145, 168, 193, 206] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 103 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h103 : (2 ^ 103 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h78, h90, h99, h103, h113, h145, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 103/2=51 by decide, show 103%2=1 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (50, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 50 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103

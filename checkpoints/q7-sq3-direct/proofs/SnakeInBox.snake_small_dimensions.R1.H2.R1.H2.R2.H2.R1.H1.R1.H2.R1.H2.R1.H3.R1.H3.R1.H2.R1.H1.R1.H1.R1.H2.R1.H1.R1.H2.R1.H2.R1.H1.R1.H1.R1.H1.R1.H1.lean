import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 1155085))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 25840603750407) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (.fork (leaf 18143619768329) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595979)) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 34636696870935)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 54428308889603) (leaf 54429248413699))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (leaf 130304812884109))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258007)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575585))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259970569)))))) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132727140421) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))) (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197523471)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)) (.fork (leaf 140244250521373594172883088) (leaf 102158438020456222074355730))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 47834326425623) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 6913024067))) (.fork (.fork (leaf 7181459523) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 135805324288227))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 70926084202601)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722499121)) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755)))) (.fork (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210995)) (.fork (leaf 4276531) (leaf 4325683))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4243787) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (leaf 4505997)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4506027))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (leaf 4555197))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (leaf 4522461))) (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4440557) (leaf 4506093))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 942091)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 9663832080))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099)))) (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 10200834072) (.fork (leaf 98966247473176) (leaf 10201030680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 10201489432) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 876579)) (.fork (leaf 942115) (leaf 16643981347))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677884462)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 12080472116) (leaf 12080537652))) (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14362001467)) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691150412) (leaf 136353133035596)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1df8137c0ef6078781e240ef00fff03c321da40f0a077a03c401da01e1c0efe2289215b81dde456e077f913c17e240c1f0cbd01e000f148d1f03bca12840c510e6e11ce0eff22782fc480c101311460f818300da486d3436a21b590d220693034a834bc0d3806a406bf81b281b6c0d4e0351034b822a0114b03c001e291a3e454a208011535145d14666160418f16a9c5218507814d4142e050a228c914750ef8877d6290b14dd0a86054502a4041b9248e0702437601d3889f2cb028736c534458f452c8200223f957d684590457810310908844c259b0400423b011a0260e840c42aa8111015ccb73205a70190459b41e110b7a41072264437383be21e0d16fe0c8f825905b202b8016e00b6c437360b80f17c3c24100111fcc4fb440b0114008a207920201810140f28c4f0628290ddc78b4130889fc86910369064900f3a85c186d10698034e1117225ac1e0089ea1e060bc2bacd61d8a12f9d67c3bfc86ec44615a0b112f222d41da40ef0077a078783ffc0f0c878507779132c0ed044cc42b70fc480f148d1f03c490fdd1dfc0780226a81de57b1c0a2f21bc216347b9c3edc728b05b602dc01e1189a00a2e899b058d0517105c1e2f4130a1b9c1e2621bc16c888a88d17898f058d78bf0661077f8fc480f000f0f03c0a1de089780fff2230911903d2c28780f0a0f0e03bd07169098407688969043857d70789077f01e0086c285b2222db11b9182e424b036921b510daa86d6434881a540d2c0d2f034e01ad01aec0dce035101b900d660d2e08a80633c89244493561330ecd16fc446d0f07448a891d05100b8fa3e3916fd11be0ef8c3b35ee8210c22414144c87668b7e02de112090f06878442181353877f9116d88dc86d2436aa1a440d2c06b403598716916fc424b0c6781e0d0efac46503be311780c60f5fa88ca1f223249116e88d6412f0a81053403372b49514ae0672463b3322822d1428878790dd10b84716a0ef285c203c0437482a490fe4803416ca1ba4287a217c17850f1485c1222aa2f3e1ba41e021bb511390adc07780777871690f130fde1ffe4446476b83b781dcc8774076fb0dd477743ffc887c878c03c901e610f34079461ba879d877b110d90f000f0f03c530dd10b82716a0f010d8a1ffe0fcf43ec01fa41f9c079507eb43df868b8fc486794327f0e2d310a01fad0fde0f12078021b0a16f016fc0784477f01e0d79f03ce21943af39d0dbc8dbf434881a540d6206b906bb905840efa85101a5c0f319245c08ff466f2f3190dd80702039401d80200c0628077ba14b8152c8a3721f8015010ef885230291019d5090c8cff0249852d83b030db83b0d0f780fb007e907e703d5c1dbe09be87bf045a031f033590dbc8dbe4370a1a440d260d2f035881ad41a7e04ed44ef211e5319e88cf661543b686c33f1203c001e291dfc0ef603b403c3c0f0a0d1f21e1a163487880a2e18b781e0934ac43ca03bcaf6380b86df2611ce32171d6d0ca4d0aea85550f0704dd877d43b61c0a215207b1cc3bc426f1019488e50ee50a1a086e655b43b61c0a22a3a176c16c80efc09be876541090f0343aa0f03040146eb81d386580881f482e012f5d65cfc481e1c0eef03b403bd80f00078a42de82dfc0b86077943c1a3bf80f088b1e87330ef756133ea7a1c890e3d151c0548203984c381deec07e6571086e0286bb3583c52347c0b7a0b7f02e181de50f068784451710df080fc131e46bfa1b050d220695036901b880db2c3222296930e485281381f56c130a1774170a1ba417061b1417040f130dca0cc30bb20ef009be03bf10da4e2d41bb00ddc074e0a4f2cc215b8c1da40ef40eff03b403bbc0f100f0e03c283bf8854c431243c0a164086908a0f21a601e29143c050c050b01de57b1c077c43bea10f8203886ec03b00401a0894347c869284a18225430f0ef34342468f90cec0ef284a10517c11283c530cfd8676f63a8672433b03bca145a0894239c0c510ade151e0549080323af91d7e876043b0a1d890dd20dd6037601bb81bbe06fc038701c301bae074e038210c9111cf0c3e6610302a1e7d013250994ab711d7021298324886d2436a21a440d2a0d5f03570e0e41e7cc0720f45430e447381e050c510ba686148a8e025090bac3d0d0c140f02c3061e778782a087878282be8130885dc866103c0a1de5087c05161c0b0c2087faeb2fa161321e0d3a7842f31e67a2859d8ac6491182e06d2434883739e57c65e80f148d1f82b305481a80424ca15ba283c14ee0a1702850287885a042da43eb01fe00f7287fe42700347c85a9041a0f0a0efe03c52347c85a82c2681ff0548083721c0979a2b0d2080287ce03ee01f84103c332103daa1ef50f8c87e34297025d81a3e06162092303fd82c687004381224f80dd206ec096d23ad813be19b60f000788077f10a581e1c078504df10a95151c0548083721c010e0486e9037601c381baee1721a2f063a584c429c208323bdd0d1210065d7021d810c10cb46145c051003c52345c761ec24b0efb043016130c0a90dd08dd7437481bb01c9c0748038101d8084e2858d02c8026f81e1c428443c2906e83c284018820c85130288028b80f148d1703c1309e10efac24b6485077c43beb092c63acbef806d7a471df76d093084a0122c4ae184335200c33581a7d304200a2605100517109690a7c0a7e078701df50f14878443c1aadec2786935132490f0e03c52345c56f636e14c923092c638887c8422d0f76847fa33790b8805c579d3054a627708fe60f7a16c80f148c1e0c92218240cca0664036921b4d0da886d5434881a4c0d2a0696034d01a701abe0d7606e701aa40d7006a2035701b900d661150210182658843888cf023304e500908c21e1b5803c3c0f12078003c0a1e090b203cd479df0534028e93c48200308510a6804fe44ffab1440970842411df08fe43372dac00a80852a0294819c9090899190200223f909c41b6d425c2109011de84897cc70528047f264910cc806d24369a1b510daa8691034981a540d2c0d76035c01a880d660540428e0138830c642ea080088fe43c526491182e06d24369a1b510daa86d6434881a4c0d2a0696069781a700d480d760365036d80dbc0dce035c01a880dc806b30364834b822a041bb4467811a408cc040c42c98121108ac31c4420a107080a80c1a702900245c0b33064e0cdc85340295027d82cd68672467786688200223f90cdc88f6423ca10480818842420d4214d00a540529033921211115c0489027106db50cc4f98e26c088fe4337264910da486d3436a21a440d260695034e035d80dbc06b8035101b900a80901e028e819c9324612120cdc867243210194033441429f7a41a240a7a12cf437121b910d220695035501a500da8078a478781e2418be416760bc905f0145d04c6151c054820b3106e82b70452c82d6416c20b8028b80f00415942c6c12e8547041b90f002fd10f0705b8635504c64262a1001761c178232f504ca0f0007816091ac3484c7aeb020924100108d23505422c81168081884e20212330c83b4904c57b1c877e03b4104c5126e05482095241b962768f0e03bd03bfc1dde07046086a1bb05fa20ddf0218104440e9c075c03c1a1d880f02c073082e019b10b704082077baae0880fc077c5f5901df50a50cc767b1c07691a5c4103851f920a9c0a2f73a037d04a80ef1044a11fe8a8e0250024f80ed20778585f106e82070769066f23ffc82328d1f034701a300fa606755e6887608e2d23bf860548dd7437601c0820dc34b8820d3cd209c2b02a82c80f3603bcc1c1158688ddf03b130489f89078a989dabc885473b06a035219840f10077a077f826fa07fc16da03841df80f000ef6203b01e050ed040da602ca15f481c289af1a80a185881b0077942850285c0efa877c5862acbdc0dd8302a038101ca00e840e8e03ab01d801d9ed6f61deec0d5604e814280c2c1ffb1b5f077da06ba26bd67f410f985dc3c38817c08ff43bca3bdd7f50b00958130aea515de06e846eba37796a761bc8437481bb01bbe0748075b01d801d3c066d569c10201c9fc3bdd19bcb501430b016400f04c09d1c8b27fec3ef8b526053b04b3d0dd831fa4336a1b890dc886e543b0101b80d220695034b102251abe06d406af032bc132c067543228fbfc3be423fd19bcb02a5d8281ba10dd48dd757a686f210dd20dd603760e4fd1c9c074803a301d80090a24ae0e2590de8fbe27de43ff606ec074701d280ec101f60bc2b32419bd048512573f17829eb1aa847fae4fd6a3404850336292b87e2a2a5a0adc04c2167f226bdf6dc30f80a38b45a6302c7120b6c1e1219bcad8c43220c02dd7d4ff9108600ef603bf101903c541309f774345c0ef407880787101781dfeff7a137c078003b403bbc80ae078242c8350182be9014d143c043e0ef30eff021f0d4056054877942c681ba10dd48dd74376a1ba41bac06ec037701c701c9c074003a4037b80e300702038901d801c6e40114c9221b490da686d4436b21a440d260695069781a701abe0d7606e701ae80d4406ae0372034b822a02cfe44d7826587f64c01a03c2300600f06af5342dc82ebc7c123ccb0efb0b6e18c088f783372ff9513de04e51ff581df1628a512a7028b94719210e3b863ac8b6e03c1a36bd0db086da43c221a440d260696035681ae40dc40d37035801b181b3e06bc167f2100111fc89af04cb0ff957dda077c5ff60fbf5090888b64249811140830f1ca147cfc4612ae05211a8a2711d707005a038733fd30efb0ef603bd0ff5c7fb40eff1feeafc483c0c3bb81fae8b1e78f50a9703ec2fc483f1cb3f9135e077e0777bfd28297385b83c003c387f52078803b401de51dfe09be03c52345c143c3b0f4c92218200da486d4583401a440d2a0d5f035101ab80dc80996196821e090dd80def038901c640ec004cd047f219b9132e3c8146270124c0ce4848442903f11847381e241dec07801fc20b5f50c10077a1fcfa1635e554fe5d603607e25848a3ebd65a0bcb342bebf8d9fc3ac1a065a086ec038101ca00e84074a1fc40f2cc3c541bb00e04072803a101d287554ec3209843f131f8c0fd7847fafd5c0ef43f611fb98fdc50b4c21d61e2f8c47956dc846e02a0812193a90870042d69c4982c68ddc55a8cea5558682c250ffd8b6807e2086ec181a814c00e240719039101d280eac31ce5ee69465847fa12144bf086081d490fd607e543a9543763f17822ebf2b847fac02558603f371fa8a121526cc23fd7e6aabdd5fa0811f908fabf3f4236012190e04870443760377c0e9c350a43b12d38837e2f3edd43c1005117c081f43742bff80dd206fc144d047d90420ae29d494e4fd0dd80dd7037f01d387268847e423eaae2876066fee750e11fa11fe852202930123808fc86fc437ea1bf91bfe86e906eb01bb01bbe0ebe075781d280ebc24ae46ef04cd79670e8e1e80a14c44e10b04e7dba856e7b4d0446276b0401447fa12197e1087024207020780dd8ea5611fe8486438021c050dd20dd6037e037d811ccc3da0bc0bdcf7b5108fe5f7c0121108cc3cd611df06a35c77234bc0dcc4b3e080088fe5dd9223d908cc08cf5e9136cb7dbb31d646d7a1b610db48691034981a580da40dcf035e017810c4a1d6e42f32147818fcdac27db61e2a0b80ea3e1ffe3eb042a50150c0f0c84a10837224f80e008701438121c115fa206e906eb01bb01bbe0eb6071f038d80e9c3a9543b10417008603dae077783c380f10076803bca1e0d0efabdd102850facc0f08bea9190604c45906c16f5d81c1428142e3dda38b48d1f03b403c380f100eef04df3ea79dd9222bd638c2c78080088fe447fa33797bba3e6203bca170c5a74bcfd1c0a21bb00f088608030504c450e04074a03b00f6c80da486d3436a219b10cda8691034981a540c9c063906e701aa40d7006cd035101b90259e3dc903beaf9b47a028a4f0298814c00cea848657eea1914121c05d503be212110a1008d604ffa16a1109e12e20cdc8cde451b819f0495c06755811233fc171c06724316867a84738f8e116fe05bd03c1a1e117ca0914b434821a511a5c8691034a834bc1b5e06e4036b04c458dc4c61119bc86080988ac8190a140a1703bea1df112ec052e1ed3af721601a06ec029181c480e3207600767819d5132e09b643433d039c0a21820262286d2436a21b590d220695069781a700d440d2e08a80452c7ba0077c5f0d0f8880f068c8f0336ae7d43ae416587c12077d42970f69d7b9086ec0291393f866f2f81c0f06be0903bea14b87b4ebdc85d6b21bb00a46052203b003b3c6044867545dbbd0382850f6498e24100511fe8cde57e88323c0b9a066d475b23add0eb8875d5e8521ba41bac06ec037701c441c5e071a03aa03af80e3a073d039401d281bcc328c1a8a0177910fc899717ab825dc085009b7595d8121909b48d0e0272811840a44f3e60b643dd442dc016d80f06878457b42f17c0dd8e52e0ef2ba8f1e7ea05682d93abf850baf768254937e82d33c5f847fa33790a4c067e737b052e7b730401454b2bf691c9c8728437481bb00dd0071a038f0ea557b4e04e4041b0cabd7b7c170c7b6432f70336252200cb02c8e584b0eb6437481ba02910d46a0802bda704bb013900a06842925b50c3e133d0976759b0661068b818380ef4078807870f6740f0a3d9038b50a1e02dd03bbc0ed0077e1951a3ffc0a7c078643bf0c5bd956423d908b24db20f02bd8d4250877984df01de50ed2077803c481da00efc0eef03c002c7836a085b205b781e0d1decea3a7aa2341603b401e297adc84a103c0a18380ef407881eb92f5483d043c3872840779450f3d5a820023c387ac2881703d903d590c1c3d6542dd3cce83cf2f3110b643a8e41bf0781430701e201dfe3d57450f016e81dde3cc30d5eb7ed877781de536a085b21d473c7882dd30189e6321bb00de80702038301c480e2c0719039401d2820dc3416078701e207a76854102908265c0c500ef744bb0188c4db423fd152cbccd4297029780cec04cc0243217441dee8eff03b401de80f14bd2803bcaf2d50c103d1979670a1e1e8d05020621e078345bf01184177ebb0f424921640087a0aef1e8c8896860b920a847fa337912ae04d4426aa123419ec09ee438e21c750dd20dd60374038786054637a1d6c875d437481bb80e98071015b8998a832c0188c34441c080e5007601d5232cc969d2eb7dd8c46e015c541381964c852033ac454116dc06a0434881b7819ac866a464f81944adec3bf879d8854862173cea186eb0fc82a4b10b82eea15282ee4100111fcb1ca047bac61847b41a810d448691034a81b780da8066a466b218f02cce640a094230445753069c4cfd069e9822a1528627686ec06ebb02a95d4bb0f9e620f56866f27141e63414b8798c86ec03b004018a884375c6054e196189cf306143c327f797b3cbe458f0f2e1e5d41de9e5e42879e5dc3bbd9414452d8cc4100132a217820cdc8d7f495606c1821f017096bec18200c1c3cae42e107819897920a9e56210f83c0c1e201dfef2760802b4fe5c0b01bb00dfc070d070f81d3865a030f6423f2132570ccea5a59fc88ff596821bb00de80def038101c200e240716038c81c880e50074203a501d580ec00ecf04cb81e0560d03ab6424283c38324886d4434a81b900cdc8cde43bf0188c189c23af4a3806729e3b01e290c1c13ff70293c741d47877984738e8fde30c23fd19bc8fff038101d280ec007651cfc21219175e146a033aa19d80c941b6245cb818682c141da07284e0521dde3bb1437601c080e70074a03ab01d800eca0ecf1dff23ad91d6e875d4374837580ddc06e8039681ce81cfc074c03a801c280e7a07101e13a1de01dfc077e03c0a1e201e1c0eff0337233790c581311436a21a540dc80591431403bdd785e85cd02ef22ebde15c19b919bc85941e14819d50cec512a77b886295af10768077f01de01dfe0401447fa178519bc862c03c0aec6020b83bdd5cfa2b9f00b9a3c0102ef21760175e305e4243219d5187e058302f4abda90b4286590230011840b52081f4258825f8131e8c0f42700c57866f217340c88519a0ef00781477f81da00efc0cde5de6a182020b8861103a621d351d3c86e906eb0377c0e78072e073f837781dfc3b181deeaef580ceab07b180b2e7d10b9c0cd742d50c1790b06168677681de608028caf05d7816b916be842e0ad90caf05d78335d0bbcb9f842ce871a90b5c84710ad9066c4336a1964195e0cb603c403bf875bc3b1803bca337960f6067543228eed11e1c1311436a21b590d2a0d2f0351034b822a0114b76c1381442dc07839dc606d686eb81bf80e9c075c04df0178576b686081695819b10cda8659065b018e40bd28c8e077f81e201e1c0401447faee2908a6045403b501e400f2a8f2e478fa1e39655c1311428403c5d0dac85b8022d034bc58dcc71211fc866e43c0a4c450da486d4436aa1b590d220695034b034bc0d6806ca035101b241a5c05931db6a14600a32051a03e821f111eeebb18028403cfd08b413b676c8843002b882b7c76ce114b768b076c43b8ab199da2c1da076c237ee768b115003bea1df10f06850a02dc30b083b40ed05086007815da7a1e4c0f9807cd07df8ea547528130e0f413b481da3a1e700fac381457b40ea51d9343cd9d924ed150efcc85e20b8066c432c8c2883bcc100511febb274229811500f200793079b01e700f2ab2ae1d998f1782dc0c6a96cec178520b82f68033623cb90cb20cb602dc017a51e3e85ea028532cb877fbb1d87f3216e07a741f540fd0b81457b40ec600fe485b80f4d0781477f0e051762e07794a443a9482dc0bda03c1ce051610432fa03c1a16d070488d6a71f0e052129e094e57293b08023f2bdd07542bd8e0df8baba1bfd3b0320dd06161a9db02a838021c090e0886e903760377c1d6c074e03b12d438200a1d310e9a874e4374837580dd80e5f03a403ad81c1e072e03b00c7e90cdab0621cfc2c0590bbc8532065702cf80af2856d4217010b049b4e4d9c0a44b480dd08dde43748377d7854eb5516fe2fd1083735d29a723abb85bf8bf447576906e03760ae8d8dcc17a5191cd4220e9c32c04200a17850de40e1f071f8263d106c04ae043f217a50cb4caca20841c3a0cd8866d56a18b4e09a34c4ed87941ba40ddc074c03883a99847fa3379090cb93f42980bd5c4cfc940f02ef219f852ea3940149d06e846ef21ba41bbe070e074f3a99847fa1278127e121a41083a99438721c410dd206ee0374037f8e0f4178541f818e80995103b653d04e0636b3a925042105c90eb082105890b50e0ed00efe07878e8d8703c077a1d3c228bdd4041bf11bfe86e906ef81d301d7c075e5a832f4d17e88c0090dd807601d1e0aa9873d8e8fa1e1c051618038e9b9740687fe43070b5e50a8804e074d13a3f16bea151009c03a681cf639f390eb0821072909b9a037e21bf50dfc86e906eb01bb00de206f6038001c141cae073d075781d900e702bc85cfa2100511fe85e1466f217340bbc85d805d781219113e0675422e8878125ba2c1c05ab016a4103e85e944bf085f8307078a97e88e7d580141bf11bfe86e906ef81d300ebcb63208603a145d192e78c80341458745c14885cfa8dd782e6852210dd08dd7437481bb00e9005de42ec02ebc11fe8cde438101c180ec030204243219d508ba395342c2052210dd086e9037e01cf15ffce81d0f6207b207af2e8351a3e0a2f601d07b34307016d464e407ac5cfe39ec828b0e80473faba0003ff2e579cf84e7fd1a3ec03a0ffab95d73e139fa434683479cf54e7b0601ce7ce11fe870203a539548376018b17a3ce7bc0fd8b9e61fbf060e7029078a43070e58d7dfc15f40b9ae78a73d00efe703d0efe1cf20cde8307016d5c0a419d5583e1d8211fe85e1466f2e64d0c1039c545e7817a00ce8077606738e5f10c1c0ffe4cbd066b91d6c875c43af21ba40dd80ddf037401d140e940dff0a4401779587411f60ed20f0f03c00e6e4737839be586e8fce9cc7878197ac05de87abad650087cc1da0c1c197a077b0e6a81dfc078a57e88bd34291039ae4376300283a501d800bbcb52760c508ff466f217140b8c07fa42ef21d210e92874a4374837580dd806e803a601c280e7a06fe070f81d702910395c423f2323db98c1da00f0a0769077f398582c802efd0e90874a437481bb00dd0074c03988aea581bc10050bc2b96c1cb90e5f072ea8a9f02a80df3c3ec4178519bc8c6e031c03f5960948590728d0ef603c0ac099b654178519bc8618030c81fa50b20c73e0adc0f0f03bd03bfc0f120780077b0e05172c414010f150a2f17a6852206970e56e55561ffa55521ff660ae432a11fea5f816beab6805fa2047d54108486894385de847fa337919cc05ce180b21760090c85266545070203a501d818cdc6e69553416e5a2d4c72c39ec1da00f02a0567029077942dd078a845f847e847fa1c080e240719039401d080e940756134d048682b70e3e1c8e410050bc28dd7037f01cb01cbc073103a70d4293780847e423eaae287244081f4217015e50bec1586080285e14206820f80af286050adb1c601b650b3f909c038fa5b65823fd19bc878a430b07df13ef22c340ffd8d4980dd833034336a1c480e32072203a101d280eac07600242814c05eae3611054b217790cf8266846478a4e8cbd0def03bcc1984137c04c21c628e3c961f84b4e7192857d03bf0a579c76cdf103374e37d0a2c3082197d0e0581e1c07834e9e016d0627a86325c1021b613adee0ca11feb8d5437601c080e94076008030af20177cb06a56f7040142f0a375c0e62074e19840c4500af48af655bda2adc0ab8c0ae718e31100f050546186f078282c681640708634b8033721e200f04b8bb433881e65c5cc3bbc0efce2e21e1c38904374237790dd20ddf038703a787124b1d659210cc201b5e86d8436d21a440d260696035001ab40dc40d4f03580373c0d78384c0265213250c500ef744cb083f012ec097703beacb8c70e2077c428e36b09c26a14583bcc1e090efc31d646d7a1b610db48691034981a580d4006ad035c81b881a9e06b006e781af070980eef1c26a2db80b72324203c221e0d70d2862804cb0e1c46d608a3f607d066e5c35a14a80ce4861d18a2b61483372e19c2a041df50c50e1860cf075ba58e6132a1c3e074e0a4f2cc21639c3bdd0a5c385b43760387c0e9cdf6611fe8702039401d280ec00a964a35028dc090c85404249817600a5a8cff602d2d620ef305160289814401dde077c43bea1de5648431453add0a8f02a4840191d7c8760437481bb00e1c0dd703a737da9bfd847e847fa17380c9405de44f7217609094397d0e6486e9037701c001bfc303503be218f8662a303e03bea70f80a2211f60efa9c3e02888875988f41005625a23fe151e1006475f21d810ec486e903760377d7e1c375d5f6cdd926faa8689054781524200c8d1f075f21d810ec486e903760377c0df8070e06eb81d380e0837fc42c681e001dec37fd5815133c9841133c83c437fa881db2a1877783c38137c077e03c003bd86fd88430181501e050f14b7ed0a440779850f32899bf228758606a2f7703c521df10f06850c627b077943c52287864fe37db48a58af8035f29b5f371d0781431405279661004c957c00ef79b932239c0f10373f03c003bd9be641f69087c059061cf37804787026f86f760781428b01640087cdef60d4086a3561c81a441a5e0daf0373198b9a5c0bd996bec15b80efc0eef1bc28145862de07824d2b0d671086037af1a5c2d7d8200a23fd0c502c26077bab4e93ff625f80f9a8b0d00dd82c2502432c3d908fcb2dd038401c480e320e8e03a501d5833d8077d4a07811b8103e87845853810403860af7b5bc4a1938162c0af7589fa456c362410015ef684221a5c2f08996f24f190d20869106bfb29d9ba28dddd08600f0e021f01e0564e4078258221488828b01df86ede078156b18d2e16b14adb90a8253ca1e1c375e42f0add6c0f14b16f050b014300f04877d5959877c847fa1ba127ca922c4374812610e943bbc0bc2b74b58b781e09574630f2482e01bb0273c30a2437f038580eb82009423f2dcc50cd889e6221f2d7d561321e2928100d17196fb289826e844710a2c34fe597f81bb1b9cc163466b086ec06eb81cc40e9cdcde29101f7c5afb0780077b04cf10b1c30340f050520223b040142f0ab19d09c2105c1851219b1179c0606026421078258cdb25141e078802002dc21137e053e053f014d80efc0eef03bca3c380a200a2e028981df50f14877c5af38cc183188b2ba18bfacc2908460424023cacc7013ac335a6dc4858d19ac21bb01bae073103a701de51e1c0eef03bf01e001dec36cc1b7701440145c051303bea1e290ef8862818b18cba40f04b0340f0304300288028b80a26077d43c521df164fe316308a581e0961f81e061e1c077e077781e001dec07795b66028b80f14b27f1814845400a20051303bea1df16beeb163195d010c00f04b6ca0f030d170517078a82c830fc9a86216346bf08430077783c380efc36bf429f01e21b5441e21b5b413803ef89f791a8d01bb063f4871203b0367b83bcadaa1642e078142c80c9083c1423f90cdc85404294814a80908867242e528cd820021e001dec07795b3a2345c14de0a76029e829f8259eb20303c52c85c0dc486e34372a1e050d220693034b018581abe06b806af0b3f9135e04e004cb07df13ef21ffb03760d4980e24076018fd219386cf6077d5b3e04df166140411099d2a41080109760297064c00cb0065a04cb8b2396284d9a114ee0a1e02850285c642e078a43bea1df10f028616197bb5be84df0d8a40f14b2171a5c023f90f02859003c12ac1963ee0daf436c21b650db48691034981a540d2c1f7c430b0b0d03ef21ffb035001ab40d6206b0035a81a780d7806ec1981a1d081d1c075603b003b3c092604845b1cad8ed0a60362c451bb1ce877ba14a091cc10010efa84e3052f0c739146e362c1ade81df1115c047944eba108d985426bc132c1d3c357d327f08a58ae140f02859003c1267f0560caf7c066b2c5b01b5e86d8434881a4c0d5a0d4f0358018a0132c1d6e4337219e00c74cbae3ff63303430b014c05eae351a0a88217795ea6b1fa4336a32bc195c0b3e16c621d310e9a86e906eb01c381cbe072e0264a15e512ee15b6137cd78a080088fe5af3823dd11ec88cf02330103108ac0484435021a440dbc066a466b21948bd4c34fd1a5e06e103352d11c66b4100111fcb5d242280114409040799079b83c5957d82bef03ca2afad0b20069e56b70796878701e200f00359243bca28780a140a1703bf03bd80f14877d43be2695865ee359c578e01e050c2c302a031435a4847fad6cc639c8a5e052f8121958268bb6564c032d98fd4178519bc862c02a08148c0a443022433aa2edc26988658034421d7518ac86043eaf2c26077ba14b86a3431ce58fd219b50a46c0720f04859003c0a18a00ae8ac26058b8162976643d5d0b201eb61dec05e043bf01de56a481a561ac4a34b95b90b6f2080088fe5a9281e050b2007825ab181e291a2e33ca03140bdf06626302918f6067f0560c88f7447b23bdd584c077d4206219a91b5e86d84232025d808ca064e034881a4c688c8484435681ac0146e090f32293533434881a800dc412cf158321b610db286da434981a540d2c0616035801af80d8c069e035e023dd11ecaf4b03c22d4ec605434b8047f21781586833035a9d2124c146e04844e9e022bc121e0489022b01609559a134666086f2211fcac341981ac73909260a4f0919848486d78c759259eb1aa030b0cc800f06877c57a68323c6054066d567f21381a8d4b68d965c45410d4086a24351a1a440d2a0d2f06d781b500dcc67061d6c875d437481bb80e980710659308ff429082a590a60052e02432139408c213d61dec077e6a0d074e03ae2bc98200a1069966c3bbda81c2878679411e669bcb4f50ef334fe43760375da6e41ca00e9410cd45df223fd19bcb00a48762343ca3dc28780a140a1703c401e001e1c078a43bea1df1663e34b903c0ac5bc0f04aba31879241700dd8075c0336a19b1191c064525e10788078734db9815301283bcad121086007801a3a8d3080f148d1704df0c9fc22960781587e01e09698a86ec039881d3868b0abfd59840157457b4af2066b0345a0f0734b71a5aa4b3d663e06e4434a81a50229607815993a18a1613413743ff6d28e694a9150424e812700d4086a24351a425d0d2206950697810c81b5e06d403730d13c3c0ccc7c693a33270fbe21e050dd8316f1879078282700b099692c86ec183b81e05163c4c3a0800870203a501d80579010cd58790cd60177cb19b03c1a2e383a78123042ea81e110c6484230212836bd0db086d9434881a4c0d2a06cc091aa373c0d3c0b4f451f819e9165c11e608008410021a810d00826041103c0ac3f00f0489be1a2c21bb05790335803c1ad1680f14b31f1993ac1c4584c87844851074f022a02fc11921b270868b8c4d1887410051bae0e1f039881d385ad8081f59840c7e02644cc7c664eb077426e8b0990dd83358213909be6885065230a5052e050722a5921a01c7a0802866e59d90d05d0820078003c52345c0c50327f18e50cf281dee878355e421bb01bae0e3f040fad0280cdcb17f047ba23d90ef8845602320d02411fc88ff57a5812110f088493023301df50a5c097f050721970584c12bf1643848683c03415868b878a8200219b90f148d1703140c9fc1dee840c42108cf2868009150435021a890d468691034a834bc0dbc06d40373166a8200ac5fc11ee88f643be2115408c8046802328233c0f08877d4ae1814b8103e88fe5613012b412ec33de436921b510d220695036f01a8819ac866a4242218e40c9c08af0507249d43c1c17810bc2b3c203c1aaf210dd80e1f071f81d38131e8a0e598402ffc0c9c07814c6d219a964e405ea08fe85e6834e234fd31940691069781b8419ac98c52f7b05e059dea34fd31940d2f64e308fe42f0223dd11ec88af0232812110d408691036f04844c7c41e0066f4853a08a821a810d4486a3434881a541a5e069c035a036bc0da806e619cc0ce692138b35843760cc7c0e62334858152ba696130cc7d9caccc7c67262c2619938c6e03c0c17852138b358437601d380eb8105c0336a19b10c72337c03be2ccdc0c8a0c8e03c1a4bc00bd2845903bea196408f484690f090458025409de998f8cd5d65b430b0199004b3c66b8869c434ea1a790d220693034a81a800d6206b5036c8cd7d2138b358437601d380eb8105c0336a18e40a3863c2584c332718db0781847ba23d908b433290f0730f225a7077c599b81e0d6354334719a42c0a8664eb0fc18388b0990f08935118ea84b4d6a8cca4c3c0c116411ee869c434ea1a790d220693034a81a800dc406a506bb8ccc8584c332718df078195e42323c0dd8074e03ae1065847f219b908b2332c02422295899c419b9147c044463912bc843762f45847fac0a85ad0c04a191c06455a69061e38ff04e00f6b31770dc50dde49d01374996d1588836f21b850d220d2f06b7834fc660e6d9a0c3a051e390531d642c7064b41b5e99e4466b21a45972c50190ca6adf20800841326f91d450bc304e808f30694485a32b9832cb056847fa1219121c0c4e5a3b0dd743760c02921d8853129052bc843760375d60ac1ba11bae8dde437481bb01bbe0eb603b003a7820b8066d55c1066c84cf2c6b44ab4c5ac19ac91ba063b9902832901940bdec10050bc284ae0256b0f198871abd9969b2ad847fa11f54bf0c7361aec8d77434881a540d2006a0034f2f76858f069596ffc1bb01bae0e1f03a732c9841b09ee98240a96858f06959963c13255f00132a080085e042ba215d565268563020c31c586eb8387c0e9c1c3a55bb198a829712c788a5b17f9955866e884484cb022962d514879131e987a101c8200a10a40854283a0852207e145e11f2137eca66163cb7160d208d2e4348834bc0dbc06d6066b264788f44ca69945411742494100508fa9c66021684c182f024f195bd0b6f61a2eca060bc08b1e0d2b0b7a00ae8ad4f35f5040042f022c7834ac320516e48b5f02ba41188157c1696163c3180193b1b5b8337233590cd4ab89463b2a42858f1b61858f0c614d5ec1a411a5c8691069781b780dac066a466b2599c8d3417810bc4056317de857482beb1b7837091288200223f963ac8daf436c21b650d220693034a81a800d4c06cc036e01b181b2c0db7034f0c94026f8841102090105008f288ce024221720569c8582459ba14800a3a0c370c830400447f2108c08440425023ca22bc090885d6024b216a10a5806250cab0469647f0a7f08a824bc58eb4100111fcb22d09678c7591b5e86d9434881a540d40069e023ca1164115e045a09be2121108486e7e080088fe437121b8d0dc886e6434881a4c0d2a0d2f034e01ae00d6406a3023ca1164115e045a09be2121109c404242755114b434821a511a5c8691034a834bc1b5e06e4036b31b8858f131686bfa1b090d2206960350034f989e44d49638c2c7834acc6be14fe12cf437121b910d220695034e01aa80d28c0060c2c0a2e0cd9085e0af5058e16cb0ac191b5e86d9434881a540d40069e06ab04541800c10010cdc858e0cfe0ac1960522f7c066b21b610db29150034981a540d8c0d9f034f023dd08ac0415020c0160919debed60b1cac1a1b5e86d9434881a540d40069e627931cc32190a2e3ef5092f090d0e6e484a0bbf822c84811887412310a8085c9223305e6436921b510d220695034e01a888ff4c6f0636ec6ee0afa0b1e0d2b2de683ae304c858f19c1858fafeb858f2be986eb8387c0e9c198a482e0be00264c2c780ac815d2080084d0420b099e8200223f914fe12cf437121b910dcc8691034a834bc0d3806940351823dd630e23da11fe8cde42de97f78200223f9621a0cd6436f21b8524088691069781164115e06900350034fc0818848448a812d4822c822bc8e64c60188742c780ac41a560ae92f4b11ed0b1e33f9066e58b58c2c019ac959b063b819c931ce86e4437321a440d2a0d2f034e01a500d46bdda0afa0b1f03b42fbf8f1b8cd6836f21b85297e86910697812700d200d3f3225066e4b40859b511fc866e436f236f91b7e86e1434881a4c0d2a0d2f035001ac41ade0dcf06bb834fc22a031450339214a80ca00540428e8121108cc0479562884fe847f231dc0a3c061d033d21728e2fc235c159e16a246b4c4c222a0ae5611fe8cde438101d2820dc85c402e285dc82f0219b90dbcad861b7f19fc621d0c76051f98f190eb0c47911be046e040fa5180090c87004380a1ba41bac06fc06fb01cb8525a11fa19bc847d4947a1bf10dfc8baf037481bb00cea87005817040142f0a2bd9576215ea1e1ec42e0b720cd6463b018f0c81423fd19bcb0ff42e201714620430dd42eea2a3d879c1528151c30f30bb930fc45470c3808374178561bcb0f04547818480c2aae920942051608fb06ec61e530130e95076061c32c41103f30685822040191d7c8760437481bb01cbe074e60630578472fa1cc50dd206ec075f0401981041c0160fc1c0a6088c33611fe8cde42e2017141ebe0fef03fc81fb50bbc859003a421d290dd206ec037401d31864cc2086040aba3037601cc581a418c90cdcb0be23c705e143a701d703780ab8a032d04cf4336c17810c648624266d2d3a4fbc8b0d05b401ffb0376011f508fc8742074701d28dfc41b490da886d6434881a541a5e069c0351034b97bb423fd19bc8ce605cf8b0e82ef410050bc286fe03868387c0e9c075c1633a6e1d08fa85e94336a138017dc04c8421681408260c3ffc0f5407cd03eea3ef80fc007d943f121e810c1c051607d7a1640087c306842a4840191d7c8760437481bb01cbec0460bc28cde43230191097641cc55d3417340ab20bbf457b24b103a5423fd27682ba6437601c080e940bbe45d7817616a24164057463020582201bb00e62c0c619bc866d433621910957423fd19bc8baf02ec019d5090c8644320f055e0b4306e846eba3779380686e903760377c1d6c0760074f2d4282e68b2056c6417340ab2168619bc868e0346067598152375d245886ec038101d8057be43360cdc8daf436ca1a440d2a06e206dfa91382ac84fbcdbfc14516174178560541d450200a178515ec857a42ad02ad857a017a6602010060d4094ff434894f895d4a16401bae86ec604108ff43812d7b838101d280ec02d54219b0c8e25e107e243070b5896bcc28780c1caa8e19bc874a03b01432837601cc45ad8527a10ec043d103f2f4d291109570290afda86578675962910ec825084e155dfc1d210e9486e9037601c000dfcbdde570a04c557f804c683742375d1bbc86e903760377c1d6c0760074f0ae283790866d569c0b4f97b1c100111ec88f74213020bc206410010bc0afdb42a6015340f98057546bfa1a440dc412cf04df019b936ec4a1a09422c355a75077a5f910976029702a591c9c8728437481bb00e980e1f20df0700438121c110dd206ec06ef83ad80e9c07625b190fff17df81e600fa409be5e3906fc03822f77853b04a90967c13080efcbece0bc08d7f436121a440d2c06d2037018f88969100687ff82cbc5cbc3bbc5ef08430077f0be5909ba04e016132b658261c1d3c09960be85259e86e24348835fc0d8abe265b14063246d7a1a445f34057242c52f9982a912068200215c95f1679120ef00f0f03c481da40f000ef61771a28b85efc07794250af878208810957bdc1781358c4dfa1a3e05c3169d27de458681ffb03c2af1a8200ab1502f0c452d137cb65a186ea88e0800886f49bc840c84df2f3a82e02d64847b2bdb847bc100511fe847d423f26f8d69fc25d960ec100111fc88ae022c11cc82e7019102d2c1d3820b8b4ae5a749ffb161a2f1b847fa1c080e240719039401d081d1c074a03ab0bd4d5eac0486429819ec847fa12140a48a9fe19bcac3c42ef233980a622cfd0ba90dd749692f108200223f908d046f6237610320e7005915791074e03ae041700cd8866d5695819180c8807844978011a43bec10010bc0ad961794a4b3d0dc486e4434881a541afe06d402baa15d10aa4055302f322b38206410010bc0ad8a02baa15d10aa40553020622b380bcc86d24348836bc959c69596ce47de40dd8074203a50100511fe948816d0097e008fa9be357a506e846ef21ba41bbe0eb6074f2d8c875b03a796bd410010ef02eef450781458145c051303bca1e290ef88d1716db063115b3eae0003488452c0d7a0d7f036f015d55b380cd6420c818f82ac418b05d9c857d02c8a39bd0e7086e9037601d301d7c075c1771026f8da84b6300f068551176c015d50ae4843002b107df10b7a1e120cdc8d7f436021a440d2606e216cfa1b18206a8b8f28952ecc44df1a56974da29dc0a7a1a520db0a10015d52077948a581428142e057542ba2afa40efa877c42b201588081887844314010600aaa05bd065b03bdd57d6878344bb014b808c80c8f05072335d58181c7a080085c3169d21bb00e04076017390b6803ff6047e423eab0a8382485080ef905e043c12b9f51a2c0d17053f04b3d0f149a520371a1b910d26069506c781b500c4a05e656e48b68d0ef2843002e18b0d05cf22da00ffd8514008fc847d4dfd878484df2e64847fa33790b9ab4ca0aa80ade03c1a16310b9a0b7f02eaac3f8218052210aea85744374237790ac806e906ef810311d6c0e9e02aa8b6303c1cb7985aea1a520db0a17810cdc8cde43bca170c5a7486ec038101c880e50074a03b003b3c5c282e4302ba2b68c0ac6056202f321e110da886230314031380d2a0ef743720b5e0df4c100111fc88ff42f02337908602da012fc07fec08fc847d424321154382484640dfd8124c125e0498023601e11152c85de5036a1588146e067e05c701734082005724312870c10f06840c432701550084809ff56cfa179914dc0691036a21a900d2a048c58e508ff466f2b81108602da012fc07fec08fc847d42432b0a8125e0498054b217790cfc51960800857542ba220b89634b6f42f0410010bc0850916f40b67d0d2206aa0314018940bcc86d3436b21a4c1a5e06a9069704f180aea857442b2010310974041909892dc809e32da3847f217810cdcadc916cfa1a440d380d76035e836bc0c6486250627017990da886d6434a834bc0d4406e40697045400ce4914b047ba23d90cf218cc08ac848496e327da5186c6c1a2296b68e0bc0adb616cfa1a440d380d7f16dd2452d1a5c8d2f036b137e8200223dd0aea841829e905e04337217885b52869106bf81b7819ac863a02f6815d5189c17be2297069008a58b68d0d84869603702c038200215d535ce15d20b867cd60bc086d226fd2d615b29040042f0215d50ae8855202a9ad7e8d83218756c8c17815aae2d4f0bcd066e434a281c10d2a062436b90b7f082e2d4182f0219b91afe86c1434881a540da406e2036c818c9186e061d33fd05645af925f856ab056320831d40090d105c5a8725f8568f0baf0298832bc344435bd0d7086910349836bc0da606e333830695036cab0682f0aaff50c2a0bef15ed06ec0876212145a14b14a585211fa145eaefa4bf0a5da0bc0ad5b0319248550db28bde251905e045eb817b027d615d60bc08bf702fe10dd95ef8bbe8289014547bb418c90c384232080086d2436b21a441a5e06aa06bf834b8098a85744e11934d9629048683362b4f8336c19b15a7019b608baaf4a0bc28cde4657819655bf4375c29107df20bc28cde4323019100bd28cae0ceb05de42ec02ebc090c86754a3501910887417850e9c075c0336219b50cb2417611fc86d2436a21a440d2a0d7603510454091c4b3f111feacff0fbc82a590a4804915a2b062832750cde4fbe21bb01bde0712038c81d28132e05de434308ebd67f423fd27682ba6437601ca01d1c074a0866a2ef909220baf54ff053103140ef782920a9682f0a19b919bcac9342c683c380efc078803bd03bfc0f0287680777816400f04acd1429c87de43ff61f7c564c018580dd8066c4336a3a380ec02c13431c819d5176c86760321819140c880659033921df10f0685e943712116858da1d32599c1d6e56648cde8337233790c102cc80339219d96454100111fc8cde437121b8d0dc886e6434881a4c0d2a0d2f034e01aa40d7006d4035184cd422a00484564727de43ff61f7c564c0293c0dd8066c4336a1c981d1c07601609a19380cea8bb6432281910196c077c43c1a1df50a66845a0233026bc11de89ff42121394875b21d750dd206ee03a62c77962921bb00e62078015d30781866f27de4152c8526033aa3af958641d8259000a96447fa33790a4c0491250310ae177f0cde472721ca90dd20ddf075f03a5c0cea85d1177f0710082e0b1a53314ab76099306a2090906d64999a34bc1a5c452e0dd20691038701ad0a0243ad93864b1961c3eb0ae08b42cda080285e1466f23ad90eba86e9037701c900e980ebe0388019d5099284ca429302a590a668977025e2b728a420cde84e704e2847fa18b00e04071903ab012190c540530136d0eb643af21ba41bbe06e80380037fce0fc3779254a17a60bbc87484fbb874a9609a14c0a88412605db41a8158468691061b948583762c13838021c090dd206ec585b0590577d106b090d2c2a08fd070e075b01d38f964719047fc23fd3352045d090d04e01def1f351603047d82f021a890d2a06d42d0506ec06eb948882970503847fa17380bbc85d80243211744bd8852a0dfc0731579b08ff466f21c080e940760024324a4c2ef41ba475b423fd251e90cd42ec01744243423fd08da110d36eb066e4335233590d005ef60b448b5608f9040142f0a375c1c3e073103a7017a527d4861202bd22b58181c081f441f84c8878b2afad57d2853d575b0478429e047a834e21a791a7c8691034a81a580da406d903611e71850f2bcf847faae6066f4100511fe9be80de026f200dd8047d423f21c0808ba08be0243211b040fc2b5840fc47e835b848565752047e423ea11754a3cae28336c23fd19bc870203a501d80219a8bbe42e702e795cb4aea411fe93bf09da0ae9908fc847d437601c080e9410cd45df224780930121a0ad2056a02f4a157440fc29fc259e86e248f6991a8200a10e80878207e0e9c075c572505e9447fa33790e98874e437481bb00e90070203b004335177c85d005cf8433824344b2c99dc10310968179a0bc2ab8a0de0219b50af48af64302817d82f4c4cfc2f0c17810cd48cd6432892948200210c4086810320bc28cde432d019600bd286430ceb111236db2b7803d1a2db83f8416d00b721e92080285e1425f012f4388a17a60bc284ad0257261e847fa66b021d886ec06eb81bf808fc847d4cdd8ad4d3a50ab614a209998847fa3379090c87004380a1ba41bac074803a302ef90b5a0684176d2976099e2b4f854b24ff8a8041e05163e1e0a568e1e2a11fc8daf436c21a440d2606a0035292ad868b8a91d0b2c2b38159fa1ea41f3cab390fa3077a1552aacec137cacb21f5e85b51f6f05b5554b08ff4dcd0aa990df886fe437481bb00e00073803a5043b1554e121a11feab22024321c010e0486e9037601bf01bae2aa6280304930cd4a1bb00e44073803a5043b15590267e451b81504554e2aa915558abed2a2085210292833fc3a808b8e158501f91560e1efa0b6a07ec43e02ac100c64861d3add066e46d7a1b610d22069303710373c0ce4861d44c308fe5574216d40ee40f2f03f6230f80c648daf436c21a440d2606a0035681ac0090884460268218a04cb4100111fc85e043ca03b7c0fc88c3e0319236bd0db08691034981a800d5a06b0035f01b1809088446026821345132caacc553522e380b04841905ef0aaf852721ef90cec04a92415040142f0a33790b9a2a6a1410873a53a8085de423ea14940cf805d8037e21bf51bfc86e906eb01bb80e74074c038501cf40e20059502d0a990d107c055e339f07ea42da87f683f4216d43fac1760cf744150200c1e2054d0aa5e080085e04337215300a9a07cc03ef03ebd0ae48d7f4360a51e8361410010bc0866e553eaaa010a98054d03e601f780ae48d7f4360a1b090d220695034b01b880db206e0066b219a9137c14710c65077e54fd2708152d09be54910f9e03f403ebc54ee07be44df23f7847fa22fc08fc86fc437f21ba40dd80700039c043b1090caa6a42e6a02f8ea02148ce74c29dc0a180a1603bf01e05080088ff42f0219b95490854c02a681f780f7887c542b92405420388d7f4360a1bb00d220695031181c080dc406d90243218c914bc295d091b07b487779b61877781e205360077a04df2a3f864f92078211810904ffc10010bc0866e43bf0a88846e22a2642a6015340fbc0faf47db23edd0ae4942606bfa1b090c648691034b01b880dc00cd64335233b8a4cc8df11e1c1b8d371f061d3205040142f0a3379410821d614fc843b12b8606ec037f0387c08fc847d42380237c37f6881f438021178083c06e903a402efd177c8b8e05d7819d50cec0b9f0787080b81dfe29fa03df23e390fca863e088d883ed0bd417a627fe6d4208008401447fa1781536886e9037e01c380e6c074003a4011f908fa84550237011c011be04864380a1c090e068dd6037601bb80e5c0e7f06eb839d80e6a081f42ca01178106e083e020f0a73d0a980a9e07d7a3ed90f788b6f3be929b7506a84ffc0bc287be47c721f950c7c19fc0667a19380ca0065214dda446c0bd2856c12f404be5176e16ba0cdca91143f2219d8d0146d840f7c87e847ef08ff438003838532a121a14ee050c050b01de80efc08ff54cf21ef10f8a901c480a81bb00e04062302432297852ba06280f6908ff54c121bb00e04070802432a65446e21b610f03040142f0a11b80bb0047d4e3a21bf10dd2072d039d039f80eb2059405af218145308842c0ad90936484ca69e8200a375c0dfc047e423eaa5dd46e288df02380207d08bc3dda36c275121ddea57e0df886fd46ff21ba41bac06ee037401c680e5a073a073f01d300eb206f0038e81cf41d3e0eaf038801cc84db805954ce3078852a91d4641df097604c7240b10dd80712038c81ca0136c9123152d2923087621bb01bae06fa06fb81bf80e580e5e0398811f908faa93c4200a23fd117c19a9040fa1219085c070042bc21ba4167e642a080288ff54992a4b4103e8463423601219220e84f0293d292d0200a1785103e842e46cd04014206820f827d4057842b6a11b808e01bfb4b3b13d98200a23fd0b1a05901381011f908fa84641487a11b811be0486438121bb01bae1c44103f067243280ccf866f21750a334a1015134a8cc14788661451e814ea0200a23fd19bca8da4497811b0395a9ce9454b219f41c9c8e4f4374837580dd00de7037c8207d3312041e135d08ff4236814b88f5c15040a420401447faa37851b4849802360a33d0dd206e803800207d083c149e437601ca00e84074a37c708ff4236825d82962121a080288ff424321c010e0286e906eb01be01bec0463420688e683a001d2134bc187433d41005117c28b742360a085103e8b3f037421ba91bbc86e906eb0377c0e1c0e5f039703a780bc2a0fc02f4a15b50724100511fe8486438021c050e048703438221ba41bac06ec03770377c0e1c0e4e03a4037d80e30074606eb840980e260762040fa720410ac289b08928a9694448cde847fa3379510ea832133f012190e008701438221ba41bac0ddf072701d200e8c0762054b214c44e1050ca11fe85e1466f218b050c684980497824b850d8a83602ef21d210e9286e906eb01ba00e220e2f03aa01c8428820997026d2293909b886040673062a82f0a33790c580a964e56a393919cc06e9038899358200a23fd0c580486438021c050e0686e906eb01bb80e1c0e4e03a001d201bdc0df6038c01c940e8c075503898265c508a0a964297014c411cc88560e9da83f0315433790a82266811d7a4b142ef444701dfe077a13a521504503c077e03c52345c1e1c9e264ea0a6684a20a40843a043379117e282a4cd4aa0850dd8067e03910a4e847fa12190e0087014374837580e40074803a32770847fa126036ca66a611fe8521029289f21117c27ff140a01219335286ec3a81040142f0a1c010e048703437481bb00ddc0e5f039e03ab81bae0e7603a70207d0b2a042e1311015e50b4285f1192f0401447fa3379176e0b3f13f1012190e008701438121c110dd20dd603760377c1cbe075503ad03b381bae102603b10207d0cea842e13e6815e50d10910a197f040142f0a11b408d819a9440fa1bb00dd086ea43ab03b3c2a2086e906eb0397c0eb427cd0344232fd0c0a110a0af305e1431603159221406030af30401447fa17850c5827ab533421d010e82874243a1a1ba41bac06ec037701c000e22072d039801be80dea0e2e03a981219099804634cc4811b0083c083e4f250401447fa17850c58278e424c011b03a8085de437601d210e928dd7072f01cc40dd20dd6040fa1c440e2a0752041b81078107c04cc026b21885179c05f04cad08ff424321c010dd206f83a8f08ff466f29dac090c87004380a1c090dd20dd6037601c800e80074803a309dc046b4266802ef22ed919fe0ce60527240704d20062536bb0cde445f8293919cc05ce25d108ff424c011b04ec299a9445f81bb00e44074a0a188a4e93ac251050a4606e846eba1ba40dd8074013341d408200a9d400bbc874843a521ba40dd806e84e7d0cde433f099a1149c874446ef87238200a23fd4e7a0a96472721ca10dd206ec037401c00090c846c0e1f881f847fa3379149e092f024321c010e028702438221ba41bac06ec06ef81be00e800748039281d180ec4270802ef22e381e1c077e1383a1738117e0675493e833fc0f148d1711fd29c61147e2646028e0f7e83c1299190c3a063246d7a1b610d2206930358835bc1b9e067a4333031dc0cc6185a1eed1bea19bd0cde42ea233980a66901c3a8f08ff437e21bf50dfc8dfe4374837580dd806ee037401bd80e000e0e0388838bc0e34071e039d039f80e98075403ac83af80ecc0de7038a81c740e42073d03a083a7c0e50074a038801cc8090ca6dc03bd269d8200a178519bc846e02ec017794d4ea67e42e7050f40cea9b9d535e2503c103e88be02ae09b100bd29a2748910225d4d8485f10995110a02b4857982f0a17a5344e895f0269818542fc410050bc284cc044f210343878856a0225032dc0cb80b5e42f4a13940b3a059e02ce015e517cc05f0027b01358527433790b281c7453340175116bc8a964673015a414bc32fa0b2a09be1340a6968298067b0152ca6680bbd0eff134702a5914bc0f0e133b21e29142c1df60a82266802ef275010bb205230272050341e1c267643c521430142c3dda1dfe267e43bf267c8e56a1738e74c28dc0a820f0e133b214f44cce1e2a4c3a8a3702a081df84cdc1e2a0802881f445f2660868b8999c4cd01d40433b0148d30146f6066f433794c802643033aa750119fe0b8e4cab055c02d229964192e852102788225c21041785179c05f102b6857983c1217854c8c861d0319236bd0db0869103498373c0cf486390bdea16910bf284b60cdc8672431299f5866f219f00cfc168e08028cde445f822f809c8081f4236098c4149c8676033f0177933d81d6e03140f6e8200a18b00a4a15104a4c275010bb2044d02160215c167e0579428184428197e716e0bc2855c057702adc3f8417a611fe8cde4e56a2a5939d28676052f01268287a067d1305a1f411f5c87d147cfa1f111a2e05b44c07078a51ad0345c0bc0990242f106d75321297f6325a501a46b4190248fd076990c38489a0f08878343c1216d0325a736e11fe84850487091990d140d16068b829d80a7a246a0e2d297943c5423fd091c0491048fa4fb82f0a17c00bea132a48f4a4d9127683c384b16259712ec097684bac877512b807ea876b095c07ab41db84ae03ebe11fe85e042f0a19b94b3007be47cf03b7c0ce486e2437221a440d2a06b4034a01ac80da825bb431c895f008fc88b7022e812380fca9faa0320259a882e096944b6e84554add04004276a277909c684a604f7866290e1c8710437481bb80e000dfe023f211f5383484210254040c847fa875845642518445b82478091c20961027819b1411081720bd285f90bcd07684ae104004205020581e6e105943c6a1b890dc88691034a81ad00da8962a08b895ba11fe85e042f0a5d4531c8863902f7017990bf205e952be011f9116e048e3f5506fc437ea1bf91bfe86e906eb01bb01bbe0ebe03b201d280ebc95b64a3a25640fb6847e82f0a337940120cd742f4a92b8213e20790c838675847fa178508aa08b7022e0247808ba048e0fd5017a50bf2077e0337233794a600672437121b910d220695035a01a500d6406d412a2294f10c7210ca5004a1bb038728ce6392505e043d401ef00f808f7f5037817990aa85142080085e044ef213b5094418cf44f7893840bcc84aa020621085036c17810cdc8fff0319818d40c6c07c347f3281a809da86b646b721a541a5e06d006cb81669166c85510b9908ff42f0a8758456424f3066f211f90df886fd437f237fd0dd20dd603760377c0dd0070503b201ce00e94075e0a3502a594a0685d1101b06758200a33790bbc9c3946878808c44941b8b40e9047e437ea1bf91bac06ec038281d2828d4124a116e048e0fd5082580bd28659382708ff466f21d310e9aa0840374837580df80e4e03a401d1837dc11fa080085e042a6015340f98205407dba7f883e2c1640498c874c43a6a1d391d3c86e906eb01bb01bbe06fc072701d000e90074603810377808fc9bf808fb24a1437e21bf50dfc8dfe46ffa6fa10dd20dd6037601bb81bbe0745075f01c141cae072803a501cc80ebc24ae054b291e5116e92a611fe8cde424881498255c177a11fe8cde448f012380bbc9c39434208220e25c23fd0bc2847e423ea22dc123c045d024707ea80bd286101247a1ba41cac0e5f075b015843e4619b208028cde437401c000e8a1bfb040fa10b4085c248102ef22ed90d0c06843eab074943a5237580dd80e570398815842bcc7470fc2410050bc28cde42a081a140cea9f2502f4a80250c0a06100322033dc0af29f260925058d0e2d274703f081e2a11fe8cde51baa28dc0a82048e0248814880a4c091f0ea7811f90df886fd437f237f91bfe86e906eb01bb00ddc0ddf037401bd81c5e0733039d039f80e980ebe037801c141cae0e6e039e83abc0e70074a038801cc80ebc0675467f88ec50adc09be07ff890d10b1a1d1c0f0d0cde47ff89064480c87d25216217790d086fa21ffe07a903e601f490fa80fae47bba747128d405900286016540fa28f9f51df864b40fa0863e02da0cd6866f23ffc1fee87c34e8e251a80bbc859002ca81fd90d080fde4df4030f8477e07fe47f3214300b68650e19bca3f64a35017790b2a06840df403bfc477e077a078708d680f14877c4286067f0f1ac3ffc1fec07b003ee81f05080285e1466f23ffc0af819fc11de01ff10a181e35431401ee1478885a611e302dd90b2c063e02ca0333d0c9c23d003f728ebd0c52068602f4a16b90ab4056a02c4a207d0bea10820cdc8c3e0319236bd0db08691034981b881b9e1c820ce506ce4cfd0d9e87ff816540fe885b403f8a16890b468ab7192f05e1431606fa1195c05e9484f8184c0cda85f602c48164857b48eb928d4716a33c610060b2a1c5a466f274710bbc858d034201a1846ec237711b8826f8080088fe51cc88e29101e0408024181dd436c23b7e080085e042a6017940f9807de07df81f891f6e8faf43de218a028a0850c030f196791be21df8080299e303c521e200ef40f0e077786d400f6c87e543df21430a1843d780fcc87d103fb03cbcdb0c66382f0c7cb10f04814540a022dd11b4a35791b683fb90fcc8b6f0fe1236a07eba16cc7f3c16d49f3c8d8c08fc845d46b5057a42bc217c82b0c1bf10dfc86e9037601d140e941c4b0e1ca2e780f06878a42da07848200a23f911fe85e1466f23ffc1fec0ff7077301e600f6007d203ee81ff10fe885b502da03f3d0fe2845d023f21bf10dfa86fe4374837580dd806e8039d01d301d7c06f0039e83abc0ec8072802ca82a59149e22df03f7216384624081f420801570137c05a242d2212400ba606390210219d517dc0531052f8325d0f7087ca42730428824608a16032981211096a1b9f48898ccf8210826f80bc2866e466f23ffc46028a5f0297019d50f70867602e9885280bd285f90cfa913d847f219b91ffe07ca450b0194c45c48cff029881ee121441230424222358187c04450319236bd0db08691034981ac41ade06e20358027fd09fc86724806212d831a4138a19bc8675433b1d6e82ac817482d141698410821d611242237c08e022ad115902a5938b48cde515ba22dc08fc86fd437f237580dd80705039e81d284576a2c242e882e780cea8685454b0401424921779083a05ad05ab01689152c337944dca24a03428675866f28334434e867542e8a1cb83942832d0dd808b7037f047e8737a1ce10dd206ec037401c000dfc1bfb08fd146042c808a0c19bc862c033aa869d0ba208b7023f21bf10dfa86fe46ff21ba41bac06ec037701c680e0a0752075781d900e9407320272812490bbc888f094f016b041d6062203260cfe866f233980a6220cd445b811f90df886fe46ff21ba40dd806ee070b81ce81cfc1c39438804b810ad20576026084c9866f2898119cc20cd445b811f90dfc86ec0e2d270e5173c078a49ff8781863b867a866f23ffc0ceaa1a7445b811f90dfa86fe46ff237580dd806ee038281cf40ec807380388089280ff88fcf50ef82dbc3f8c74dd0ba24b7619bc862c023ea1bf10dfa86fe46ff21ba41bac06ec037701bd80e220e2f038d01c900e740e7e03ac81c141cae073d075781d900e50073803a501c400e640a964e2d274dd43fc221f033aa869d0ba208b70249211204432164619bc8ce60687870e516be8b9e0b29040142f0a33790ceaa1a742e881034116e044e024921074111e041c04cb887fc0b60a0eb02bca16510bd285a5430082ff80c9409b702721f6e82bb04ca8200a178519bc862c0342819d50ba205de42d502d5c43d888b7024921120083a059142bca83aca75c87440bc2a1e010d521785179c0cbe4297018a01ede87b645b787ba822e99cd8200a178519bc867550d3a174c0924a14a020e128a875f26ef50dd208df037e047d82e8886d44396047d437ea64350e44100511be05ad4011040142f0a1bf10dfa8dfe4e9ba1ba41bac06ee02c801ba01cae0732040fa15a841d605e942b082ffc2bcc178508ba047e437ea37f91bac06ee039e81d900e20214a02f4a2ffc0c0c132608028cde5094011f50df886fd437f237f90dd20dd6037601bb80dd006f1037b01c441c5e071a039201ccc1cfc074503aa03af80e0a070a038e8395c1cdc073d03b201ce00e200732040fa19d50cec128e03c521e200efc05e147ff8851442e20fcf45b781fc508ba05d310a5017a515ae05da0b6305e14316017443a6ea165024921174411e8ad702f4a44a8419c1646080288ff42f0a18b0091a214704cb88540411e8ad70216021780bd2862a04db814cd38ba84e44324833f90bea27ba429419d043250169519fc8586157f112a032405a5832504f58316011242c8c3ffc0adc056a1047a16c50b2c05d305bb21b390d2206e20337219c9425c852e10982178541d605e9444f8130042fc3ffc189e1ee2425814ce156e17a60bc285da5075883f02f4c100511fe85e1466f23ffc11be0470040fa6ef40dd086ea46eba6e680cea86e906eb01bb00df807090387039581cbe073603a403ab80ec60725039a011f90a66845c048f0123441e807fc43f8a2dbc1f9ea0fc02f4a1854099485f505f70cfe825e1033907b8333d0dbc869141a5066e432806f3833941779219a85ac106ea1641073417810cdc8633031a0ccf82f0a44a80af285f102f819079071a44a80c2a15e60bc285e942b0818482bcc1eb916de3d5a0bc2a0d702f4a193040d0910e339d112a1067206883fea1fa116de1fca0bc0866e436901b88cff430fc97cc33790d0a832208028e4e48190728866f282dc08fa86fc437f21ba40dd8073a073f01ca00e940a96468782d7d0b289c5a45cf05de8200a23fd1ffe08df040fa1ba1373406e9105421bf00e9005ac023f224780bbc1e1a08028cde5047a1ba40df80e4e023ea2a5911be0d0f040fa1ba90dda9b9a06eb01bb81cfe0e7725bd0401475b21d790dd20ddf0374037fc817410050dd0073a073f0207d0b2808df0b6105e1432c87d8c40f617a60e98874e474f21ba40dd80ddf037e01c081bbc707e0c861fa219af0cde437f270290dd8068521bf05e1423ea7f7437021bf2272017820f8085b31eff0401440fa6eb4fba43f990b661fda0802862c02c8a39bd0e7286e9037701ba00e8a0e96040fa66bc2ef433790cea9ff543b027fbd0dd8409a0f0685b30f090faf47db216cc7dbc7c89409a716a3f268cae383b201e445b811f90df886fd437f237fd0dd20dd603760377c0e8a074c075f01c140ec80728039c01d280ebc0a964e9ba80a519bc8ce60fc9a32b838729be802e8018b02c8c100111fc887f022107af83b84178519bc867542e88808c404217a60c86109f19fd1c4b432c86fa096ec33793f542016467307e4d195c1d08422e1f368fdea7f7519bca00c4813211c00dd80e8e03a501d8097a47fbc3fea85d1400b10c60bc3081f42ef242b437447ff511be10ac030887f090bbc86ee07478bb68200a207d0dd08dde43748377c0e1c0eb63edf0cde4fa8219d508ba0ebe4db5847e866f2117008fc86fc437ea1ba41bac071a075f01c7409ca0675432284f58337215c932e88d7f434112248200a337908fa86fc437f237fd0dd206ec06ef81ba00e740e7e03a283af80e94075e040fa19d50ba205de45db219643f888cd743220594832c82b5c2d8410050dda0710040fa25f8264c17850bd29f4643a621d350e9c8e9e42e881ba41bac06ec06ef81bf00e90074603810377808fc9c8308fb05e145e707e4c3e8c864302e887e883924335e3ec6109f067f24b9c0ec6876443b2a1ba41bac06ec038001d640dfa1c660fb2847e847fa337919cc1c98434281a10152c8728439521bb01bbe06fe074b811f9123c177a11fe9d2f054b274dc08fc891e0866a1bb01c3e074e3ecf0a96472721ca10dd206ec03a61f688374237790dd20ddf038703a78f9647174299c37f91bfe86ee06ef9f2e8fb3066e870f81d70f9646b4434a411f537f6198208028eb643af21ba41bbe06e803ac837fc103e847d446f8237833041bb80e2013260c20066c4607a3ad90dd21d420bc28cde433aa7d191d7c876045e701ba40dd80eae28050401466f219d51d7c8ebf43b021ba41bac06ec037e01d681bae10260dc3a11f53716198208fc86fc46ff237fd0dd206ee06ef81d300e20075e02f0a417036d4066c4264a18182f4c10742b0c190c0c2619b60c0a15e63c64047e437e21bf50dfc8dfe4374837580dd806ee037401bc40dec0711038d01ce81cfc074503a603af81bce0705038501c540e3a0e57039e83abc0ec80728039c01d280e200a964f41229dc0a70078a4e2d274dd0b1a05e0433723379142c050c0f59812490bbc9c3942218343c3da81ee14319818d01f2e87c34667214b81b7e9ec9034a83f790db24ace0bc0877a0f5da17900f320f9643e126d840a5c1ec90f4e8133029d8225a11fc866e451b01f111eee852e0f6483e7d187c0632493384d08200a178508901298044f82ed9103e85e9446f812f415ae217e187c06324f2105818200217813d58854c02a6815383c821e450fb30cde42e882e780cea8a5f027284a847bb43379092485de4e1ca343c3d280eef0db087a743b4888964f4f071310a5c53b63ada53b2080285e14206810703d2e12840f7d129e4272a14044c7410050bc285900224016143b488bb64cf00207d320e8649046f816500bd28ad702d8219741e3c71320ef4078a4e2d274dd0b1a09be0200217813ce6854c02a6815380f9807de07df9e5183c401df8f384680431943c380bc08cde4f33a17440cea8cff0daea1788edbc124938728443033b0640923f41e5c03c12161419fc863936c10fff061b818c90db086930cfe01b181b3e0cd642c1218f05cbc33793c8207d94f23a1744173c067547db233fc187c64f209248443061f018c90b0092130db1059002e803ebd09249c3942b9216140cec1907431c9a75863b818f4c81433590cd4863d38eb08fe447fa17811ffe0455045b81170123c045d0246878001fec0ff7077301e600f6007d203ee81ff10f8287f14286018f819ac86de46df236fd0d220693034a81a800d620d6f036901ad41aee04844f0101799137c051c02f0213b5319804e34294819480bf827fe0a3804a913bd040042f021e293bac1dd9428603c383be21dd142a602a781f6c863e066b2445059b417810cdc8fff0319818d40c6c067007f3233591b7c8dbf434981a540d6a0d9606cf81b6409da8b3642cd214e40b98857e057f063283e181f080f787746080085e042510128c28c81eba3b381da40ed1876e43b70877c43c1a3bbc0f02863d02aa033590dbc8dbe437021a440d2606960364036580d840b3642b9215882c9c76d8137c1c75371f1da8429c81df10c7a0cd646df21a4c0d6a09de4253052790dd81913433b1c398ed3218f4db043dfd0c786d820a181df211fc866e428c814680fa08f77431f18e08200a16343a5e13e505dfa4335152c881f43a421d250dd81d370374837580e58073103a7011f50e660e6e0217075d40bc085e14969a15f03ae0877c42c4214300be805e942fc817990da48691036f033590c7c1e0e0bc285ea02f4a48780ac0111625a706931b9f1a490cdd0401466f211f90df886fd437f21ba41bac06ec037401bc40e220745075f01c140e50074a026622a590a6204d9026c019d50ba21c4b42492223c103e856a046f885f847fa12380a48047e44cba1bf10dd21c4627fc74663888118e187c47da0c2a49fe142c050c0e26240703df433790e940760086705de861f07828200a2378085a09b70a670cde437e21bf920c886e903760343c1d7c520e11fe8728439521bb01bbe06fe074b997b8200a747021d899ac037601be80dfc1cf6423f271f8081a19bb08c708ff4247012449edc23fd19bc84864876266b00e00910703760335d0dd206fe03a001d2008fc8bbf467b816802ea423fd39f686ec0e1ca2478173c047e437ea37fd1bac0ddf075781d78c98c1bf80eb0075c023f2719c66bc10050bc28cde46eb81bf80eb0075c0dc3a207d08fc8cd745e7019f0e0e423fd39c086ec037f011f5125e0498054b24fd42ef423fd0e50074a054b212682ef4731c39348cce4c6a067900c721cd2437607334e4ec375c0dfc047d4a20811b47bb41ca00eca0a96467f22978173e3e3e0afa1cbf437601ca0152c8a5e03c5267903bec100511fe862c06eb81be80dfc19a9023f211f52882092f0231a2a59083c0729437701ce4293c164611fe90d70e4ea1bb00dfc19a9023ea24bc152c8e4f4395237581bbe0741074b817502ef433790e5007602a051c4d42c80fdf847fa6e1d381406ec023f22478e1cc23fd1d6c875c43af21ba40dd80ddf037401c000e8a074a06ff811f908fa891e0dfd92e8863f98f18200a10b44734172433d423fd08fc84f2066ba3ad90dd206e803800510424346f38e2cc23fd08fa86fc437481c000e740e7e0243216500bb02d7e0bb00b5f42ce85de822e864d823f2718823ec510408b8121a11fe9bfc204d0d1f0f1504844294901e823ea4a4428343158aef43ffc3c3417810cdc9c3302f321b490d220daf031921a00e2441bb00e500760252d1b611faf1b611f1d0cde467312f388568bbe88f1866e82908255c4f3c257840fc100511fe841e045b84434a4f41078a4f41df508e01e12175e056a0b63105c09930cde439401d280ec00a96486c05de85fb05e0837481d3082e410050bc29bad03362335d0be20611082e2700c0e98881f437483ab8e0e41001086c0575420c84c6823f26fec23ec1844336422f808bc1936080288ff424322399116e0df64c99081f882e066c8200a703c381c207e11bc1df611fe88b70243211b43bec17850df88dff43748377c0e98075e370905e14374237790dd20ddf075b03a78dc2411b4dd74100511fe88df37610401447fa3379379485900df18207d08d808df024322478091c05de454b2343c5db44298339437fd37ae8ddf030801d78336423fd19bc847e423ea22f8116e0486449781260152c85de433f05d482f0a1bf11bfe86e906ef81d300ebc05e94309866c82f021b910d2a06d4284508ff49df9b8a82f0a1ba11bbc86e906ef83ad81d3c133f0cd9075c0dc3a18403364100511fe8ebe43b021d890dd206ec06ef81bf01bae0704023f211f5103e846e045b84868200a3ad90eba875e437481bb81bbe06e803a601c401bfe081f4cc52107823f411a80a524d9611fe8700093f10b3847fa1ba11bae86e9037601bf00e04047e423ea117408dc121a33f819aa36c819ba0ca20c9f36bb08df103f047e4866a2478876417850e9c075c02f4a19b10be2335e0bd286e90e9905cd02ac82efd0e9087494374837580e660e6e23cf0c4e36bd05e1470f81d380eb81b6a082e017a50cb419b20a00853513fd06e90df905e14cc52417017dc19b60a1413f2219e177a36ba8cdf320505ce19fd076836a119fc19ad1b2d3671061d0ce51a92353906e40ce50c4e0daa81781250c85744d6e1a8682b106be535089b2d050b1a9c8787017810cdc9afe03c52345c364e9b00437121b910d220695036f01b500c4a05e64d4922f5c186c0bd6050b033390d00145034f305e0433722fdc17ec062402ba219c90d848cee034b01b8066741b890dc88691034a835fc0da86806360c063246d7a1b610db28691034981a540da406e206d701b041b7e1af943c1a17810cdc9b0e02b9215500bcc862405fb019c918ec333a080085e0456f01094081884130d7d218f05efc1a410d288691034a836bc274218ca0cdc861e289505960d6406b7435f21e2a0ac6179a080085e0468b818c9250c921546d7a1b610db28691034981a540d2006d20358036fc35cc05e642ab12c6820021781159c05fd0206219a9105c0419029c04d18d679ad782f0230d817ae0bd60d3a8575830f018700bc0866e42f321b510d2a06e4289505e043372189017ee057446bfa1a4493446a24357a1e2a08008c3702a9015c90b14042502c02104420641118268410010bc08d170d53a178832048bf705fb019a91b7c8dbf437021a4c0d2a0696035f01b640d84063242b921874082815620cdc9a920d4e2337c3204861c0337218c90db2869506df919282f0219b90ce494f8434881b482f7a05e6466b2446082b417810dc486e4434881a541b5e06de036a04574319414f40a701a5434d705e6488d0d7f82f0219b934f205e64369a1b510d260695036e81b900cac69b20bc08c3605eb0488c667419b91afe86c2434881a580dc406e0033921a00667445346674100134ae84110209818940c501a60031921b610d2606b009a305e0499b21b490da88691034a8357c0d5c0996099d1a5346bfa67e8360c69488a5c691c3c541a410d288d2e434881a541a5e0daf037201b58ce0c1894189c680a0800850c0287068550d220690035681b480dc4040c4212815c90bc09a2d48462313c2124923545eb82f780db0869303580367c1b9e10c4201905e044cb018940bcc8bd705ef12528200a178508fc86fc437ea1bf90dd20dd6037601ba00e9806f0039081ca0103e85e9454b24488210410010bc0866e434c01af41b5e0db6036f021bd0c64842502b922f5c0ab0861d0321033390d000bf60cfa867282f0215d5263015d20bcc86240ce506de46dfa1a440d2a06d2037101b64ce0c17810dc486e4434881a541b5e06d421e1062c0cf285de847fa17850c5805d9024c85440132e53de0b9a1646142c19aa09b889b6442b844e866f218b0339a859545d7851a825ba06754249216450892058402d2a19200c9412f802f0a17a509624482080285e142d1a16890bec19c40249210740b082afe19bc867c02910c9782f0219b9189c06250339241582f3423fd33520486438021c110dd20ddf03a401d88177e8bbe4cbc0cde846f8bb682f0a668c66f423fd1d6c99a121db040146eb81bf808fa847e423610518637031bc66bc23fd0eb8875e43760377c0e940dff05df2126023ec100521d886ec037d01bf81c3e074e023f2118d083c662a19ae866c42f8864d8cb40672882e04ca8200a20dc08c685cd089508ff438a21c550dd20dd6038001bf41c9e048649f8047d881a047e8517014587a7c17380b40067543420cd7847f219b90ae48d7f434881a800d9806e20242219c911ac06540b51061d0c65040042f02345c0c648daf436c21b650d220693034a81a400d5a06d206a781ac00d820dbf0c9d233590cd485ee0ca7a15300a9a15ca080085e042f3217f40ca21286479781dc8278c041308e3231dc4ab417810cdc8633031a01ff90cd28d1723ed0d170a0b86328200223f909a2899e443f899684cb838bc0ea853de1bac1baa0c9a335e19bc852e032c150d82f021b791b7e8691034a81b480db20632461b937e8c8e05e08328011980cd08479427484fe82f02566d182e06090bcd186a1e2d061e026822679095010bd111d099609a119060cdd04004902223d9297e845825990dd60ec9055902e68b0e83a40bbf864f819403e4c1498a8b464090c7a0cd64a2606de82f0219b931ee0672437121b910d220695036f01b50284419aa0bc0866e431201a000bcc98d30cd50b8f0cf508fe48a8015010a500a56027181211115c13b6095817a60cdc86d2037116778200223f908a0045209db0cd64a2304ed8200a13290992841c201505e14316017a5185c874c437487518286066a888986d282f021b480952179a11fc866e428d04e3847f212508f0417811a7e8d2f05fb01b8433544654337410010bc0866e42a105c2530e0876e03c881f78101c05e30c53a45410d4086a14351a1a440d260d2f036f01aa40dcc0cd64335260c10ca00672463b8144c3de462940a201f1630fa1897066b21b791b7e8691034a81aa01aee04c2025c2144c0a5015880f7904c2028981ef118ee18844294062300cd48dbf434a835dcac4419b90ca009f7033921b890d22069c06bb17348337212e12e6406a9433521a4c0ca0456a0cdc84de04df812e12e6406a94289833590cd4869303de219400dc647a230aa0cd6436f21a440d4006a830cd0400447f2114008a211e60bc0985902fe18618233047b02a04130830ba1150031417328200210100c5012e209c413fa080088fe422801148b7a426f82f6e8eef3099069c469fa1a441a5e17bd437095158c0b04a38080098240c13060bc307e9150435124ea10d2a0424021a12d08200260e908480426099004c68200260c50d2206aa0810210d0278e040c49c904ba8354018a025d410010bc085fe08f1012d00cd4840c4370210d09c341db5143e1db2080085e0463b818f42dfa10204212017f00bc085e64369a1a4c0d52120a097504b2025984a3830208c770b88974f8200223f92fe88a6e029d0127409381801434881aa820408434084ba21fc08825fe20d620d6f0bdea13880ca0066a427f21b8111dc4e1a1abe133a177c8bbf42ec13628200223f90bc0866e4beaa21fc08820402024005f780cd489f70328013e82f7a8691034e035d808f285404908819e0a0cc17810dbc8dbe434881a4c0da406b002f322f584cfc10012f98066a436f21b810d22069603480355cbdcc10010cdc89f70328013e82f7a8691034e035d811ec8540421a019e0081892f20ce505e0433721b480dc456d608188434204117860b7205c7d2de617b1428987c282f025ea122a086a0434881b780cd485fe032815bd82f025e610bfc09f70328018a00800866e4b95218e80ce4919d4371a10900d2606a9097105e0433521b791b7e8691034a81a800d620d6f06bb813882f14852802fe1732847f2150109fc846623d905e04337231dc0c7a128e0b8885d3c2ed2177242ff019a90dbc8dbf4b8da1a440d2a06e206bb819c914ae5622080085e042f321b4d0d2606a904b7a12e508484996080085e0429d05d442eae8691036f019a90bfc05e64369a1b510d260695035481a880972840422a10400435001aa022a084040903096e820025cec47f4100111fc866e4b40819c90a540650033521b791b7c8dbf434881a4c0d2a06a00358035dc0a3805404b9ca114008a4275e080088fe48a8221fc0882133a0a8084ea08f30400436f21b850d220d2f0354034fc2e2612e2080085e042ff027dc0bcc86d24369a1a440d26069c0354971d82880144c7bb412e1084823da080086de4370a1a441a5e06a8069f825b90848042611ed066e435a21ad50d220693036901b881b7c59de080088fe4b792205808a407990b7a85bcd0a200f1e4ac385a0482cc19b90d548d57434881a580da406e2037016778a2996f38a240144c3c6c100111fc96654204821fc08800442077381008080804800240859e12dc605130ed905e0433723ffc2ce816750b4085a0d19be1453463b8147819ac86de46df236fd0dc086e1434881a4c0d2a06960697835bc1afc0d8e036881b481a6e06b5035f01b181b3e0dcf06bb81b640d3206c2069f8277908b4169c429b05ad10ca6065205d705a942f3417811ffe09ff4234811d4175c16a502f323178241c858e02f02160117ee0574155f05e042f1030d8243292514907215480afc05680b191696461b041592432925142bf120e82f0217990ca4168502a0213e011ec968b031924839163e10e20bc0861d02ac018b817ee057208710a6e023a09ff8a25066e831205e682f021b890dc88691034a81b780da80cd64a94866a8288076d8acd86728856870084df84c3833721aa91aae8691034b01b880dc00cd64ae4066a8ae00400866b219a9233c85e0431d142282f0219b909840510028985705251c164d07bb21ef009c486b1435921acd0d220695034b01b780dc806d5066b219a90ca406502b6b08fe4aea845402c7889cf04e70147419ac8484436f21b850d220d2f0358834fc09c6846608f3162f4b1ba19400a5415c70cd507c50271a1ac50d668691034b01b780daa566e0cdc96250271a1ac50d648691034a81b780dc811e819ad0400447f217810cdc95db434881a400d4c0d6f036901b880ce48676063b833591b7c8dbf437021b850d260695034b034bc1a6e06b506cf8373c1aee06990361034fc13bc88ae022c011680908852902330407913fe88f643270194c0ca415f142a601534101c043842b922c7c0c62483a080085e042062452c0bcc8422061b0125924a285d505c70188c2bbc86e903a4017790f088b7702de07e5866f23af80ecc526a0d3806de066b219a909d204f908f3066e435021a890d468691034a834bc0dbc06b20373033590cd484e3463b946b86dfa1a541aee09be0a8113d142ec122c84df15b4822b01231082223de0bc0866e435121a8d0d2a0d2f036a01b982260179a11fc866e49470561119be158703e283dd92b2c8691035001b4822a0159b46df236fd0d260695035a835dc0a3809d742a0222b80a5812120bc08cd64335218f4193c179a0bc0866e46bb01b7819ac866a431e81a04193c05e6436a21a540d441150028e0540829501940207a51be0bc0866e4ab2a1a440d2006d20371019c928a60f7643de054510a40137e4200223f90c740c36066b2486524a28dbe48fd215f80b9204890349848110d7c114b020a0aae82f0219b90d3806b406bb01b7819ac866a431c855050c741453033c053e118ec0f7643de03dfd0b1a11ca0a03017990f8086d445bb81a540d44115002a0227d808f28b1e02c7011540f7c92321efd08fe4337219c90dc686e4437321a4c0d2a0d2f035c01ac80da806a308a80546c0908952b07bb254750a3a08ae08048540891ca14a0a93c18f40ca4179a11fc951b0242254752a3c054044fb011e5115c1df22a181df22974851d1eed05e049d501f141eec863d284505d119fd06500cd508fe4350035bc2754121219bc872803b00523454b423f90a68051d0a37a12110d220466034e01b7824cc11e60cea8532152d10ed1c9d066e435021a8d0d220d2f036f01b988cfc52303374137109b486040c55069c08fa88f7847fa441c090c8530087d93f782660526c2f0c2ffc2f4c23fd0bc28cde42908255c29a085300298814b8090c8700438121c110dd206ec06ef81c380e380e3603a701d88224004e5033aa17a50c9213d20bc28a964923839390e5086e9037601c680e980e1f04c7244800994897602f4a13940be213d211fc86de490221a44115c4dde0cdc8672437121b8d0d22069306bb01ae80a5a15020bc287004380a1c090dd20dd6037601c380e300e3e071b01d38131c84e40256013480a0885e9430109b682f0a387c0e9c4a1212ae4fce0d1019d6193e19ca19bc86fc437f21ba40dd80e0e075f01ca0126c8a9642ec8149433ac36bc0dbc063246770cd68200a21dc0872207e1b5e18ca0ec01293219b08ff43742375d0dd206ec07270433509222a5a0d220695034b01b880db206e00319233590cd48680229b0531214d066e46b781b8809fa86500ce508ff466f212440a4c12b40bbd04cd149d0455022e01ea10a18512608028cde42df04f44103e88b7023f24f6d0df8906442e881ba4175e4b4618ee14444a230cd68337215880ae48d7f434881b88189c19ca0c7c0cd64277236f90d261ad60a180c77028f04ec8200a11f508fc846c202d08ff466f224bc0a64047d437e21bf90dd206ec075f01d280cea85ce0bbd142603192313c284286de434881b480dc4424a0c7c051c09db06d94a0ba1a54193e4a9a17ec179a0bc0866e4335233590d000bf6094902f580ce490b50bcd066e46d7a1b650d2206950371036fc222e19ca08d8044d126d05e14236814150a0686060cbd06de48978dbf850b0194c33542779094c132a0c9a432a0f0285b50f090b6f0f0708ff487621bb00dfc047d424c024bc177c8a96474ba377c39544480099493ec09ab092f152d05e1457b24fa80be017a621b6131a0bc2857843000af683f2a16d03f3423fd0dd08dd7437481bb00df807480381011f926ec2efe08fc910b219b040142e1011f908fa8bbe441f023990b5815e211fe8cde46eba48b10dd80baf038101d80219a9293090d12c308010400421b137d827104fd82348194c11ec92890cd506fc437f237fd0dd206ec06ef81d301d7c074a03af1344861f04d0872fa1cc50e6486e9037601bb80e980ebe03a501d749a2411980a5213f20d4086a2434881a540d5406d4099a84c6837212cf86ef83a7882e41c391c3e8710437481bb00ddc0ebe03a5043350eba4dd60bc085fa09710692434986a9834821a511a5c8691034a834bc1b5e06e4036b04b3c87844454263417851bbc937446ef8184c0c200e9e0bd306250bcd0433081904004206210e10d2086910d3106a00909091e090d12b2177d06e846eba48b10dd206ec075b01d8025644336080088cf023301031212e8690424e934f8358835bc09c413f2090c8baf252704004369a1b550dac8693034b034bc0d7006b306970103109c408cf09f91333424e81b4926668691045792858427840c866f219d50ba88658064782dfc66bc16d80b701fc20bc285c105dfa2ef925648610030985e9864705e9858f0781847b223dd119c4b260a808a3f227b061c0bcd05e0460b12d5847f21b490da88691034a81a700d444c8e0cdc86d2436a21a440d2a0daf03720313c23c642e209089150046708f686aba4b2847b410010aea8574498b215540acc410217ae0bf70bcd05e042baa15d10aa805650bcd05e04306018282f3410d40864077a077f83bbc0ed012301def08fe436921b510dac8691034a834bc0d3806a206970121122a0114b0467047882be05898200a1785094804a5131d067542e892e8884a86e4890286a082f0a33790cb0065a033aa17a50ec086ec0e9d0bb60bbd0cde43742375d0dd206ec03b181d8091fc2e78176e05940b5d062c0249211202c8c37dc1c7e05034282232d8239418342f34119447b416383c141bb03b043af833ac1a50206419b90d1442360bac125a08ca1032115e23de0d2c34fa08d00459212f097609b5056408190686176d06ec0e6304340218848f923c4103219bc8700438221ba41bbe0e4e03a401d88152c8bbe429182ebc33ac30f8319433790cda866c467b81a1033ac123024241a440d2a06e2036c819c90c3c18ca1b7e19aa1bbe3a7a0dc484d143488d5f84f3a13d5095c325a080286ea038e8207d0838083713cf0649061f8cfe854b2297c33ac18f02f34174433ac31d83c1c1bf10dd21c7a20c811f60bc08c2f0cdd04c6434a8d56889005e98370a34bc69fc2e78243443cc31941a7047bc1329224006150bd30bbf48570675830905e982ec0486847fa337914bc0a5f0243219d50e088ddf0ec5071e471f238fd0dd20dd6037601c701d7e10cd44f724018173c054421d906e223c710430d6104ea19ad040042f0219b9080c080e0617817810bcc9153036921b4d11ec86910349811a0119e06de036e8313c8f744920319419b919ac86de46df21a440d2606e206e7819e83394479436c41c710e3a86e906eb01c001d7c0e4f083711e6867f06758200217810cdc840c46179148851f05408242229582a04313c8f1c19b90dc444f6091015020ab205cd243b04004852840c837601c0883741ba11bae86e9037601d200ec0417a0c7a04a9243311c70ce5066e4339219590dc686930dbb06120af505a548f8a1cf1208441ba19ac8bdf46df21a4c6d7415d521e418ca0d261b1a08c2121a1a6c06de08af8cd687ff822d9172c051e0cf5066e462784231216a19ca0da442320d2236be0dbc86e14348834bc0d400d3f08a808f7836f21a440d40477e0bc085ed05eb83359223018ca0d7a06de02ac2166066b443350b4a86ec0e7d06560cd506910d390a3e09090486454b24340380431dc339415f05874401854b41a4c0d60267a0c3c19ca0d208691239504950a810400447f2178117ee0bf60335236f90dc086e1434981a581a5e06be0361034fc15ce88f7420c0456408188465090905e0436f02fd833541a44371419b91b5e86d9434881a540dc40dbf03392327833541031119c04560909040042f0219b90c740bd602f6817b8234c114b08cea461c0818884e0573a35fd0d848691034b01b880dc0467e0cdc8690434a21a440d2a06de0372019a90d0019ca0cdc9191434881a800dc411500339223d91a7e8d2f037081a00335419b90d3806de047b219a922a086800351a19c91a5e1b9a22de117b08c121a441afe453211fc86a008a801211092a054048a90d7783372127408ac08f7434e21a790d2206950371035dc0ce486830a81053a08b602c78319410011b5e86d8436ca1a440d260695035681ac00d3c0996047ba10544cfc18f00c7a22da19ac8bd60bcd06930d9b06e30ce50400422b022bc0818855804270ae78313113c834a81b048a6423f9093a049c09090cee0ce50b1e0aeb04004219010d4206417810cdc8690434a234b90d220695069781b780dc806d622670c4f0ce505e0433721a711a7e8691069781b480dc406e102f323359189e063a0ce50691034a81b480dc406d9213905e142fa112682f3218f066b417d867f4263909b484d2132f04b004af8a4e82f0a13290c02263a0b92123209bc3bde2076263a0d221b4a14ae19ca21dc36fe18ec335a0af82c3e0d2c355e222036fa0d221b7a0dbc86911adf06931b2d06060991062019fd06ec03810486837606fe82f0a2ffc17fc1a2219bc8700438221ba41bbe0e4e03a401d88152c8bbf45df22e7c86c423fd093410d7454b22e7c0e548bbf46ef8e9782ba21b650d2a1b060bcc8c370c6506950db31042090d08ff466f21c080e50074a03b004335090c8bbe424d01764152c867e0ceb0728152d10d9152d05744262a1b0d1a5e1ab20a6219d61a1e19d611fe8cde42ec812680cea8a96475f21ba472741bb03a54176433ac1d280ec01006177f05e143a701d700bd28cd745ff866d82f023ffc0bda0552085e82e58147e19ea11fc848a048b067a82940142827f419b9189e108d0c6506d4434a86e4847fa33790e000e0e075f109b875f21ba43a4410050e9090504374810e410ee424e0cec19d60bc0866e4617908982f0219b9185e41fa0bc285f005f3866d862790928243219d508dc0532126d0400480288fe834a869486eb07498374081f82f0219b9185e108c482b0672868b067282f0219b9185e41c20bc0866e434821a511a5c8691034a834bc1b5e06e4036b107382f0219b90d4086a24351a1a440d2a0d2f06d781b500dcc0c4f0339241580c4c179a20b8263e11fe893e02500486838021c090dd206ec075b01d3820b819b60df886fe437481bb01d7c074a08030bbe832305e982f0a18500c2217a611fc866e42410672868b030d8319411f508fc88df045f081f82f0a1d210e9486e9037601ba00e9806fe070f817a508fc8611081d84c9834986d88374870082f3210310dac8d2f1a5d0691036f066a8200a178512fc0601040fa1078265430dc57fc24785dfc1848264c1ba40dd806e8037f0207d11be11f6080286fe070f8409908fc841e131d040146eb81bf8103e88de08fb06e90dd1050e060f04c6828f014202a0410051bae06fe023ea11f911bc045e103f08ff438721c410dd206ee0380037f8090c846d08fb061e051f84d1825e881f8294014d409c6275e2002337a08188484434a21a5435141a341a3c19d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13709 17804 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13709 17804 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 90, 111, 113, 144, 169, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b45 b55 b56 b72 b84 b96 b103
